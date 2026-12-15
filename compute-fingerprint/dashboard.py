"""Local, read-only dashboard for one or more independent telemetry studies."""

import argparse
import base64
import gzip
import json
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from analysis import report


ROOT = Path(__file__).resolve().parent
PAPER = ROOT.parent / "preprints/What-survives-aggregation-December-15-2026/paper.pdf"
STATIC = {
    "/": ("index.html", "text/html"),
    "/style.css": ("style.css", "text/css"),
    "/app.js": ("app.js", "text/javascript"),
    "/research.js": ("research.js", "text/javascript"),
    "/research.css": ("research.css", "text/css"),
}


class Dashboard(BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path in STATIC:
            filename, mime = STATIC[self.path]
            content = (ROOT / "web" / filename).read_bytes()
        elif self.path in self.server.documents:
            mime, content = self.server.documents[self.path]
        else:
            self.send_error(404)
            return
        self.send_response(200)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(content)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(content)


def build_documents(paths):
    documents = {}
    studies = []
    for index, path in enumerate(paths):
        study = report(path)
        hardware = study["runs"][0]["hardware"]
        studies.append({"name": path.stem, "device": hardware.get("gpu", hardware["cpu"])})
        documents[f"/{index}.json"] = ("application/json", json.dumps(study, allow_nan=False).encode())
        documents[f"/{index}.jsonl"] = ("application/x-ndjson", path.read_bytes())
    documents["/studies.json"] = ("application/json", json.dumps(studies).encode())
    documents["/report.pdf"] = ("application/pdf", PAPER.read_bytes())
    for name in ("meter", "mixture", "transfer", "replay", "stopping", "published", "sensitivity",
                 "codec", "transport", "reference", "invariant", "audit", "machine", "fleet",
                 "interference"):
        path = ROOT / "research" / f"{name}.json"
        documents[f"/{name}.json"] = ("application/json", path.read_bytes())
    return documents


def export_html(documents, output):
    html = (ROOT / "web/index.html").read_text()
    embedded = {}
    for name, (_, data) in documents.items():
        embedded[name] = base64.b64encode(gzip.compress(data, mtime=0)).decode()
    payload = "<script>const archive = " + json.dumps(embedded) + ";</script>"
    html = html.replace("</head>", payload + "</head>")
    for filename in ("style.css", "research.css"):
        style = (ROOT / "web" / filename).read_text()
        html = html.replace(f'<link rel="stylesheet" href="{filename}">', f"<style>{style}</style>")
    for filename in ("research.js", "app.js"):
        script = (ROOT / "web" / filename).read_text()
        html = html.replace(f'  <script src="{filename}" defer></script>\n', "")
        html = html.replace("</body>", f"<script>{script}</script>\n</body>")
    output.write_text(html)
    print(f"Saved offline dashboard: {output}")


def serve(documents, port):
    with ThreadingHTTPServer(("127.0.0.1", port), Dashboard) as server:
        server.documents = documents
        print(f"Compute Fingerprint: http://127.0.0.1:{server.server_port}", flush=True)
        server.serve_forever()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("studies", type=Path, nargs="*")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--export", type=Path, help="Write a standalone offline dashboard instead")
    args = parser.parse_args()
    defaults = [ROOT / "gpu-pilot.jsonl", ROOT / "pilot.jsonl"]
    paths = args.studies or [path for path in defaults if path.exists()]
    if not paths:
        parser.error("Pass at least one study file produced by capture.py")
    content = build_documents(paths)
    if args.export:
        if args.export.suffix != ".html":
            parser.error("Use a .html output path")
        export_html(content, args.export)
    else:
        serve(content, args.port)
