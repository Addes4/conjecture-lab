"""Serial, memory-capped replay of just the minimum-order modules."""

import argparse
import os
import subprocess
from pathlib import Path


PACKAGE = Path(__file__).resolve().parents[2]
OUTPUT = PACKAGE / ".lake/build/lib/lean"


def schedule():
    checked = set()

    def visit(module):
        if module in checked:
            return
        checked.add(module)
        source = Path(*module.split(".")).with_suffix(".lean")
        with (PACKAGE / source).open() as stream:
            for line in stream:
                fields = line.split()
                if not fields or fields == ["module"]:
                    continue
                if fields[:2] != ["public", "import"]:
                    break
                if fields[2].startswith("Quota.Minimum."):
                    yield from visit(fields[2])
        yield source

    yield from visit("Quota.Minimum")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--list", action="store_true", help="show order without compiling")
    options = parser.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for source in schedule():
        print(source, flush=True)
        if not options.list:
            target = OUTPUT / source.with_suffix(".olean")
            target.parent.mkdir(exist_ok=True, parents=True)
            subprocess.run(["lean", "-j1", "-M", "2300", source, "-o", target],
                           cwd=PACKAGE, env=env, check=True)


if __name__ == "__main__":
    main()
