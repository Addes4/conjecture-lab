const paths = {
  study: "M9 3h6 M10 3v6l-6 10q-1 2 2 2h12q3 0 2-2l-6-10V3 M8 13q2-1 4 0t4 0 M11 17h.2",
  cube: "M12 2 3 7v10l9 5 9-5V7z M3 7l9 5 9-5 M12 12v10",
  chart: "M3 3v18h18 M8 16v-5 M13 16V5 M18 16V8",
  help: "M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0 M9 9a3 3 0 1 1 4 2.8q-1 .3-1 2.2 M12 17h.01",
  upload: "M12 16V3m-5 5 5-5 5 5 M4 15v4q0 2 2 2h12q2 0 2-2v-4",
  download: "M12 3v13m-5-5 5 5 5-5 M4 16v3q0 2 2 2h12q2 0 2-2v-3",
  down: "m6 9 6 6 6-6",
  left: "m15 6-6 6 6 6",
  right: "m9 6 6 6-6 6",
  layers: "M2 7 12 2l10 5-10 5z M2 12l10 5 10-5 M2 17l10 5 10-5",
  orbit: "M21 12c0 3-4 5-9 5s-10-2-10-5c0-2 2-3 4-4 M8 20c-3-4-2-14 2-17s8 3 7 10c-.3 5-3 9-6 9 M18 7q3 1 4 4l-3 1 M5 17l3 3 1-4",
  hand: "M7 12V6a1.6 1.6 0 1 1 3.2 0v5-7a1.6 1.6 0 1 1 3.2 0v7-6a1.6 1.6 0 1 1 3.2 0v7-4a1.6 1.6 0 1 1 3.2 0v7a7 7 0 0 1-7 7q-4 0-7-5l-3-5q-1-4 2-2l2.2 3",
  minus: "M5 12h14",
  plus: "M5 12h14 M12 5v14",
  focus: "M9 3H5q-2 0-2 2v4 M15 3h4q2 0 2 2v4 M9 21H5q-2 0-2-2v-4 M15 21h4q2 0 2-2v-4 M16 12a4 4 0 1 1-8 0 4 4 0 1 1 8 0",
  expand: "M3 9V3h6 M15 3h6v6 M3 15v6h6 M15 21h6v-6",
  grid: "M3 3h7v7H3z M14 3h7v7h-7z M3 14h7v7H3z M14 14h7v7h-7z",
  palette: "M12 2a10 10 0 1 0 0 20q3-.2 2-3c-1-3 .5-4 3-4q5 1 5-4c0-5-5-9-10-9Z M7 11h.7 M10 7h.7 M15 7h.7 M18 10h.7",
  restore: "M3 4v6h6 M3 10a9 9 0 1 1 2 8",
  sliders: "M4 5h7m4 0h5 M4 12h3m4 0h9 M4 19h10m4 0h2 M11 3v4h4V3z M7 10v4h4v-4z M14 17v4h4v-4z",
  registration: "M3 3h12v12H3z M9 9h12v12H9z",
  settings: "M10 2h4l.6 2.6 2 .9 2.4-1.2 2.7 3.2-1.6 2.2.2 2.3 2 1.6-1.5 4-2.7-.2-1.7 1.6-.2 2.6-4.2.7-1.2-2.4-2.3-.6-2.2 1.4-3.1-3 1.3-2.3-.6-2.3-2.3-1.2.9-4.1 2.7-.2 1.6-1.6-.2-2.5z M15.5 12a3.5 3.5 0 1 1-7 0 3.5 3.5 0 1 1 7 0",
  eye: "M2 12Q12-4 22 12 12 28 2 12 M15 12a3 3 0 1 1-6 0 3 3 0 1 1 6 0",
  hidden: "M3 3l18 18 M9 5q8-1 13 7l-3 4 M6 7l-4 5q6 9 14 6",
  pointer: "m4 3 16 7-7 3-3 7z M13 13l7 7",
  close: "m6 6 12 12M6 18 18 6",
  camera: "M3 6h5l2-3h4l2 3h5v14H3z M16 13a4 4 0 1 1-8 0 4 4 0 1 1 8 0",
  file: "M5 2h10l4 4v16H5z M9 12h6 M9 16h6",
  play: "M6 3v18l14-9z"
};

export function icon(name) {
  return `<svg viewBox="0 0 24 24" aria-hidden="true"><path d="${paths[name]}"/></svg>`;
}

for (const element of document.querySelectorAll("[data-icon]")) {
  element.outerHTML = icon(element.dataset.icon);
}
for (const button of document.querySelectorAll("button.icon")) {
  button.setAttribute("aria-label", button.title);
}
