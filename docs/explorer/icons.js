const paths = {
  plus: 'M5 12h14M12 5v14',
  minus: 'M5 12h14',
  close: 'M6 6l12 12M6 18 18 6',
  down: 'm6 9 6 6 6-6',
  next: 'm9 6 6 6-6 6',
  redo: 'm15 4 5 5-5 5m5-5H9a5.5 5.5 0 0 0 0 11h4',
  undo: 'm9 4-5 5 5 5M4 9h11a5.5 5.5 0 0 1 0 11h-4',
  reset: 'M3 11a9 9 0 1 1 3 8M3 5v6h6',
  trash: 'M3 6h18M9 6V3h6v3M6 6l1 15h10l1-15M10 10v7m4-7v7',
  download: 'M12 3v12m-5-5 5 5 5-5M4 15v5h16v-5',
  code: 'm7 7-5 5 5 5m10-10 5 5-5 5M14 4l-4 16',
  play: 'M6 4.7q0-1.7 1.5-.9l12 7.2q1.5 1 0 2l-12 7.2q-1.5.8-1.5-.9Z',
  pause: 'M6 4h4v16H6zM14 4h4v16h-4z',
  stop: 'M5 5h14v14H5z',
  book: 'M12 6Q8 3 2 5v14q6-2 10 1 4-3 10-1V5q-6-2-10 1v14',
  github:
    'M12 .8a11.5 11.5 0 0 0-3.6 22.4c.6.1.8-.3.8-.6V20c-3.2.7-3.9-1.4-3.9-1.4-.5-1.4-1.3-1.7-1.3-1.7-1.1-.7 0-.7 0-.7 1.2.1 1.8 1.2 1.8 1.2 1 1.8 2.7 1.3 3.4 1a2.5 2.5 0 0 1 .8-1.6c-2.6-.3-5.3-1.3-5.3-5.7 0-1.3.5-2.3 1.2-3.1-.1-.3-.5-1.5.1-3.1 0 0 1-.3 3.2 1.2a11.4 11.4 0 0 1 5.8 0c2.2-1.5 3.2-1.2 3.2-1.2.6 1.6.2 2.8.1 3.1.8.8 1.2 1.8 1.2 3.1 0 4.4-2.7 5.4-5.3 5.7.5.4.8 1.1.8 2.2v3.6c0 .3.2.7.8.6A11.5 11.5 0 0 0 12 .8Z',
  cube: 'm12 2 9 5v10l-9 5-9-5V7zM3 7l9 5 9-5M12 12v10',
  shapes: 'M8 10l4-7 4 7ZM3 14h7v7H3zM21 17.5a3.5 3.5 0 1 1-7 0 3.5 3.5 0 1 1 7 0',
  boxes:
    'm12 1 5 2.7v5.6l-5 2.8-5-2.8V3.7zM7 3.7l5 2.8 5-2.8M12 6.5v5.6M7 9.3l-5 2.8v5.6l5 2.8 5-2.8v-5.6M2 12.1l5 2.8 5-2.8M7 14.9v5.6M17 9.3l5 2.8v5.6l-5 2.8-5-2.8M12 12.1l5 2.8 5-2.8M17 14.9v5.6',
  expand: 'M4 9V4h5m6 0h5v5m0 6v5h-5m-6 0H4v-5',
  collapse: 'M4 9h5V4m6 0v5h5m0 6h-5v5m-6 0v-5H4',
  fit: 'M3 8V3h5m8 0h5v5m0 8v5h-5m-8 0H3v-5M16 12a4 4 0 1 1-8 0 4 4 0 1 1 8 0',
  mouse: 'M5 9a7 7 0 0 1 14 0v6a7 7 0 0 1-14 0zM12 7v4',
  layers: 'm12 3 10 5-10 5-10-5zM2 12l10 5 10-5M2 16l10 5 10-5',
  orbit: 'M7 17c-3-.9-5-2.5-5-5 0-3 4.5-5.5 10-5.5s10 2.5 10 5.5-4.5 5.5-10 5.5m3-3-3 3 3 3',
  camera:
    'M3 7h4l2-3h6l2 3h4a1 1 0 0 1 1 1v11a1 1 0 0 1-1 1H3a1 1 0 0 1-1-1V8a1 1 0 0 1 1-1M16 13a4 4 0 1 1-8 0 4 4 0 1 1 8 0',
  explode: 'm12 7 5 3v5l-5 3-5-3v-5zM3 7V3h4M3 3l4 4m10-4h4v4m0-4-4 4M3 17v4h4m-4 0 4-4m10 4h4v-4m0 4-4-4',
  yes: 'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0M7.5 12l3 3 6-6',
  no: 'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0M8.5 8.5l7 7m0-7-7 7',
  info: 'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0M12 11v5M12 7.5v.3',
}

export function icon(el, name) {
  el.dataset.icon = name
  el.setAttribute('aria-hidden', 'true')
  const style = ['play', 'pause', 'github', 'stop'].includes(name)
    ? 'fill="currentColor"'
    : 'fill="none" stroke="currentColor" stroke-width="1.8"'
  el.innerHTML = `<svg viewBox="0 0 24 24" ${style} stroke-linecap="round" stroke-linejoin="round"><path d="${paths[name]}"/></svg>`
}

document.querySelectorAll('[data-icon]').forEach((el) => icon(el, el.dataset.icon))
document.querySelectorAll('button[title]').forEach((el) => el.setAttribute('aria-label', el.title))
