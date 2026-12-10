// Offline support. On install it caches the page plus every asset the built page
// references (Vite hashes their names), so the app works offline after one visit.
const VERSION = 'gravity-v2.1.0';
const CORE = ['/', '/manifest.webmanifest', '/icons/icon.svg', '/icons/icon-192.png', '/icons/icon-512.png',
  '/icons/apple-touch-icon.png', '/fonts/Geist-Variable.woff2', '/fonts/GeistMono-Variable.woff2'];

self.addEventListener('install', e => {
  e.waitUntil((async () => {
    const cache = await caches.open(VERSION);
    await cache.addAll(CORE);
    try {
      const html = await (await fetch('/', { cache: 'no-cache' })).text();
      const assets = [...html.matchAll(/(?:src|href)="(\/assets\/[^"]+)"/g)].map(m => m[1]);
      await cache.addAll([...new Set(assets)]);
    } catch {}
    await self.skipWaiting();
  })());
});

self.addEventListener('activate', e => {
  e.waitUntil(caches.keys()
    .then(keys => Promise.all(keys.filter(k => k !== VERSION).map(k => caches.delete(k))))
    .then(() => self.clients.claim()));
});

self.addEventListener('fetch', e => {
  const req = e.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin !== location.origin) return;
  const immutable = url.pathname.startsWith('/assets/') || url.pathname.startsWith('/fonts/');
  if (immutable) {
    // Hashed or versioned files never change: cache first.
    e.respondWith(caches.match(req, { ignoreVary: true }).then(hit => hit || fetch(req).then(res => {
      if (res.ok) { const copy = res.clone(); caches.open(VERSION).then(c => c.put(req, copy)); }
      return res;
    })));
    return;
  }
  // Everything else: network first so updates arrive, cache when offline.
  e.respondWith(fetch(req).then(res => {
    if (res.ok) { const copy = res.clone(); caches.open(VERSION).then(c => c.put(req, copy)); }
    return res;
  }).catch(() => caches.match(req, { ignoreSearch: true, ignoreVary: true })
    .then(r => r || (req.mode === 'navigate' ? caches.match('/') : Response.error()))));
});
