import assert from 'node:assert/strict';
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { resolve } from 'node:path';

// Run the existing integrated controller before this walkthrough. The partial flag-on
// stage has the retained history projections and no fictional reader. Every origin is local.
const [app, out, on, off, partial, gateway, passwordFile, engine = 'webkit', mode = 'normal'] = process.argv.slice(2);
for (const origin of [on, off, partial, gateway]) assert.match(origin, /^http:\/\/127\.0\.0\.1:[1-9]\d{3,4}$/);
assert.ok(['webkit', 'chromium'].includes(engine));
assert.ok(['normal', 'history-unavailable'].includes(mode));
const playwright = createRequire(resolve(app, 'package.json'))('playwright');
const browser = await playwright[engine].launch({ headless: true });
await mkdir(out, { recursive: true });
const password = (await readFile(passwordFile, 'utf8')).trim();
const report = { engine, version: browser.version(), mode, checks: [] };
const contexts = [];
async function tab(origin, options = {}) {
  const context = await browser.newContext({ viewport: { width: 1366, height: 900 }, serviceWorkers: 'block', ...options });
  contexts.push(context);
  await context.route('**/*', route => new URL(route.request().url()).origin === origin ? route.continue() : route.abort());
  const page = await context.newPage();
  page.setDefaultTimeout(8000);
  return page;
}
async function check(id, description, exercise) {
  const observed = new Date().toISOString();
  try { report.checks.push({ id, description, observed, result: 'PASS', evidence: await exercise() }); }
  catch (error) { report.checks.push({ id, description, observed, result: 'FAIL', error: String(error) }); }
}
async function open(page, origin, path, status = 200) {
  const response = await page.goto(origin + path, { waitUntil: 'domcontentloaded' });
  assert.equal(response?.status(), status, path);
}
async function json(page, url, status = 200) {
  const response = await page.request.get(url);
  assert.equal(response.status(), status, new URL(url).pathname);
  return response.json();
}
const extraRevision = '8af49e78ed13053b389e81b994f61f6fc8e11d091022ca419561339bed7aecd0';
try {
  const page = await tab(on);
  if (mode === 'history-unavailable') {
    await check('U12', 'Qualified fictional correction survives a missing genuine reconstruction reader', async () => {
      await open(page, on, '/points/reconstruction');
      await page.getByText('This stage has no verified public reconstruction snapshot.', { exact: false }).waitFor();
      assert.equal((await page.request.get(on + '/api/public-reconstruction')).status(), 503);
      await open(page, on, '/contributions/fictional-priority-replacement');
      await page.locator('#recognition').getByText('13/5 exact proposed units', { exact: false }).first().waitFor();
      return { historyStatus: 503, fictionalReplacement: '13/5' };
    });
  } else {
    const disabled = await tab(off);
    const archive = await tab(partial);
    const auth = await tab(gateway, { httpCredentials: { username: 'reviewer', password, origin: gateway } });
    await check('U01', 'Preview entry, baseline domain links and flag-off API scope', async () => {
      await open(disabled, off, '/');
      await open(page, on, '/');
      const links = p => p.locator('header a[href]').evaluateAll(items => items.map(el => el.getAttribute('href')));
      const offLinks = await links(disabled), onLinks = await links(page);
      const domainLinks = items => items.filter(href => /^\/(?:physics|biology)(?:$|\/)|^\/$/.test(href)).sort();
      assert.deepEqual(domainLinks(offLinks), domainLinks(onLinks));
      assert.ok(!offLinks.some(href => href.startsWith('/points')) && onLinks.includes('/points'));
      await page.getByRole('heading', { name: /Solution Points leaderboard/ }).waitFor();
      for (const route of ['/points', '/points/simulator', '/api/public-reconstruction', '/api/recognition']) {
        assert.equal((await disabled.request.get(off + route)).status(), 404, route);
      }
      return { domainLinks: domainLinks(onLinks), featureOffStatus: 404 };
    });
    await check('U02', 'Category codes are unique and the selected case survives browser reload', async () => {
      await open(page, on, '/points');
      const codes = await page.locator('li[id^="category-"]').evaluateAll(list => list.map(el => el.id));
      assert.equal(codes.length, 52); assert.equal(new Set(codes).size, 52);
      await open(page, on, '/points?family=E&q=E01&category=E01');
      await page.reload({ waitUntil: 'domcontentloaded' });
      assert.equal(await page.locator('#category-E01 a[aria-current="true"]').count(), 1);
      return { uniqueCodes: 52, selected: 'E01', reloaded: true };
    });
    await check('U03', 'A narrow problem page keeps long Lean statements keyboard-scrollable', async () => {
      await page.setViewportSize({width:320,height:740});
      try {
        await open(page,on,'/p/Erdos165.erdos_165');
        await page.getByRole('region',{name:'Mathematical support'})
          .locator('strong',{hasText:'Independent result'}).first().waitFor();
        const lean=page.getByRole('region',{name:'Lean statement, scrollable'});
        const width=await lean.evaluate(el=>({rendered:el.clientWidth,content:el.scrollWidth}));
        assert.ok(width.content>width.rendered);
        await lean.focus();
        await page.keyboard.press('ArrowRight');
        const offset=await lean.evaluate(el=>({x:el.scrollLeft,focused:document.activeElement===el}));
        assert.ok(offset.focused && offset.x>0);
        await page.keyboard.press('ArrowLeft');
        assert.equal(await lean.evaluate(el=>el.scrollLeft),0);
        assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1));
        return {width,offset:offset.x,viewport:320};
      } finally {
        await page.setViewportSize({width:1366,height:900});
      }
    });
    await check('U07', 'Strict and retrospective historical projections use the same UTC instant', async () => {
      const views=[];
      for (const mode of ['retrospective','as-known']) {
        await open(archive, partial, '/points/history?mode='+mode);
        await archive.getByText(mode==='retrospective' ? '48 dated observations' : 'No retained observations qualify for this selection', {exact:false}).first().waitFor();
        const view=await json(archive, partial+'/api/historical-replay?mode='+mode);
        views.push({mode,asOf:view.selection.asOf,observedBy:view.selection.observedBy,confirmed:view.counts.confirmed});
        await archive.getByText('Replay time (UTC)',{exact:true}).first().waitFor();
      }
      assert.equal(views[0].asOf,views[1].asOf); assert.deepEqual(views.map(v=>v.confirmed),[48,0]);
      return views;
    });
    await check('U08', 'The fictional calculator and genuine measured evidence have distinct states', async () => {
      await open(page,on,'/points/simulator?example=repeat');
      await page.getByText('The measured effect stays the same, so the proposed change is zero.',{exact:false}).waitFor();
      await open(page,on,'/points/simulator?example=outside-window');
      assert.equal(await page.locator('#comparison td').filter({hasText:/^Held$/}).count(),2);
      await open(page,on,'/points/simulator?example=unsupported');
      await page.getByText('Choose an available rule set and evidence change to run a comparison.').waitFor();
      const evidence=page.getByRole('region',{name:'Separate genuine comparisons'});
      await evidence.getByRole('link',{name:'Unpriced genuine proof shortening'}).waitFor();
      await evidence.getByRole('link',{name:/Genuine zero residual/}).click();
      await page.getByText(/Zero residual on the measured path-alignment axis/i).first().waitFor();
      await page.getByText(/Unpriced genuine evidence/i).first().waitFor();
      return {fixtureRepeat:'zero',unresolvedWindow:'held',unknownInput:'refused',genuineResidual:'measured axis only'};
    });
    await check('U09', 'Public reconstruction displays distinct source clocks and populations', async () => {
      await open(page,on,'/points/reconstruction');
      const body=await page.locator('main').textContent();
      for (const value of ['79,263','20,251','6,947','56,280','79,271','2026-12-10T20:18:24','2026-12-10T20:22:04','2026-12-10T20:21:30','2026-12-10T20:25:26','2026-12-10T20:31:06']) assert.ok(body.includes(value),value);
      assert.match(body,/reconciled scoring cutoff would also require/i);
      return { receipts:79263,submissions:20251,multiFile:6947,outcomes:56280,extension:79271 };
    });
    await check('U10', 'Two adjacent 25-receipt pages retain the same revision and sequence without gaps', async () => {
      const next='/api/public-reconstruction?view=receipts&page=';
      const first=await json(page,on+next+'1'), second=await json(page,on+next+'2');
      assert.equal(first.revision,extraRevision);assert.equal(second.revision,first.revision);
      const numbers=first.records.concat(second.records).map(r=>r.seq);
      assert.equal(first.records.length,25);assert.equal(second.records.length,25);
      assert.deepEqual(numbers,Array.from({length:50},(_,i)=>79263-i));
      await open(page,on,'/points/reconstruction?view=receipts');
      const link=page.getByRole('link',{name:'Next page'});
      const cursor=new URL(await link.getAttribute('href'),on).searchParams.get('cursor');
      assert.ok(cursor);
      const cursorPath='/api/public-reconstruction?cursor=';
      const continued=await json(page,on+cursorPath+cursor);
      assert.equal(continued.revision,first.revision);
      assert.deepEqual(continued.records.map(r=>r.seq),second.records.map(r=>r.seq));
      const stale=new URLSearchParams(Buffer.from(cursor,'base64url').toString('utf8'));
      stale.set('revision','0'.repeat(64));
      assert.equal((await page.request.get(on+cursorPath+Buffer.from(stale.toString()).toString('base64url'))).status(),400);
      assert.equal((await page.request.get(on+cursorPath+cursor+'&view=versions')).status(),400);
      await link.click();
      await page.getByText('25 records on page 2.',{exact:false}).waitFor();
      await page.getByRole('link',{name:'Previous page'}).click();
      await page.getByText('25 records on page 1.',{exact:false}).waitFor();
      assert.equal((await page.request.get(on+next+'0')).status(),400);
      await open(page,on,'/points/reconstruction?view=receipts&q=review-no-member-184729');
      await page.getByText('0 records on page 1',{exact:false}).waitFor();
      await open(page,on,'/points/reconstruction?q='+encodeURIComponent('雪'.repeat(45))+'&page=2');
      await page.getByRole('link',{name:'Previous page'}).click();
      await page.getByText('0 records on page 1',{exact:false}).waitFor();
      return {revision:first.revision,first:numbers[0],last:numbers.at(-1),revisionBound:true,unicodeFilter:true,invalid:400};
    });
    await check('U11', 'The E01 shortening links its two immutable source files and remains unpriced', async () => {
      await open(page,on,'/points/reconstruction?view=comparisons&q=E01-180410');
      const entry=page.locator('ol.recognition-list li'); assert.equal(await entry.count(),1);
      assert.match(await entry.innerText(),/620\s*→\s*588/); assert.match(await entry.innerText(),/unpriced/i);
      const links=[];
      for (const label of ['earlier proof file','later proof file']) { const url=await entry.getByRole('link',{name:new RegExp(label,'i')}).getAttribute('href');assert.match(url,/^https:\/\/github\.com\/lefttosolve2\/open-math-agents\/blob\/[0-9a-f]{40}\//);links.push(url); }
      assert.notEqual(links[0],links[1]);return {prior:620,later:588,immutableFileLinks:links,pricing:'unpriced'};
    });
    await check('U13', 'Withholding the fictional service leaves public history available', async () => {
      await open(archive,partial,'/contributions/fictional-priority-replacement');
      const body=archive.locator('#recognition');await body.getByText(/unavailable/i).first().waitFor();
      assert.doesNotMatch(await body.innerText(),/13\/5 exact proposed units/);
      const history=await json(archive,partial+'/api/public-reconstruction');assert.equal(history.revision,extraRevision);
      return {fictional:'unavailable',historicalRevision:history.revision};
    });
    await check('U14', 'Escape returns focus to the navigation control at a narrow viewport', async () => {
      await page.setViewportSize({width:390,height:844});await open(page,on,'/');
      // The native disclosure exists before React attaches the navigation handlers.
      // The homepage search belongs to the same hydrated application tree.
      await page.waitForFunction(() => Object.keys(document.querySelector('input[aria-label="Search problems"]') ?? {})
        .some(key => key.startsWith('__reactProps$')));
      const summary=page.locator('header details.mobile-menu > summary:visible'); await summary.focus();await page.keyboard.press('Enter');
      const details=summary.locator('..'); assert.ok(await details.evaluate(el=>el.open),'Enter opens the visible disclosure');await page.keyboard.press(engine === 'webkit' && process.platform === 'darwin' ? 'Alt+Tab' : 'Tab');
      assert.ok(await details.evaluate(el=>el.contains(document.activeElement) && document.activeElement.tagName === 'A'),'keyboard enters the open menu');
      await page.keyboard.press('Escape');
      assert.ok(await summary.evaluate(el=>document.activeElement===el && !el.parentElement.open),'Escape closes the menu and restores focus');
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1));
      return {viewport:390,returnedFocus:true};
    });
    await check('U15', 'Fresh gateway authentication covers pages, API and a static image', async () => {
      for(const path of ['/points','/api/public-reconstruction','/icon-192.png']) {
        const url=gateway+path;assert.equal((await page.request.get(url)).status(),401);
        assert.equal((await page.request.get(url,{headers:{Authorization:'Basic '+Buffer.from('reviewer:incorrect').toString('base64')}})).status(),401);
        const response=await auth.request.get(url);assert.equal(response.status(),200,path);assert.match(response.headers()['cache-control'],/private.*no-store/);
      }
      return {paths:3,unauthenticated:401,authenticated:200};
    });
    await check('U16', 'Local reviewer has read-only application and data access', async () => {
      const post=await auth.request.post(gateway+'/api/recognition',{data:{}});assert.equal(post.status(),405);
      for(const route of ['/api/desk','/api/submissions','/account','/cdn-cgi/local/explorer/api/d1/database']) assert.equal((await auth.request.get(gateway+route)).status(),404,route);
      return {post:405,unavailableRoutes:4};
    });
    await check('U18','Bad history query displays a retry path and valid empty results retain the dataset identity',async()=>{
      await open(page,on,'/points/reconstruction?view=not-a-view');
      await page.getByText('Choose an available view and valid page.',{exact:false}).waitFor();await page.getByRole('link',{name:'Return to the latest index'}).click();
      await page.getByRole('heading',{name:'Original receipts'}).waitFor();
      const empty=await json(page,on+'/api/public-reconstruction?view=receipts&q=review-no-member-184729');assert.deepEqual(empty.records,[]);assert.equal(empty.revision,extraRevision);
      return {invalid:'explained',recovered:true,emptyRows:0};
    });
  }
} finally {
  for(const context of contexts) await context.close();
  await browser.close();
  await writeFile(resolve(out,`${engine}-${mode}.json`), JSON.stringify(report,null,2)+'\n');
}
for(const row of report.checks) console.log(`${row.id} ${row.result} ${row.description}${row.error ? ' '+row.error : ''}`);
if(report.checks.some(row=>row.result!=='PASS')) process.exitCode=1;
