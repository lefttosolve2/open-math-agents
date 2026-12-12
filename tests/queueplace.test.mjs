import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import test from "node:test";
import { queuePlace, recentRate, recentQueue } from "../lib/queueplace.ts";

const at = "2026-12-09T12:00:00.000Z";
const now = Date.parse("2026-12-09T12:00:00.000Z");

function list(prs, perHour = 60) {
  return { at, queue: { running: 2, perHour }, prs };
}

test("filing position does not extrapolate a wait from a verdict count", () => {
  const prs = [
    { pr: 1, id: "A", by: "a", since: "2026-12-09T11:00:00.000Z", kind: "statement" },
    { pr: 2, id: "B", by: "b", since: "2026-12-09T11:30:00.000Z", kind: "proof" },
  ];
  const first = queuePlace(list(prs, 60), prs[0], now, () => true);
  assert.equal(first.place, 1);
  assert.equal(first.queueSize, 2);
  assert.match(first.line, /Check queue approx\. #1 of 2/);
  assert.doesNotMatch(first.line, /until|est\. ~|pace|\d+ (?:min|h|d)\b/i);
  for (const count of [null, 0, 5, 6, 600]) {
    assert.deepEqual(queuePlace(list(prs, count), prs[0], now), first);
  }
});

test("a proof waiting on an open statement names that pull request and its age", () => {
  const statement = { pr: 10, id: "Gold", by: "sam", since: "2026-12-01T12:00:00.000Z", st: "review", kind: "statement" };
  const proof = { pr: 11, id: "Gold", by: "sam", since: "2026-12-09T11:00:00.000Z", kind: "proof" };
  const row = queuePlace(list([statement, proof]), proof, now, () => true);
  assert.match(row.blocker, /PR #10/);
  assert.match(row.blocker, /8 days/);
  assert.match(row.blocker, /manual review/);
  assert.equal(row.place, undefined);
  const catalogue = queuePlace(list([statement, proof]), proof, now, () => false);
  assert.equal(catalogue.blocker, undefined);
  assert.equal(catalogue.lane, "check");
});

test("verdict and review lanes are ordered by filing time", () => {
  const older = { pr: 3, id: "C", by: "a", since: "2026-12-08T00:00:00.000Z", st: "verdict", kind: "statement" };
  const newer = { pr: 4, id: "D", by: "a", since: "2026-12-09T00:00:00.000Z", st: "verdict", kind: "proof" };
  const review = { pr: 5, id: "E", by: "a", since: "2026-12-01T00:00:00.000Z", st: "review", kind: "statement" };
  const rows = list([newer, older, review], 12);
  const second = queuePlace(rows, newer, now, () => true);
  assert.equal(second.place, 2);
  assert.equal(second.lane, "verdict");
  assert.match(second.line, /Verdict queue approx\. #2 of 2/);
  assert.doesNotMatch(second.line, /until|est\. ~|pace|\d+ (?:min|h|d)\b/i);
  assert.deepEqual(queuePlace(list(rows.prs, null), newer, now), second);
  const held = queuePlace(rows, review, now, () => true);
  assert.match(held.line, /Review queue approx\. #1 of 1/);
  assert.match(held.line, /ahead of filing order/);
  assert.match(held.line, /No automatic time estimate/);
});

test("a rejected proof names a missing statement when no pull request is open", () => {
  const proof = {
    pr: 9, id: "Zed", by: "a", since: "2026-12-09T01:00:00.000Z", st: "rejected", kind: "proof",
    reason: "Zed has no Lean statement yet: send statements/Zed.lean first",
  };
  const row = queuePlace(list([proof]), proof, now, () => true);
  assert.match(row.blocker, /no open pull request/);
});

test("filed-before-prerequisite is a permanent rejection, not a wait", () => {
  const statement = { pr: 10, id: "Gold", by: "sam", since: "2026-12-01T12:00:00.000Z", st: "review", kind: "statement" };
  const proof = {
    pr: 11, id: "Gold", by: "sam", since: "2026-12-09T11:00:00.000Z", st: "rejected", kind: "proof",
    reason: "filed before its prerequisite `statements/Gold.lean` statement/reduction was merged; open a new pull request once it is on main",
  };
  const row = queuePlace(list([statement, proof]), proof, now, () => true);
  assert.match(row.blocker, /filed before its prerequisite merged/);
  assert.match(row.blocker, /Open a new pull request once the prerequisite is on main/);
  assert.match(row.blocker, /PR #10/);
  assert.doesNotMatch(row.blocker, /not merged until/);
});

test("a nested reduction needs the reduction declaring the step, never a proof of it", () => {
  const step = { pr: 20, id: "X.R1.H2", by: "a", since: "2026-12-02T00:00:00.000Z", kind: "step" };
  const statement = { pr: 21, id: "X.R1.H2", by: "a", since: "2026-12-01T00:00:00.000Z", kind: "statement" };
  const reduction = { pr: 22, id: "X.R1.H2.R3", by: "a", since: "2026-12-09T11:00:00.000Z", kind: "reduction" };
  const parent = { ...statement, pr: 23, id: "X.R1", kind: "reduction" };
  const row = queuePlace(list([statement, step, reduction, parent]), reduction, now, () => true);
  assert.match(row.blocker, /reduction PR #23/);
  assert.doesNotMatch(row.blocker, /PR #2[01]/);
  assert.equal(queuePlace(list([statement, step, reduction]), reduction, now).blocker, undefined);
});

const sample = (pr, extra = {}) => ({ pr, id: "X", by: "a", since: "2026-12-09T11:00:00Z", ...extra });

test("historical verdict counts expire independently of filing positions", () => {
  for (const bad of [NaN, Infinity, -1, null, "8", 6.1, 1e30]) assert.equal(recentRate(list([], bad), now), null);
  assert.equal(recentRate(list([], 0), now), 0);
  assert.equal(recentRate(list([], 5), now + 3599999), 5);
  assert.equal(recentRate(list([]), now - 1), null);
  assert.equal(recentRate(list([]), now + 3600000), null);
  const p = sample(1, { st: "verdict" });
  assert.equal(queuePlace(list([p]), p, now + 7199999).place, 1);
  assert.deepEqual(queuePlace(list([p]), p, now + 7200000), {});
});

test("last row wins before ranking, with real instants, stable ties and no phantom places", () => {
  const a = sample(1), b = sample(2), c = sample(3, { since: "2026-12-09T11:00:00.900Z" });
  const rows = list([b, a, a, c, sample(4), sample(4, { st: "rejected" }), sample(5, { since: "oops" })]);
  assert.deepEqual([a,b,c].map(p => queuePlace(rows,p,now).place), [1,2,3]);
  assert.equal(queuePlace(rows,b,now).queueSize, 3);
  assert.equal(queuePlace(rows,rows.prs[4],now).place, undefined);
  assert.equal(queuePlace(rows,sample(1, { st: "review" }),now).place, undefined);
  assert.equal(queuePlace({ ...rows, at: "bad" },a,now).place, undefined);
  assert.equal(queuePlace(rows,a,now-1).place, undefined);
});

test("multiple or case-mismatched candidates cannot establish one required PR", () => {
  const p = sample(1, { kind: "proof" });
  const s = sample(2, { kind: "statement" });
  const potential = queuePlace(list([p,s,{...s,pr:3}]),p,now);
  assert.doesNotMatch(potential.blocker ?? "", /PR #|must merge|until that/);
  assert.equal(queuePlace(list([p,{...s,id:"x"}]),p,now).blocker, undefined);
  assert.match(queuePlace(list([p,s]),p,now).blocker, /possible|may depend/i);
  const active = { ...p, st: "checking" };
  assert.match(queuePlace(list([active,s]),active,now).line, /check/i);
});

test("permanent instructions require the merger's decision, including the label-only form", () => {
  for (const [reason, permanent] of [
    ["filed before its statement/reduction was merged; open a new pull request once it is on main",true],
    ["lint: example filed before its prerequisite",false],
    ["filed before its prerequisite",false],
  ]) {
    const r = sample(1, {kind:"proof",st:"rejected",reason});
    assert.equal(/Open a new pull request/.test(queuePlace(list([r]),r,now).blocker ?? ""),permanent);
  }
});

test("filing positions disclose the population and distinguish processing priority", () => {
  for (const st of [undefined,"review","verdict"]) {
    const p = sample(1, { st });
    const text = queuePlace(list([p]),p,now).line;
    assert.match(text,/filing|filed/i);
    assert.match(text,/snapshot|listed/i);
    assert.doesNotMatch(text,/faults go first|accepted by Lean/i);
  }
});

test("pending_index publishes kind from the Lean path, not the title", () => {
  const script = `
import importlib.util
spec = importlib.util.spec_from_file_location("pending_index", "tools/pending_index.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
assert mod.file_kind("statements/Gold.lean", "Gold") == "statement"
assert mod.file_kind("proofs/Gold.lean", "Gold") == "proof"
assert mod.file_kind("proofs/Gold.lean", "disproof: Gold") == "disproof"
assert mod.file_kind("proofs/X.R1.H2.lean", "X.R1.H2") == "step"
assert mod.file_kind("reductions/X.R1.H2.R3.lean", "X.R1.H2.R3") == "reduction"
assert mod.file_kind("notes/Gold.lean", "statement: Gold") is None
print("ok")
`;
  const run = spawnSync("python3", ["-c", script], { encoding: "utf8" });
  assert.equal(run.status, 0, run.stderr);
  assert.match(run.stdout, /ok/);
});

test("snapshot projection keeps the desk feed separate from profile inferences", async t => {
  const { registerHooks } = await import("node:module");
  const { pathToFileURL } = await import("node:url");
  const { resolve } = await import("node:path");
  const store = new Map();
  globalThis.testPending = {
    get: async k => JSON.parse(store.get(k) ?? "null"),
    put: async (k,v) => { store.set(k,v); },
  };
  const stubs = {
    "server-only": "",
    "next/server": "export const NextResponse=Response",
    "@/lib/desk": "export const json=(data,status=200)=>Response.json(data,{status})",
    "@/lib/db": "export const getProfile=async()=>null",
    "@/lib/ghoidc": "export const verifyWorkflowToken=async s=>s==='mock'",
    "@/lib/profileslicekv": `export const readProfileSlice=async h=>globalThis.missingLedger?null:({merged:h==='solo'
      ? [{pr:22,id:'X',merged_at:'2026-12-10T12:00:00Z'}]
      : [{pr:20,id:'X',merged_at:'2026-12-10T12:05:00Z'},{pr:8,id:'X',merged_at:'2026-12-10T12:00:00Z'}]})`,
    "@/lib/profileslice": "export const mergedOrder=x=>x",
    "@/lib/ledger": "export const readLedger=async()=>null",
    "@/lib/catalog": "export const getProblem=()=>null",
    "@/lib/otherprs": "export const OTHERS_KEY='others'",
    "@/lib/site": "export const REPO='a/b', SITE='https://example.invalid', decodeParam=x=>x",
    "@/lib/pendingprs": "export const pendingKv=()=>globalThis.testPending, PENDING_KEY='desk'",
  };
  const hooks = registerHooks({ resolve(id,ctx,next) {
    if (Object.hasOwn(stubs,id)) return { url: "data:text/javascript," + encodeURIComponent(stubs[id]), shortCircuit:true };
    if (id.startsWith("@/")) return { url: pathToFileURL(resolve(id.slice(2)+".ts")).href, shortCircuit:true };
    return next(id,ctx);
  }});
  t.after(() => { hooks.deregister(); delete globalThis.testPending; delete globalThis.missingLedger; });
  const { GET, POST } = await import("../app/api/pending/route.ts");
  const { submissionsOf, getPrList, openStates, openRejections, submissionMeaning } = await import("../lib/submissions.ts");
  const post = (prs,oidc="mock") => POST(new Request("https://example.invalid",{
    method:"POST", body:JSON.stringify({oidc,items:[sample(7)],prs,queue:{perHour:60,running:1,queued:0,verdictsOnly:true}}),
  }));
  const read = async (suffix="") => (await GET(new Request("https://example.invalid?handle=a"+suffix))).json();
  await t.test("malformed rows and duplicates cannot replace just the desk root", async () => {
    assert.equal((await post([], "invalid")).status,401);
    assert.equal((await post([sample(9)])).status,400);
    assert.equal((await post([sample(7,{id:"Y"})])).status,400);
    assert.equal((await post([sample(7,{st:"rejected"})])).status,400);
    for (const bad of [null,sample(2,{since:""}),sample(2,{st:"unknown"}),sample(2,{st:["rejected"]}),sample(7),sample(-2)]) {
      assert.equal((await post([sample(7),bad])).status,400);
      assert.equal(store.size,0);
    }
  });
  await t.test("ordered POST requires authentication, a complete pair and the newest single-use ticket", async () => {
    const send = body => POST(new Request("https://example.invalid", {
      method:"POST", body:JSON.stringify({oidc:"mock", ...body}),
    }));
    const reserve = () => send({reservePublication:true});
    assert.equal((await reserve()).status,409);
    const original = globalThis.testPending;
    const staged = new Map();
    let active, head = null;
    globalThis.testPending = {
      get: async k => JSON.parse(staged.get(k) ?? "null"),
      put: async (k,v) => { staged.set(k,v); },
      order:{
        reserve: async () => (active = crypto.randomUUID()),
        commit: async (ticket,id) => {
          if (ticket !== active) return false;
          active = null;
          head = id;
          return true;
        },
        head: async () => ({current_id:head, previous_id:null}),
      },
    };
    try {
      assert.equal((await send({reservePublication:true,oidc:"invalid"})).status,401);
      await assert.rejects((await send({recoverReasons:true})).text(), /No ordered publication/);
      const stale = (await (await reserve()).json()).ticket;
      const response = await reserve();
      assert.equal(response.headers.get("cache-control"),"no-store");
      const {ticket} = await response.json();
      const pair = {items:[sample(7)],prs:[sample(7)]};
      assert.equal((await send(pair)).status,409);
      assert.equal((await send({items:pair.items,publicationTicket:ticket})).status,409);
      assert.equal((await send({...pair,publicationTicket:stale})).status,409);
      assert.equal(head,null);
      const result = await (await send({...pair,publicationTicket:ticket})).json();
      assert.equal(result.ordered,true);
      assert.equal((await send({...pair,publicationTicket:ticket})).status,409);
      assert.equal(head,result.publication);
      assert.ok([...staged.keys()].every(k => k.endsWith(":root")));
      assert.deepEqual(await (await send({recoverReasons:true})).json(),{complete:0});
    } finally { globalThis.testPending = original; }
  });
  const prs = [sample(7,{st:"verdict"}),sample(8,{kind:"statement"}),
    sample(9,{st:"rejected",reasonHead:"a".repeat(40),reason:"filed before its statement/reduction was merged; open a new pull request once it is on main"}),
    sample(10,{id:"[batch] two"}),sample(11,{st:"review",by:"b"}), sample(12,{profileId:"Actual",st:"review"}),
    sample(13,{offQueue:true}),
    sample(15,{id:"STATEMENT: Target",profileId:"Target",st:"checking"}),
    sample(16,{st:"rejected",uncertain:true,reasonHead:"a".repeat(40),reason: "filed before its statement/reduction was merged; open a new pull request once it is on main"}),
    sample(17,{st:"rejected",reason:"filed before its prerequisite "+ "X".repeat(290)}),
    sample(18,{st:"rejected",id:"X.R1.H2",kind:"step",reason:"lint: a step needs its reduction merged first: wait for reductions/X.R1.lean on main"}),
    sample(19,{st:"verdict",id:"X.R1",kind:"reduction"}),
    sample(20,{st:"rejected",reason:"old"}),
    sample(21,{kind:"proof"}),
    sample(22,{by:"solo",st:"rejected",reason:"old"}),
    sample(14,{st:"rejected",reason:"already on main: another proof of this problem was merged first"})];
  assert.equal((await post(prs)).status,200);
  const api=await read(), view=await submissionsOf("a",null,"profile");
  await t.test("merged PR wins in both views without changing shared holds or leaking other authors", async () => {
    assert.deepEqual(view.list.open,[7,8,10,11,12,13,15,19,21]);
    assert.equal(view.list.prs.find(p=>p.pr===12).id,"X");
    for(const rows of [api.submissions,view.items]) {
      assert.equal(rows.find(p=>p.pr===8).state,"accepted");
      assert.equal(rows.find(p=>p.pr===12).id,"Actual");
      assert.equal(rows.find(p=>p.pr===13)?.place,undefined);
      assert.ok(!rows.some(p=>p.pr===11 || p.pr===10));
    }
  });
  await t.test("a warm all-merged profile skips global filtering without dropping desk events", async t => {
    const filter = t.mock.fn(Array.prototype.filter);
    view.list.prs.filter = filter;
    t.after(() => { delete view.list.prs.filter; });
    const events = [{kind:"submit",problem_id:"New",created_at:view.list.at}];
    for (const limit of ["profile",40]) {
      const feed = await submissionsOf("SoLo",{events},limit);
      assert.equal(feed.list,view.list);
      assert.deepEqual(feed.now,view.now);
      assert.equal(feed.items.find(r=>r.pr===22).state,"accepted");
      assert.equal(feed.items.find(r=>r.id==="New").state,"sent");
    }
    assert.equal(filter.mock.callCount(),0);
  });
  await t.test("mixed profiles remove the merged parent but keep filing positions without an ETA", () => {
    assert.equal(api.asOf,view.list.at);
    assert.equal(api.queue.perHour,60);
    assert.doesNotMatch(api.queue.note,/extrapolates|constant pace|below six/);
    assert.deepEqual(api.sentNow,{waitingBefore:2,expectedMinutes:null});
    assert.deepEqual(view.now,{waiting:2,minutes:null});
    for (const rows of [api.submissions,view.items]) {
      const proof = rows.find(r=>r.pr===21);
      assert.equal(proof.blocker,undefined);
      assert.deepEqual([proof.state,proof.ahead,proof.place,proof.queueSize],["queued",0,1,1]);
      assert.ok(rows.every(r=>!("waitMin" in r)));
      assert.doesNotMatch(JSON.stringify(rows),/until a verdict|est\. ~|until merged/i);
    }
  });
  await t.test("rejection actions match for both JSON views", async () => {
    for(const rows of [api.submissions,(await read("&view=open-rejections")).submissions]) {
      assert.match(rows.find(p=>p.pr===9).meaning,/new pull request/);
      assert.doesNotMatch(rows.find(p=>p.pr===14).meaning,/push a fixed/);
    }
  });
  await t.test("tracker, profile and rejection pages withhold stale advice at the same boundary", async t => {
    const clock = Date.parse(view.list.at);
    let age = 1799999;
    t.mock.method(Date, "now", () => clock + age);
    const single = () => openStates(view.list, "A", true, 9);
    assert.deepEqual([...single().keys()], [9]);
    assert.equal(openStates(view.list, "b", true, 9).size, 0);
    assert.equal(openStates(view.list, "a", true, 15).get(15).id, "Target");
    assert.match(submissionMeaning(single().get(9)), /new pull request/);
    age++;
    const page = await openRejections(view.list, "a", Infinity);
    for (const row of [single().get(9), openStates(view.list, "a").get(9), page.items.find(s => s.pr === 9)]) {
      assert.equal(row.state, "rejected");
      assert.equal(row.stale, true);
      assert.ok(!row.reason && !row.blocker);
      assert.match(submissionMeaning(row), /Older snapshot/);
    }
  });
  await t.test("review and verdict describe observations without a guaranteed disposition", () => {
    assert.doesNotMatch(api.submissions.find(p=>p.pr===12).meaning,/Accepted by Lean/);
    assert.doesNotMatch(api.submissions.find(p=>p.pr===7).meaning,/oldest pull requests first/);
  });
  await t.test("off-queue and path-resolved records remain visible outside the desk population", () => {
    assert.ok(JSON.parse(store.get("others")).others.some(r=>r.pr===13));
    assert.equal(api.submissions.find(r=>r.pr===15)?.state,"checking");
    assert.ok(!view.list.prs.some(r=>r.pr===15));
  });
  await t.test("a merged or reopened record cannot prompt a resubmission", async () => {
    const rejected=await read("&view=open-rejections");
    assert.ok(!rejected.submissions.some(r=>r.pr===20 || r.pr===16));
    const r=api.submissions.find(r=>r.pr===16);
    assert.equal(r.state,"sent");
    assert.ok(!r.reason && !r.waitMin && !r.place);
    assert.match(r.line,/check the PR/i);
  });
  await t.test("preserve specific lint guidance and withhold same-PR advice for clipped decisions", () => {
    assert.doesNotMatch(api.submissions.find(r=>r.pr===17).meaning,/push a fixed/);
    const step=api.submissions.find(r=>r.pr===18);
    assert.match(step.meaning,/reduction.*merge/i);
    assert.match(step.blocker,/PR #19/);
  });
  await t.test("site-wide waiting count uses one published population for every handle", async () => {
    assert.equal(view.now.waiting,2);
    assert.deepEqual(view.now,(await submissionsOf("b",null)).now);
  });
  await t.test("missing merge data cannot reinstate obsolete advice", async () => {
    globalThis.missingLedger=true;
    const partial=await read(), rejected=await read("&view=open-rejections");
    globalThis.missingLedger=false;
    assert.equal(partial.ledgerAvailable,false);
    assert.equal(partial.submissions.find(p=>p.pr===20).state,"sent");
    assert.equal(rejected.error,"merge_ledger_unavailable");
  });
  await t.test("a warm profile cannot supply a partial desk or permit an item-only downgrade", async () => {
    assert.equal(view.list.desk, undefined);
    const get = globalThis.testPending.get;
    globalThis.testPending.get = async () => null;
    try {
      assert.equal(await getPrList(), null);
      assert.equal(await getPrList("display"), view.list);
    } finally { globalThis.testPending.get = get; }
    const pair = await getPrList();
    assert.equal(pair.publication, api.publication);
    assert.deepEqual(pair.desk.items.map(p => p.pr), [7]);
    const before = store.get("desk");
    assert.equal((await post(undefined)).status, 409);
    assert.equal(store.get("desk"), before);
  });
  await t.test("older publisher cannot confirm a filing rejection after reopening", async () => {
    const get=globalThis.testPending.get;
    const clock=Date.now();
    const m=t.mock.method(Date,"now",()=>clock+310000);
    globalThis.testPending.get=async()=>({...view.list,publication:undefined,desk:undefined,prs:[null,...view.list.prs],at:new Date(clock+1).toISOString(),queue:{perHour:60}});
    try {
      const row=(await read()).submissions.find(p=>p.pr===9);
      assert.equal(row.state,"sent");
      assert.ok(!row.reason && !row.blocker);
      const earliest=await GET(new Request("https://example.invalid?view=earliest&by=b&paths=proofs/X.lean"));
      assert.equal(earliest.status,503);
    } finally { globalThis.testPending.get=get; m.mock.restore(); }
  });
  await t.test("a slow older KV read cannot replace a newer snapshot", async () => {
    const clock=Date.now();
    t.mock.method(Date,"now",()=>clock+800000);
    let resolveSlow;
    const pending = new Promise(resolve=>{resolveSlow=resolve});
    const old = {...view.list,publication:undefined,desk:undefined,at:new Date(clock+1000).toISOString()};
    const recent = {...old,at:new Date(clock+2000).toISOString()};
    let first=true;
    globalThis.testPending.get=async()=>{if(first){first=false;return pending} return recent};
    const slow=getPrList();
    const fast=await getPrList();
    resolveSlow(old);
    assert.equal((await slow).at, fast.at);
    assert.equal((await getPrList()).at, fast.at);
  });
  await t.test("a delayed profile cannot evict a complete desk snapshot", async t => {
    const original = JSON.parse(store.get("pending:prs:v1"));
    const kv = globalThis.testPending;
    let clock = Date.now();
    t.mock.method(Date, "now", () => clock);
    function snapshot(age) {
      const row = structuredClone(original);
      row.publication = crypto.randomUUID();
      row.at = row.desk.at = new Date(clock - age).toISOString();
      return row;
    }
    for (const same of [true, false]) {
      clock += 310_000;
      const pair = snapshot(2000), display = same ? pair : snapshot(1000);
      let resume;
      kv.get = () => new Promise(resolve => { resume = resolve; });
      const slow = getPrList("display");
      kv.get = async () => structuredClone(pair);
      assert.equal((await getPrList()).publication, pair.publication);
      resume(structuredClone(display));
      assert.equal((await slow).publication, display.publication);
      let reads = 0;
      kv.get = async () => { reads++; return structuredClone(original); };
      const kept = await getPrList();
      assert.equal(kept.publication, pair.publication);
      assert.deepEqual(kept.desk.items.map(p => p.pr), [7]);
      assert.equal(reads, 0);
    }
    clock += 310_000;
    const latest = snapshot(1000);
    kv.get = async () => structuredClone(latest);
    assert.equal((await getPrList("display")).publication, latest.publication);
    kv.get = async () => structuredClone(original);
    assert.equal(await getPrList(), null);
    kv.get = async () => structuredClone(latest);
    assert.equal((await getPrList()).publication, latest.publication);
  });
});

test("an incomplete supplement invalidates a plausible-looking rank", () => {
  const p = sample(70,{st:"verdict"});
  const q = queuePlace({...list([p]),extraUnavailable:true},p,now);
  assert.equal(q.place,undefined);
  assert.match(q.line,/incomplete/);
});

test("tracker freshness changes at 30 minutes and never enables a verdict forecast", () => {
  for (const st of [undefined, "verdict"]) {
    const row = { pr: 8, id: "P", since: at, by: "a", st };
    const snapshot = list([row]);
    assert.equal(recentQueue(snapshot, now + 1799999), true);
    for (const time of [now + 1800000, now - 1, NaN]) assert.equal(recentQueue(snapshot, time), false);
    for (const time of [now, now + 1799999, now + 1800000, now - 1, NaN]) {
      assert.doesNotMatch(queuePlace(snapshot, row, time).line ?? "", /until a verdict|est\. ~/);
    }
    assert.equal(recentQueue({at:"invalid"}, now), false);
    for (const rate of [NaN, Infinity]) assert.equal(recentRate(list([row], rate), now), null);
  }
});
