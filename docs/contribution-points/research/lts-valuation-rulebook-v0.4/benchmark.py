"""Synthetic SQLite candidate-index benchmark. Not a Lean/checker throughput test."""
import argparse
import json
from pathlib import Path
import platform
import random
import sqlite3
import statistics
import sys
import tempfile
import time
from outcome_index import OutcomeIndex,Occurrence,digest,require

REPO='synthetic/outcome-benchmark'
REF='a'*40


def observation(i,n):
    # 10% hot bucket; 20% groups of ten; remaining 70% unique.
    hot=n//10; grouped=n//5
    key='hot' if i<hot else f'group:{(i-hot)//10}' if i<hot+grouped else f'unique:{i}'
    return Occurrence(REPO,REF,f'proofs/synthetic-{i}.lean',digest(f'artifact:{i}'),
                      f'Test.P{i}',digest(key),digest('fixture-context'),digest('type:'+key))


def quantiles(values):
    a=sorted(values)
    return {f'p{p}_ms':round(a[min(len(a)-1,(len(a)*p+99)//100-1)],6) for p in (50,95,99)}|{'max_ms':round(a[-1],6)}


def run(n,queries):
    require(type(n) is int and 1000<=n<=1000000 and n%100==0,'records must be 1,000–1,000,000, divisible by 100')
    require(type(queries) is int and 100<=queries<=100000,'queries must be 100–100,000')
    rng=random.Random(137); hot=n//10; grouped=n//5
    categories={'hot':(0,hot),'grouped':(hot,hot+grouped),'unique':(hot+grouped,n)}
    with tempfile.TemporaryDirectory(prefix='outcome-index-benchmark-') as tmp:
        db_path=Path(tmp)/'index.sqlite3'
        with OutcomeIndex(db_path,REPO,REF) as db:
            start=time.perf_counter();count=db.insert_many(observation(i,n) for i in range(n));build=time.perf_counter()-start
            require(count==n,'incorrect benchmark insertion count')
            plans=db.plans(); db_size=db_path.stat().st_size
            samples={k:[] for k in categories}; examined=0; truncated={k:0 for k in categories}
            # Warm the process cache with one query from each lane, then mixed serial lookups.
            for lo,hi in categories.values(): db.search(observation(lo,n).id,limit=8)
            start=time.perf_counter()
            for j in range(queries):
                k=('hot','grouped','unique')[j%3];lo,hi=categories[k]
                ident=observation(rng.randrange(lo,hi),n).id
                before=time.perf_counter_ns();r=db.search(ident,limit=8);after=time.perf_counter_ns()
                samples[k].append((after-before)/1e6);examined=max(examined,r['hint_rows_returned']);truncated[k]+=int(r['truncated'])
                expected=0 if k=='unique' else 8
                require(len(r['candidates'])==expected and r['truncated']==(k!='unique'),'unexpected synthetic lookup')
            elapsed=time.perf_counter()-start
            all_samples=[x for a in samples.values() for x in a]
            return dict(scope='synthetic_local_candidate_index_only',records=n,queries=queries,
                synthetic_group_design={'hot_bucket_records':hot,'grouped_records':grouped,'unique_records':n-hot-grouped},
                build_seconds=round(build,4),database_bytes=db_size,serial_workload_seconds=round(elapsed,4),
                lookup_latency=quantiles(all_samples),by_category={k:dict(queries=len(v),truncated=truncated[k],**quantiles(v)) for k,v in samples.items()},
                max_hint_rows_returned=examined,requested_candidate_limit=8,query_plans=plans,
                python=platform.python_version(),sqlite=sqlite3.sqlite_version,platform=platform.platform(),
                kernel_comparison_seconds_measured=False,production_checker_load_measured=False,earned=False,issuance_enabled=False)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--records',type=int,default=200000);p.add_argument('--queries',type=int,default=6000);p.add_argument('--output',type=Path,default=Path(__file__).parent/'results'/'benchmark.json');a=p.parse_args()
    r=run(a.records,a.queries);a.output.parent.mkdir(exist_ok=True,parents=True);a.output.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
