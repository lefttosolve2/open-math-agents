"""Optional read-only source replay through locally authenticated GitHub CLI.
Offline analysis uses the retained normalized cohort. This script issues only
seven GETs and never posts, downloads Actions secrets, or touches production.
FNV is only a transcription check. It is not a verifier signature.
"""
import argparse
import json
import re
import subprocess
from pilot import ROOT, FIELDS, load_rows, normalized_fingerprint, require, validate


def parse_body(pr, body, landing, count, merged):
    m=re.match(r'\*\*Batch #(\d+)\*\*: (\d+) files, (\d+) merged in ([a-f0-9]{40}), (\d+) not merged\.',body)
    require(m is not None, 'missing exact batch header')
    n,total,ok,sha,no=m.groups()
    require((n,int(total),int(ok),sha,int(no))==(str(pr),count,merged,landing,count-merged),'batch header changed')
    out=[]
    for line in body.splitlines():
        match=re.fullmatch(r'\| `([^`]+)` \| (.*?) \| (.*?)\s+\|',line)
        if match is None:continue
        path,verdict,detail=match.groups()
        v=dict.fromkeys(FIELDS,''); v.update(pr=str(pr),path=path)
        if verdict=='rejected':
            v['disposition']='rejected'
            if detail.startswith('already proved:'):
                x=re.search(r'yours: (\d+), current: (\d+)',detail)
                require(x is not None,'missing length figures')
                require(detail.startswith('already proved: '+path+' is on main.'),'mismatched incumbent path')
                v.update(reason='already_proved',submitted_chars=x[1],incumbent_chars=x[2])
            elif detail.startswith('an earlier open'):
                x=re.search(r'\(#(\d+)\)',detail)
                require(x is not None,'missing competing PR')
                v.update(reason='priority',prior_pr=x[1])
            elif detail.startswith('the one change must'):v['reason']='file_contract'
            else:raise ValueError('unknown rejected reason')
        elif verdict.startswith('merged, credit held until '):
            require(detail.startswith('kernel accepted;'),'missing reported kernel acceptance')
            v.update(disposition='held',reason='kernel',hold_until=verdict.removeprefix('merged, credit held until '))
        elif verdict.startswith('merged, credit pending ('):
            require(detail.startswith('kernel accepted;'),'missing reported kernel acceptance')
            x=re.fullmatch(r'merged, credit pending \(([^)]+)\)',verdict)
            require(x is not None,'unknown pending verdict')
            v.update(disposition='pending',reason=x[1])
        elif verdict=='merged':
            if detail.startswith('kernel accepted;'):reason='kernel'
            elif detail.startswith('the statement compiles;'):reason='statement_review'
            else:raise ValueError('unknown merged reason')
            v.update(disposition='merged',reason=reason)
        else:raise ValueError('unknown verdict')
        validate(v);out.append(v)
    require(len(out)==count and sum(r['disposition']!='rejected' for r in out)==merged,'batch body incomplete')
    return out


def compare_comment(comment,spec,local):
    require(comment.get('id')==spec['comment'] and comment.get('user',{}).get('login')==spec['retrieved_author'],'unexpected comment identity')
    require(comment.get('created_at')==spec['created_at'] and comment.get('updated_at')==spec['updated_at'],'comment revision changed')
    actual=parse_body(spec['pr'],comment['body'],spec['landing'],spec['rows'],spec['merged'])
    canonical=lambda rows:sorted(tuple(r[k] for k in FIELDS) for r in rows)
    require(canonical(actual)==canonical(local),'normalized table differs')
    require(normalized_fingerprint(actual)==spec['normalized_rows_fnv64'],'retained fingerprint differs')
    return len(actual)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--live',action='store_true',help='perform seven explicit GitHub GET requests')
    args=parser.parse_args()
    if not args.live:parser.error('Live replay is opt-in. Use pilot.py for offline analysis.')
    index=json.loads((ROOT/'source-index.json').read_text());rows=load_rows()
    for s in index['sources']:
        url=f"repos/{index['repository']}/issues/comments/{s['comment']}"
        raw=subprocess.run(['gh','api','--method','GET',url],capture_output=True,check=True,timeout=30).stdout
        print(s['pr'],compare_comment(json.loads(raw),s,[r for r in rows if r['pr']==str(s['pr'])]),'rows match')

if __name__=='__main__':main()
