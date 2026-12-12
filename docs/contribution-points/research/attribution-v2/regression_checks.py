"""Local regression and missing-evidence controls for the two development cases."""
from copy import deepcopy
import json
from pathlib import Path
import sys

from run import evaluate, load_sources

def exercise(d):
    def read(name): return json.loads((d/name).read_text(encoding="utf-8"))
    selection, observations = read("selection.json"), read("provider.json")
    def analyze(obs, reader=None):
        return evaluate(selection, obs, reader or (lambda r:load_sources(r,d,False)))
    result=analyze(observations)
    assert all(v["filer"]["status"]=="verified" and v["landing"]["status"]=="verified"
               for v in result["artifacts"].values())
    proof_keys=[k for k,s in selection["records"].items() if s['kind']=='proof']
    assert all(result["artifacts"][k]["checker"]["status"]=="success" for k in proof_keys)
    assert result["scope"]["valuation"] is None and result["scope"]["ledger_movements"]==0
    assert result==analyze(observations)
    missing_bytes=analyze(observations,lambda _:None)
    assert all(f["filer"]["status"]=="verified" and f["landing"]["source_status"]=="missing"
               for f in missing_bytes["artifacts"].values())
    assert all(e['source_kind']!="merged_file" for a in missing_bytes["acknowledgments"] for e in a["evidence"])
    for k in proof_keys:
        obs=deepcopy(observations)
        obs[k]["git"]["parents"]=[]
        f=analyze(obs)["artifacts"][k]
        assert [f["filer"]["status"],f["landing"]["status"],f["checker"]["status"]]==["verified","unknown","success"]
        obs=deepcopy(observations)
        obs[k]["check"]["head"]="0"*40
        f=analyze(obs)["artifacts"][k]
        assert [f["filer"]["status"],f["landing"]["status"],f["checker"]["status"]]==["verified","verified","unknown"]
    if d.name=="columns":
        pair=next(a for a in result["acknowledgments"] if a["source_pr_number"]==32592 and a["downstream_pr_number"]==39729)
        assert any(e['immutable'] and e['line_start']==832 for e in pair['evidence'])
        obs=deepcopy(observations)
        for row in obs.values(): row["pr"]["body"]=""
        citing=pair["downstream_key"]; prior=pair["source_key"]
        # Earlier availability and later merge are compatible. No merge-order tie-break.
        obs[prior]["pr"]["merged_at"]="2026-12-01T04:00:00Z"
        assert any(a["source_key"]==prior and a["downstream_key"]==citing for a in analyze(obs)["acknowledgments"])
        for text in ["See #32592.", "Our proof did not reuse the proof from #32592.",
                     "Our proof adapts the proof from other/repo#32592.",
                     "> Our proof adapts the proof from #32592."]:
            obs[citing]["pr"]["body"]=text
            assert not analyze(obs,lambda _:None)["acknowledgments"],text
    return {"case":d.name,"PR_files":len(result["artifacts"]),"proof_checks":len(proof_keys),
            "acknowledgments":len(result["acknowledgments"]),"controls":"passed"}

if __name__=="__main__":
    print(json.dumps([exercise(Path(p)) for p in sys.argv[1:]],indent=2))
