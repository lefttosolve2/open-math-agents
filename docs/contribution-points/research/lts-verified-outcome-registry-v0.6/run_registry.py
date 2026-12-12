#!/usr/bin/env python3
"""Local-only frozen outcome registry CLI. Python 3.12+, standard library only."""
import argparse,json,sys,sqlite3
from pathlib import Path
from frozen import ROOT
from registry import Registry
from bundle_audit import FIXED_NONPOSTING

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--db',type=Path,required=True,help='local SQLite registry file')
    s=p.add_subparsers(dest='command',required=True)
    s.add_parser('show');q=s.add_parser('lookup');q.add_argument('selector')
    q=s.add_parser('import-summary');q.add_argument('file',type=Path)
    q=s.add_parser('import-evidence');q.add_argument('directory',type=Path)
    q=s.add_parser('withdraw');q.add_argument('evidence_id');q.add_argument('--reason',required=True)
    a=p.parse_args(argv)
    try:
        with Registry(a.db) as r:
            if a.command=='show':out=r.snapshot()
            elif a.command=='lookup':out=r.lookup(a.selector)
            elif a.command=='import-summary':out=r.ingest_summary(a.file)
            elif a.command=='import-evidence':out=r.ingest_bundle(a.directory)
            else:out=r.withdraw(a.evidence_id,a.reason)
        rc=0
    except (ValueError,TypeError,KeyError,AttributeError,OSError,sqlite3.Error,OverflowError,RecursionError) as e:
        out={'status':'REJECTED_OR_BLOCKED','reason':str(e),**FIXED_NONPOSTING};rc=1
    print(json.dumps(out,indent=2,sort_keys=True));return rc
if __name__=='__main__':sys.exit(main())
