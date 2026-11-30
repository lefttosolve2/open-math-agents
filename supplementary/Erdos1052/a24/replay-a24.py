"""Run with 'lake env python3 /path/to/replay-a24.py' from formal-conjectures."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess

source = Path(__file__).resolve().parent
roots = ['A24Reduction', 'A24Exclusion']

def dependencies():
    result = []
    def visit(name):
        if name in result:
            return
        text = (source / (name + '.lean')).read_text(encoding='utf8')
        for other in re.findall(r'^import (A24\w*)\s*$', text, re.MULTILINE):
            visit(other)
        result.append(name)
    for name in roots:
        visit(name)
    return result

if __name__ == '__main__':
    with TemporaryDirectory(prefix='erdos1052-a24-') as directory:
        env = dict(os.environ)
        env['LEAN_PATH'] = directory + os.pathsep + env.get('LEAN_PATH', '')
        for name in dependencies():
            print('Checking', name, flush=True)
            subprocess.run(['lean', '-j', '1', '--root='+str(source),
                            '-o', str(Path(directory)/(name+'.olean')),
                            str(source/(name+'.lean'))], env=env, check=True)
        audit = Path(directory)/'Audit.lean'
        audit.write_text('import A24Reduction\nimport A24Exclusion\n'
                         '#print axioms Erdos1052.Fifth73.witness_keeps_branch\n'
                         '#print axioms Erdos1052.Fifth73.exclusion_at_24\n', encoding='utf8')
        subprocess.run(['lean', '-j', '1', '--root='+directory, str(audit)], env=env, check=True)
