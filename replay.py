#!/usr/bin/env python3
"""Run without flags for the hash and dependency audit; --replay for Lean."""
from pathlib import Path
import argparse, hashlib, json, os, subprocess
p=argparse.ArgumentParser()
p.add_argument('--replay', action='store_true')
p.add_argument('--mathlib', type=Path, help='Root of Mathlib on the pinned commit, with dependencies built.')
a=p.parse_args()
root=Path(__file__).resolve().parent
src=root/'src'
m=json.loads((root/'manifest.json').read_text(encoding='utf-8'))
sources=m['sources']
exists, visiting, order=set(),set(),[]
def top(k):
    if k in exists:return
    if k in visiting: raise RuntimeError(f'Import cycle {k}')
    visiting.add(k)
    for x in sources[k]['imports']:
        if x in sources:top(x)
        elif not (x.startswith('Mathlib.') or x in {'Mathlib','Lean','Mathlib.Init'}):raise RuntimeError(f'Unknown dependency {x}')
    visiting.remove(k)
    exists.add(k)
    order.append(k)
for k in sources: top(k)
for k,row in sources.items():
    f=src/row['file']
    if hashlib.sha256(f.read_bytes()).hexdigest()!=row['sha256']:raise RuntimeError(f'Wrong SHA256 {k}')
if hashlib.sha256((root/'OfficialPinned.lean').read_bytes()).hexdigest()!=m['official_sha256']:raise RuntimeError('Wrong official statement')
print(f'{len(order)} source hashes and dependency paths verified.')
if a.replay:
    if not a.mathlib: p.error('--replay requires --mathlib')
    lib=a.mathlib.resolve()
    if subprocess.check_output(['git','rev-parse','HEAD'],cwd=lib,text=True).strip()!=m['mathlib']:
        raise RuntimeError('Mathlib commit differs')
    out=root/'build'
    dep=lib/'.lake'/'build'/'lib'/'lean'
    env=os.environ.copy()
    pkgs=sorted((lib/'.lake'/'packages').glob('*/.lake/build/lib/lean'))
    env['LEAN_PATH']=os.pathsep.join(map(str,[out,dep,*pkgs]))
    for k in order:
        f=src/sources[k]['file']
        target=out/Path(*k.split('.')).with_suffix('.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        if target.exists() and target.stat().st_mtime>=f.stat().st_mtime: continue
        print(f'checking {k}',flush=True)
        subprocess.run(['lean','-o',str(target),str(f)],cwd=src,env=env,check=True)
