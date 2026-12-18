"""Compile all local modules in a clean directory and check named axiom reports."""
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
src = root / 'lean'
os.chdir(src)
files = {p.stem: p.read_text() for p in sorted(src.glob('*.lean'))}
if not files:
    sys.exit("No Lean files to check")
version = subprocess.check_output(['lean','--version'],text=True).strip()
print(version, flush=True)
if 'version 4.33.1,' not in version:
    sys.exit("Use the pinned Lean toolchain")
graph = {k: sorted(set(re.findall(r'^import\s+([\w.]+)', text, re.M)) & files.keys())
         for k, text in files.items()}
ban = re.compile(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b')
report = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)
count = 0
with TemporaryDirectory() as temp:
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(filter(None,[temp,env.get("LEAN_PATH")]))
    for name in TopologicalSorter(graph).static_order():
        path = name + '.lean'
        print('Checking', path, flush=True)
        if match := ban.search(files[name]):
            sys.exit(f'Unexpected {match.group()} in {name}')
        out = Path(temp) / (name + '.olean')
        proc = subprocess.run(['lean','-DwarningAsError=true','-R','.','-o',str(out),path],
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env)
        log = proc.stdout
        print(log,end='',flush=True)
        if proc.returncode or not out.is_file() or re.search(r'warning:|error:|sorryAx',log):
            sys.exit("Lean check failed for " + name)
        expected = re.findall(r'^#print axioms (\S+)',files[name],re.M)
        seen = report.findall(log)
        if [k for k,_ in seen] != expected:
            sys.exit("Missing or unexpected report for " + name)
        for k, axioms in seen:
            if axioms and set(axioms.split(', ')) - {'propext','Classical.choice','Quot.sound'}:
                sys.exit("Unexpected dependency for " + k)
        count += len(seen)
    if not count:
        sys.exit("No axiom reports")
    print(f"Checked {len(files)} modules and {count} axiom reports.")
