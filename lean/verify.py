"""Compile the paper certificates from clean sources and replay the proof objects."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
modules = "Ulyanov Blocks Probability Closure Critical Tours Rings Geometry Check".split()
with tempfile.TemporaryDirectory(prefix="snark_proof_") as folder:
    dest = Path(folder)
    env = dict(os.environ, LEAN_PATH=str(dest))
    for name in ["lean-toolchain"] + [m + ".lean" for m in modules]:
        shutil.copyfile(root / name, dest / name)

    def run(*cmd):
        print(" ".join(cmd), flush=True)
        subprocess.run(cmd, check=True, cwd=dest, env=env)

    run("lean", "--version")
    for m in modules:
        run("lean", "-o", m + ".olean", m + ".lean")
    for m in modules:
        run("leanchecker", "-v", m)
    print("All nine modules compiled and replayed.")

