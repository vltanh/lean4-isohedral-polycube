#!/usr/bin/env python3
"""Check the axioms of the library and the Palomar solution after lake build."""
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main():
    sources = sorted((ROOT / "IsohedralPolycube").rglob("*.lean"))
    sources.extend([ROOT / "IsohedralPolycube.lean", ROOT / "Palomar/Solution.lean"])
    modules = [".".join(path.relative_to(ROOT).with_suffix("").parts) for path in sources]
    imports = "\n".join(f"import all {module}" for module in modules)
    audit = ROOT / ".lake/isohedral-axiom-audit.lean"
    audit.write_text("module\n\npublic meta import Lean.Elab.Command\n"
                     + imports + "\n\n" + (ROOT / "scripts/Audit.lean.in").read_text())
    subprocess.run(["lake", "env", "lean", str(audit)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
