"""Create one blind-pilot workspace per task: extracted sources plus an empty Lake project."""
import shutil, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from extract_sources import LAB, dump

ROOT = Path(__file__).resolve().parents[1]
PILOT = {
    "p1": "contracts/commercial-vendor-customer/non-disclosure-agreement-counterparty-paper-review",
    "p2": "contracts/commercial-vendor-customer/saas-api-subscription-counterparty-paper-review/scenario-02",
    "p3": "contracts/pe-funds/general-partner-management-company-agreement-counterparty-paper-review",
    "p4": "contracts/real-estate/commercial-lease-counterparty-paper-review/scenario-02",
    "p5": "tax/draft-markup-of-proposed-stipulation-of-facts",
    "p6": "contracts/commercial-vendor-customer/saas-api-subscription-counterparty-paper-review/scenario-03",
}

for key, rel in PILOT.items():
    ws = ROOT / "pilot" / key
    task = dump(LAB / rel, ws / "sources")
    lean = ws / "lean"
    (lean / "Pilot").mkdir(parents=True, exist_ok=True)
    shutil.copy(ROOT / "lean/lean-toolchain", lean / "lean-toolchain")
    shutil.copy(ROOT / "lean/.gitignore", lean / ".gitignore")
    shutil.copy(ROOT / "lean/PrameyaRE/Prelude.lean", lean / "Pilot/Prelude.lean")
    (lean / "lakefile.toml").write_text(
        'name = "Pilot"\nversion = "0.1.0"\ndefaultTargets = ["Pilot"]\n\n[[lean_lib]]\nname = "Pilot"\n')
    root = lean / "Pilot.lean"
    if not root.exists():
        root.write_text("import Pilot.Prelude\n")
    (ws / "TASK.txt").write_text(rel + "\n")
    print(key, rel, "criteria:", len(task["criteria"]))
