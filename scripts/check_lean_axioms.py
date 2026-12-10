#!/usr/bin/env python3
"""Require the standard Lean dependencies for every declaration in Axioms.lean."""

from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
audit_source = (root / "Axioms.lean").read_text()
declared_endpoints = re.findall(r"^#check (CmPeriodsRidout\.\w+)$", audit_source, re.M)
endpoint_name = (
    r"(?:paper_period|integral_period|omega3|scaled_lemniscate|elliptic_k)"
    r"_ridout(?:_reduced|_unconditional)?"
    r"|no_unbounded_twosided_profile|ellipticKHalf_eq_scaledLemniscatePeriod"
)
public_endpoints = {
    f"CmPeriodsRidout.{name}"
    for module in (root / "CmPeriodsRidout").glob("*.lean")
    for name in re.findall(rf"^theorem ({endpoint_name})\b", module.read_text(), re.M)
}
declarations = re.findall(r"^#print axioms (\S+)$", audit_source, re.M)
records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text())
reported = {
    name: {dependency.strip() for dependency in dependencies.split(",")}
    for name, dependencies in records
}
allowed = {"propext", "Classical.choice", "Quot.sound"}

if not declarations or len(set(declarations)) != len(declarations):
    raise SystemExit("Expected a nonempty list of distinct declarations.")
if len(declared_endpoints) != len(public_endpoints) or set(declared_endpoints) != public_endpoints:
    raise SystemExit("The endpoint list must include every public endpoint.")
if not public_endpoints.issubset(declarations):
    raise SystemExit("The axiom audit must include every public endpoint.")
if len(records) != len(declarations) or set(declarations) != reported.keys():
    raise SystemExit("The audit output is missing declarations or contains unexpected records.")
for name in declarations:
    if reported[name] != allowed:
        raise SystemExit(f"{name} depends on {sorted(reported[name])}, expected {sorted(allowed)}")
print(f"Verified the dependency set of {len(declarations)} declarations, including {len(public_endpoints)} endpoints.")
