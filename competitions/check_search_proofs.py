"""Re-elaborate the competition lemmas and replay their declarations over pinned Mathlib."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCES = [
    HERE / "santa-2026/certificates/HelperExchange.lean",
    HERE / "santa-2026/certificates/CutInterfaces.lean",
    HERE
    / "google-verifiable-quantum-circuit-compilation/dqi_research/GaugeProfile.lean",
    HERE
    / "google-verifiable-quantum-circuit-compilation/dqi_research/ParityReadout.lean",
    HERE
    / "google-verifiable-quantum-circuit-compilation/chemistry_research/NormalizationFloor.lean",
    HERE
    / "google-verifiable-quantum-circuit-compilation/inverse_research/RootClosure.lean",
]
AUDIT = """
open Lean in
run_cmd
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut project : Std.HashMap Name ConstantInfo := {}
  for (name, info) in (← getEnv).constants.toList do
    if (`SantaCompetition.HelperExchange).isPrefixOf name ||
        (`SantaCompetition.CutInterfaces).isPrefixOf name ||
        (`QuantumCompetition.GaugeProfile).isPrefixOf name ||
        (`QuantumCompetition.ParityReadout).isPrefixOf name ||
        (`QuantumCompetition.NormalizationFloor).isPrefixOf name ||
        (`QuantumCompetition.RootClosure).isPrefixOf name then
      unless info.isUnsafe || info.isPartial do
        for ax in (← collectAxioms name) do
          unless allowed.contains ax do throwError "{name} depends on {ax}"
        project := project.insert name info
  unless project.contains `SantaCompetition.HelperExchange.two_value_support &&
      project.contains `SantaCompetition.CutInterfaces.least_optimum_nested &&
      project.contains `SantaCompetition.HelperExchange.live_write_lower_bound &&
      project.contains `QuantumCompetition.GaugeProfile.exists_large_of_sum &&
      project.contains `QuantumCompetition.GaugeProfile.quadratic_roots &&
      project.contains `QuantumCompetition.GaugeProfile.splice_optimum &&
      project.contains `QuantumCompetition.GaugeProfile.earliest_pair_count &&
      project.contains `QuantumCompetition.ParityReadout.aggregate &&
      project.contains `QuantumCompetition.ParityReadout.odd_amplitude &&
      project.contains `QuantumCompetition.ParityReadout.large_fiber &&
      project.contains `QuantumCompetition.NormalizationFloor.column_bound &&
      project.contains `QuantumCompetition.NormalizationFloor.factor_floor &&
      project.contains `QuantumCompetition.NormalizationFloor.strict_radicand_floor &&
      project.contains `QuantumCompetition.RootClosure.reach_iff_all_closed do
    throwError "missing expected declarations"
  let base ← importModules #[{ module := `Mathlib }] {}
  let checked ← Environment.replay project base
  for (name, _) in project.toList do
    if base.contains name || !checked.contains name then throwError "replay failed at {name}"
  logInfo m!"Kernel replay passed for {project.size} competition declarations."
"""

if __name__ == "__main__":
    for source in SOURCES:
        subprocess.run(
            ["lake", "env", "lean", str(source)], cwd=HERE.parent / "formal", check=True
        )
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "CompetitionAudit.lean"
        body = "\n".join(
            "\n".join(
                line
                for line in source.read_text(encoding="utf-8").splitlines()
                if not line.startswith("import ")
            )
            for source in SOURCES
        )
        path.write_text(
            "import Mathlib\nimport Lean.Replay\n" + body + "\n" + AUDIT,
            encoding="utf-8",
        )
        subprocess.run(
            ["lake", "env", "lean", str(path)], cwd=HERE.parent / "formal", check=True
        )
