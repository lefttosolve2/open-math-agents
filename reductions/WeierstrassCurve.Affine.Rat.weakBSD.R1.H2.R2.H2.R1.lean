import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the finiteness of every `2^n`-torsion layer of the Tate-Shafarevich
group `E.tateShafarevich` for an elliptic curve `E` over `ℚ` by Mordell-Weil
rank `Module.finrank ℤ E.Point` into three arithmetic regimes:
H1: rank 0 (`Module.finrank ℤ E.Point = 0`, where Kolyvagin's Euler system
    gives finiteness of `Sha(E)` unconditionally under analytic rank 0);
H2: rank 1 (`Module.finrank ℤ E.Point = 1`, where Gross-Zagier and Kolyvagin
    control the 2-primary Tate-Shafarevich group);
H3: higher rank (`2 ≤ Module.finrank ℤ E.Point`, where finiteness of the
    `2^n`-torsion layers of `Sha(E)` is proved via `2^n`-Selmer descent). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H2_R1

/-- Finiteness of every `2^n`-torsion layer of `Sha(E)` for rank-0 curves over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    Module.finrank ℤ E.Point = 0 →
    Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}

/-- Finiteness of every `2^n`-torsion layer of `Sha(E)` for rank-1 curves over `ℚ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    Module.finrank ℤ E.Point = 1 →
    Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}

/-- Finiteness of every `2^n`-torsion layer of `Sha(E)` for higher-rank curves over `ℚ`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    2 ≤ Module.finrank ℤ E.Point →
    Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2.H2 := by
  intro h0 h1 h2 E _ n
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · exact h0 E n hr0
  · by_cases hr1 : Module.finrank ℤ E.Point = 1
    · exact h1 E n hr1
    · exact h2 E n (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H2_R1
