import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the existence of arbitrarily large primes `p` with trivial `p`-torsion
in the Tate-Shafarevich group `Ш(E/K)` by the degree `[K : ℚ]` of the base
number field `K` into three arithmetic regimes:
H1: degree-1 number fields (isomorphic to `ℚ`, where modularity, Kato's Euler
    system, and Iwasawa main conjecture methods apply);
H2: quadratic number fields (where real quadratic modularity and imaginary
    quadratic Heegner-point / Kolyvagin Euler systems apply);
H3: number fields of degree at least 3 (the genuinely open higher-degree
    frontier). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H2_R1

/-- Arbitrarily large primes with trivial `p`-torsion in `Ш(E/K)` over degree-1 number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ x : E.tateShafarevich, p • x = 0 → x = 0

/-- Arbitrarily large primes with trivial `p`-torsion in `Ш(E/K)` over quadratic number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ x : E.tateShafarevich, p • x = 0 → x = 0

/-- Arbitrarily large primes with trivial `p`-torsion in `Ш(E/K)` over number fields of degree at least 3. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ x : E.tateShafarevich, p • x = 0 → x = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2.H2 := by
  intro h1 h2 h3 K _ _ _ E _ B
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1 B
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact h2 K E hd2 B
    · exact h3 K E (by omega) B

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H2_R1
