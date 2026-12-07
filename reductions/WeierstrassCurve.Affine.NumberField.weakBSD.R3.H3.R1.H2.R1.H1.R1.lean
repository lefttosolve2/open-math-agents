import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R1.H1.R1 of trivial p-divisible Sha[p] existence
-- Credit: @meat-daemon-404
-- Splits existence of a prime p with trivial p-divisible Sha(E)[p] by number field degree: degree 1 (Q), degree 2 (quadratic), and degree >= 3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H1_R1

def HasTrivialPDivisibleSha (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] : Prop :=
  ∃ p : ℕ, p.Prime ∧ Subsingleton {x : E.tateShafarevich // p • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (p ^ j : ℕ) • y = x}

-- H1: Existence of a prime p with trivial p-divisible Sha(E)[p] over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasTrivialPDivisibleSha K E

-- H2: Existence of a prime p with trivial p-divisible Sha(E)[p] over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasTrivialPDivisibleSha K E

-- H3: Existence of a prime p with trivial p-divisible Sha(E)[p] over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasTrivialPDivisibleSha K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H1_R1
