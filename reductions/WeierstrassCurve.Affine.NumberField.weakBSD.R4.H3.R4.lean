import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R4 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3
-- Credit: @LiJiaHua1024

/-! Split the one-unit central-order rank window by base field degree `[K : ℚ]`
and Mordell-Weil algebraic rank `Module.finrank ℤ E.Point`:

* `H1` isolates degree-one base fields with algebraic rank at most 1 (the
  classical rational low-rank regime accessible via modularity, Gross-Zagier,
  and Kolyvagin).
* `H2` isolates degree-one base fields with algebraic rank at least 2 (the open
  higher-rank rational regime).
* `H3` isolates number fields of degree at least 2 (the general higher-degree
  number-field regime). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R4

/-- One-unit rank window over degree-one number fields with algebraic rank at most 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℚ K = 1 ∧ Module.finrank ℤ E.Point ≤ 1 →
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧
      (Module.finrank ℤ E.Point : ℤ) - 1 ≤ m ∧
      m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

/-- One-unit rank window over degree-one number fields with algebraic rank at least 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℚ K = 1 ∧ 2 ≤ Module.finrank ℤ E.Point →
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧
      (Module.finrank ℤ E.Point : ℤ) - 1 ≤ m ∧
      m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

/-- One-unit rank window over number fields of degree at least 2. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℚ K →
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧
      (Module.finrank ℤ E.Point : ℤ) - 1 ≤ m ∧
      m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H3 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hdeg : Module.finrank ℚ K = 1
  · by_cases hr : Module.finrank ℤ E.Point ≤ 1
    · exact @h1 K _ _ _ E _ L hL ⟨hdeg, hr⟩
    · exact @h2 K _ _ _ E _ L hL ⟨hdeg, by omega⟩
  · exact @h3 K _ _ _ E _ L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R4
