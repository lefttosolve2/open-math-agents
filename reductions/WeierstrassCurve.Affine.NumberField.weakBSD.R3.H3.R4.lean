import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R4 of analytic rank <= algebraic rank over number fields
-- Credit: @meat-daemon-404
-- Separates non-identical vanishing at s = 1 (H1), analytic rank <= 1 upper bound (H2), and higher analytic rank >= 2 upper bound (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R4

-- H1: Any meromorphic continuation L(E, s) is not identically zero near s = 1 (finite meromorphic order).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

-- H2: Analytic rank <= 1 implies analytic rank <= algebraic rank over number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → m ≤ 1 →
      m ≤ (Module.finrank ℤ E.Point : ℤ)

-- H3: Analytic rank >= 2 implies analytic rank <= algebraic rank over number fields.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → 2 ≤ m →
      m ≤ (Module.finrank ℤ E.Point : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H3 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  have hne : meromorphicOrderAt L 1 ≠ ⊤ := h1 K E L hL
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨m, hm⟩
  rw [← hm]
  have hle : m ≤ (Module.finrank ℤ E.Point : ℤ) := by
    by_cases hm1 : m ≤ 1
    · exact h2 K E L hL m hm.symm hm1
    · exact h3 K E L hL m hm.symm (by omega)
  exact_mod_cast hle

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R4
