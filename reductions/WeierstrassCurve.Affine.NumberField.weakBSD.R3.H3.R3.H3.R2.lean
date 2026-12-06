import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R2 of higher analytic rank <= algebraic rank over number fields
-- Credit: @meat-daemon-404
-- Separates non-identical vanishing at s = 1 (H1), analytic rank 2 (H2), and analytic rank >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R2

-- H1: Every Hasse-Weil meromorphic continuation L(E, s) is not identically zero near s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

-- H2: Analytic rank 2 implies algebraic rank >= 2 over number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (2 : WithTop ℤ) →
    2 ≤ Module.finrank ℤ E.Point

-- H3: Analytic rank m >= 3 implies m <= algebraic rank over number fields.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, 3 ≤ m → meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m ≤ (Module.finrank ℤ E.Point : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3.H3 := by
  intro h1 h2 h3 K _ _ _ E _ L hL hge2
  have hne : meromorphicOrderAt L 1 ≠ ⊤ := h1 K E L hL
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨m, hm⟩
  rw [← hm] at hge2 ⊢
  have hm2 : (2 : ℤ) ≤ m := WithTop.coe_le_coe.mp hge2
  have hle : m ≤ (Module.finrank ℤ E.Point : ℤ) := by
    by_cases heq2 : m = 2
    · subst heq2
      have h := h2 K E L hL hm.symm
      omega
    · exact h3 K E L hL m (by omega) hm.symm
  exact_mod_cast hle

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R2
