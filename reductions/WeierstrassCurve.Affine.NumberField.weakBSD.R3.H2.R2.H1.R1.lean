import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H1.R1 of 2-descent index growth over number fields
-- Credit: @meat-daemon-404
-- Factors eventual D(n+1) = 2^rank * D(n) growth into the Mordell-Weil Theorem over number fields (H1) and an abstract finitely generated abelian group lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H1_R1

open Filter

-- H1: Mordell-Weil Theorem over number fields: E(K) is finitely generated over Z.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.Finite ℤ E.Point

-- H2: Abstract abelian group lemma: for any finitely generated Z-module A, |A / 2^n A| is positive and eventually doubles by 2^(rank A).
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module.Finite ℤ A],
    let D (n : ℕ) := Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range)
    ∀ᶠ n in atTop, 0 < D n ∧ D (n + 1) = 2 ^ (Module.finrank ℤ A) * D n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _
  haveI : Module.Finite ℤ E.Point := h1 K E
  exact h2 E.Point

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H1_R1
