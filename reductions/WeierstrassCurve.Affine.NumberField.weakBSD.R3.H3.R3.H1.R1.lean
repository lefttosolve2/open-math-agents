import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H1.R1 of the Mordell-Weil Theorem over number fields
-- Credit: @meat-daemon-404
-- Classic Mordell-Weil descent over number fields: Weak Mordell-Weil (H1), height descent axioms (H2), and abstract height descent (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H1_R1

def HasHeightDescent (A : Type) [AddCommGroup A] : Prop :=
  ∃ (h : A → ℝ) (C1 C2 : ℝ),
    (∀ P : A, 0 ≤ h P) ∧
    (∀ B : ℝ, Set.Finite {P : A | h P ≤ B}) ∧
    (∀ P Q : A, h (P + Q) ≤ 2 * h P + 2 * h Q + C1) ∧
    (∀ P : A, 4 * h P ≤ h (2 • P) + C2)

-- H1: Weak Mordell-Weil theorem over number fields: E(K) / 2 E(K) is finite.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)

-- H2: Existence of a Neron-Tate / naive height function satisfying the descent axioms on E(K).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    HasHeightDescent E.Point

-- H3: Abstract Mordell-Weil descent theorem: finite A / 2A plus height descent implies finite generation over Z.
def H3 : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    Finite (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) →
    HasHeightDescent A →
    Module.Finite ℤ A

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  exact h3 E.Point (h1 K E) (h2 K E)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H1_R1
