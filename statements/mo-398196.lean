import Mathlib

/-!
# A closed multiplicative two-form that is quasi-symplectic and degenerate

This gives the example requested in https://mathoverflow.net/questions/398196.
We use the pair Lie groupoid of three-dimensional real space with zero background
three-form. An arrow (x,y) goes from y to x, so multiplication in global coordinates
is (x,y,z) ↦ (x,z). The tangent space of the units is the diagonal and the
Lie algebroid at each unit is the first summand. On these identifications
the anchor is the identity, so its kernel-restriction condition is an equivalence
of membership. See Ping Xu, Momentum Maps and Morita Equivalence, Definition 2.5.
https://arxiv.org/abs/math/0307319
-/

open scoped ContDiff

namespace OMA.S_mo_398196

abbrev Base := ℝ × ℝ × ℝ
abbrev Arrow := Base × Base
abbrev TwoForm := Arrow → Arrow [⋀^Fin 2]→L[ℝ] ℝ

def Multiplicative (ω₂ : TwoForm) : Prop :=
  ∀ x y z (v : Fin 2 → Base × Base × Base),
    ω₂ (x, z) (fun i => ((v i).1, (v i).2.2)) =
      ω₂ (x, y) (fun i => ((v i).1, (v i).2.1)) +
      ω₂ (y, z) (fun i => ((v i).2.1, (v i).2.2))

def InKernel (ω₂ : TwoForm) (p v : Arrow) : Prop :=
  ∀ w : Arrow, ω₂ p ![v, w] = 0

def AnchorCondition (ω₂ : TwoForm) : Prop :=
  ∀ x a : Base, InKernel ω₂ (x, x) (a, 0) ↔ InKernel ω₂ (x, x) (a, a)

theorem main : ∃ ω₂ : TwoForm, ContDiff ℝ ∞ ω₂ ∧ (∀ p, extDeriv ω₂ p = 0) ∧
    Multiplicative ω₂ ∧ AnchorCondition ω₂ ∧
    (∃ p v, ω₂ p v ≠ 0) ∧ (∃ p v, v ≠ 0 ∧ InKernel ω₂ p v) := by
  sorry

end OMA.S_mo_398196
