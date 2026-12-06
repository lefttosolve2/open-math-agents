import Mathlib
/-! # Completeness versus geodesic completeness
https://mathoverflow.net/questions/450695

In global coordinates on the affine plane a connection is specified by its smooth
Christoffel bilinear map. A frame is given by its two independent columns.
-/
namespace OMA.S_mo_450695
open scoped ContDiff
abbrev P := ℝ × ℝ
def det (u w : P) : ℝ := u.1*w.2-u.2*w.1
abbrev Coeff := P → P → P → P
def Connection (G : Coeff) : Prop :=
  ContDiff ℝ ∞ (fun z : P × P × P => G z.1 z.2.1 z.2.2) ∧
  (∀ x u v w, G x (u+v) w = G x u w + G x v w) ∧
  (∀ x (a : ℝ) u w, G x (a • u) w = a • G x u w) ∧
  (∀ x u v w, G x u (v+w) = G x u v + G x u w) ∧
  (∀ x (a : ℝ) u w, G x u (a • w) = a • G x u w)
def Geo (G : Coeff) : Prop := ∀ p s : P, ∃ x u : ℝ → P,
  x 0 = p ∧ u 0 = s ∧ ∀ t, HasDerivAt x (u t) t ∧ HasDerivAt u (-G (x t) (u t) (u t)) t
def Cartan (G : Coeff) : Prop := ∀ p e f v a b : P, det e f ≠ 0 → ∃ x u w : ℝ → P,
  x 0 = p ∧ u 0 = e ∧ w 0 = f ∧ ∀ t, det (u t) (w t) ≠ 0 ∧
  let s := v.1 • u t + v.2 • w t
  HasDerivAt x s t ∧ HasDerivAt u (a.1 • u t + a.2 • w t - G (x t) s (u t)) t ∧
  HasDerivAt w (b.1 • u t + b.2 • w t - G (x t) s (w t)) t
theorem main : ∀ G : Coeff, Connection G → Geo G → Cartan G := by sorry
end OMA.S_mo_450695
