import Mathlib
/-! # Hermitian sectional curvature
https://mathoverflow.net/questions/332796

This is an explicit four-dimensional coordinate model. `metric` is the positive
quadratic metric, `raise` is its inverse, and `curv` is the coordinate curvature
formula obtained from the first-kind Koszul symbols and the displayed second
metric derivatives. Thus the quantified conditions are the usual pointwise
sectional-curvature conditions for this Riemannian metric and its complexification.
-/
namespace OMA.S_mo_332796
noncomputable section
abbrev V (K : Type*) := Fin 4 → K
def dot {K : Type*} [Field K] (a b : V K) := ∑ i, a i * b i
def j {K : Type*} [Field K] (a : V K) : V K := ![-a 1,a 0,-a 3,a 2]
def om {K : Type*} [Field K] (a b : V K) := dot (j a) b
def metric {K : Type*} [Field K] (p u v : V K) := (1+dot p p)*dot u v + 4*om p u*om p v
def raise {K : Type*} [Field K] (p a : V K) : V K := fun i => (a i-4*om p a*j p i/(1+5*dot p p))/(1+dot p p)
def ddg {K : Type*} [Field K] (a b u v : V K) := 2*dot a b*dot u v + 4*(om a u*om b v + om b u*om a v)
def dg {K : Type*} [Field K] (p a u v : V K) := 2*dot p a*dot u v + 4*(om a u*om p v + om p u*om a v)
def firstKind {K : Type*} [Field K] (p u v : V K) : V K := fun i => let e : V K := Pi.single i 1; (dg p u v e + dg p v u e - dg p e u v)/2
def curv {K : Type*} [Field K] (p u v z w : V K) := (ddg u w v z + ddg v z u w - ddg u z v w - ddg v w u z)/2 + dot (raise p (firstKind p u w)) (firstKind p v z) - dot (raise p (firstKind p u z)) (firstKind p v w)
theorem main : (∀ p a b : V ℝ, metric p (raise p a) b = dot a b) ∧
  ∃ r : ℝ, 0 < r ∧ (∀ p : V ℝ, ‖p‖ < r → ∀ u : V ℝ, u ≠ 0 → 0 < metric p u u) ∧
  (∀ p : V ℝ, ‖p‖ < r → ∀ u v : V ℝ, metric p u u = 1 → metric p v v = 1 → metric p u v = 0 → curv p u v u v ≤ 0) ∧
  ∃ u v : V ℂ, 0 < (curv 0 u v (fun i => star (u i)) (fun i => star (v i))).re := by sorry
end
end OMA.S_mo_332796
