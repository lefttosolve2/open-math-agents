import Mathlib

/-!
# Boundary Hölder obstruction from a fractional Green kernel

https://mathoverflow.net/questions/71203

The question derives a boundary regularity obstruction from a lower bound
on the Dirichlet Green kernel and its integral representation. For nonzero
nonnegative smooth forcing vanishing near the boundary of a domain,
the solution cannot be pointwise Hölder of order greater than half the
operator order at a boundary point approachable along interior normals.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace OMA.S_mo_71203

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def boundaryDistance {n : ℕ} (Ω : Set (Space n)) (x : Space n) : ℝ :=
  infDist x (frontier Ω)

noncomputable def kernelBound {n : ℕ} (Ω : Set (Space n)) (α : ℝ)
    (x y : Space n) : ℝ :=
  (boundaryDistance Ω x ^ (α / 2) * boundaryDistance Ω y ^ (α / 2)) /
    (dist x y ^ ((n : ℝ) - α) *
      (max (dist x y ^ (2 : ℕ)) (boundaryDistance Ω x * boundaryDistance Ω y)) ^ (α / 2))

theorem main : ∀
    {n : ℕ} (hn : 0 < n) {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {p : Space n} (hp : p ∈ frontier Ω)
    {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {x : ℕ → Space n} (hx : ∀ m, x m ∈ Ω) (hxp : Tendsto x atTop (𝓝 p))
    (hnormal : ∀ m, boundaryDistance Ω (x m) = dist (x m) p)
    {f u : Space n → ℝ} {G : Space n → Space n → ℝ}
    (hsmooth : ContDiff ℝ ⊤ f) (hf : ∀ y ∈ Ω, 0 ≤ f y)
    (hnonzero : ∃ y ∈ Ω, f y ≠ 0)
    {ε : ℝ} (hε : 0 < ε)
    (hvanish : ∀ y ∈ Ω, boundaryDistance Ω y < ε → f y = 0)
    {k : ℝ} (hk : 0 < k)
    (hG : ∀ a ∈ Ω, ∀ b ∈ Ω, a ≠ b → k * kernelBound Ω α a b ≤ G a b)
    (hGi : ∀ a ∈ Ω, IntegrableOn (fun b ↦ G a b * f b) Ω)
    (hu : ∀ a ∈ Ω, u a = ∫ b in Ω, G a b * f b)
    (hup : u p = 0) {t : ℝ} (ht : α / 2 < t),
    ¬ ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
      ∀ a ∈ Ω, dist a p < r → |u a - u p| ≤ C * dist a p ^ t := by
  sorry

end OMA.S_mo_71203
