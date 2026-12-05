import Mathlib
/-! # How does a conformal transformation affect the frame bundle metric of that manifold?
https://mathoverflow.net/questions/480798

This is the precise local form of the global answer.  In a local orthonormal
coframe, a tangent vector to the frame bundle is represented by a base velocity
and a Lie-algebra (vertical) velocity.  The displayed identity is therefore
independent of the choice of such a local trivialization and gives the change of
the metric defined by a connection and a fixed metric on SO(n).
-/
namespace OMA.S_mo_480798
open scoped ContDiff
noncomputable section
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def d {n} (i : Fin n) (f : V n → ℝ) (x : V n) := fderiv ℝ f x (Pi.single i 1)
def delta {n : ℕ} (a b : Fin n) : ℝ := if a = b then 1 else 0
/-- The torsion-free, metric-compatible structure equations at a point. -/
def LC {n} (e : V n → Mat n) (x : V n) (w : Fin n → Mat n) : Prop :=
  (∀ i a b, w i a b = -w i b a) ∧ ∀ i j a,
    d i (fun z => e z a j) x - d j (fun z => e z a i) x +
      ∑ b, (w i a b * e x b j - w j a b * e x b i) = 0
/-- In a local trivialization, the connection form evaluates on (v,A) as below. -/
def conn {n} (w : Fin n → Mat n) (v : V n) (A : Mat n) : Mat n :=
  fun a b => A a b + ∑ i, v i * w i a b
/-- The conformal correction to the connection form, with l=d(log sigma). -/
def shift {n} (l v : V n) : Mat n := fun a b => v a * l b - v b * l a
/-- The connection metric in the connection splitting, for a fixed vertical bilinear form k. -/
def bundleMetric {n} (t : ℝ) (K : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℝ) (w : Fin n → Mat n)
    (v u : V n) (A B : Mat n) := t^2 * (∑ i, v i * u i) + K (conn w v A) (conn w u B)
theorem main : ∀ (n : ℕ), 0 < n → ∀ (x : V n) (e : V n → Mat n) (s : V n → ℝ),
    (∀ a j, ContDiff ℝ ∞ (fun z => e z a j)) → ContDiff ℝ ∞ s → (∀ z, 0 < s z) →
    (∀ a j, e x a j = delta a j) → ∀ (w h : Fin n → Mat n), LC e x w →
    LC (fun z => s z • e z) x h → ∀ (K : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℝ) (v u : V n) (A B : Mat n),
    (∀ i j, A i j = - A j i) → (∀ i j, B i j = - B j i) →
    let l := fun i => d i s x / s x
    conn h v A = conn w v A + shift l v ∧
    bundleMetric (s x) K h v u A B = (s x)^2 * (∑ i, v i * u i) +
      K (conn w v A) (conn w u B) + K (shift l v) (conn w u B) +
      K (conn w v A) (shift l u) + K (shift l v) (shift l u) := by sorry
end
end OMA.S_mo_480798
