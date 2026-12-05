import Mathlib
/-! # Darboux integral for non-polynomial ODEs
https://mathoverflow.net/questions/451253

A smooth cofactor-space version: the count is controlled by the dimension of
a common space of cofactors, not by polynomial degree. Independence of the
centered log factors on the domain rules out constant Darboux products.
-/
namespace OMA.S_mo_451253
open scoped BigOperators
abbrev Pt (n : ℕ) := Fin n → ℝ
noncomputable def field {n m : ℕ} (ψ : Fin m → Pt n → ℝ) (a : Fin n → Fin m → ℝ) (x : Pt n) : Pt n := fun j => ∑ i, a j i * ψ i x
noncomputable def factor {n m : ℕ} (ψ : Fin m → Pt n → ℝ) (b : Fin m → ℝ) (x : Pt n) : ℝ := ∑ i, b i * ψ i x
noncomputable def integral {n p : ℕ} (g : Fin p → Pt n → ℝ) (c : Fin p → ℝ) (x : Pt n) : ℝ := Real.exp (∑ i, c i * Real.log (g i x))
theorem main : ∀ (n m p r : ℕ), 0 < n → r < p → ∀ (ψ : Fin m → Pt n → ℝ),
 (∀ i (k : ℕ), ContDiff ℝ k (ψ i)) → ∀ (a : Fin n → Fin m → ℝ) (b : Fin p → Fin m → ℝ)
 (K : Fin p → Pt n → ℝ) (H : Fin r → Pt n → ℝ) (q : Fin p → Fin r → ℝ),
 (∀ i x, K i x = ∑ j, q i j * H j x) →
 (∀ i x, fderiv ℝ (factor ψ (b i)) x (field ψ a x) = K i x * factor ψ (b i) x) →
 ∀ (U : Set (Pt n)), IsOpen U → ∀ x₀ : Pt n, x₀ ∈ U →
 (∀ i (x : Pt n), x ∈ U → factor ψ (b i) x ≠ 0) →
 LinearIndependent ℝ (fun i (x : U) => Real.log (factor ψ (b i) x.1) - Real.log (factor ψ (b i) x₀)) →
 ∃ c : Fin p → ℝ, (∃ x : Pt n, x ∈ U ∧ integral (fun i => factor ψ (b i)) c x ≠ integral (fun i => factor ψ (b i)) c x₀) ∧
 ∀ x : Pt n, x ∈ U → fderiv ℝ (integral (fun i => factor ψ (b i)) c) x (field ψ a x) = 0 := by sorry
end OMA.S_mo_451253
