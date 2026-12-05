import Mathlib

/-! # Characterization of all-orthogonal tensors
https://mathoverflow.net/questions/361610

A geometric characterization by minimization of squared Frobenius norm along
every elementary mode shear. -/

namespace OMA.S_mo_361610

abbrev Tensor {n : ℕ} (d : Fin n → ℕ) := ((k : Fin n) → Fin (d k)) → ℝ

abbrev Rest {n : ℕ} (d : Fin n → ℕ) (k : Fin n) :=
  (j : {j : Fin n // j ≠ k}) → Fin (d j.val)

def flatten {n : ℕ} {d : Fin n → ℕ} (S : Tensor d) (k : Fin n) :
    Matrix (Fin (d k)) (Rest d k) ℝ := fun i p =>
  S (fun j => if h : j = k then h.symm ▸ i else p ⟨j,h⟩)

def AllOrthogonal {n : ℕ} {d : Fin n → ℕ} (S : Tensor d) : Prop :=
  ∀ k, ∃ a : Fin (d k) → ℝ, ∀ i j,
    (∑ p, flatten S k i p * flatten S k j p) = if i = j then a i else 0

noncomputable def energy {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j)^2

noncomputable def shear {I J : Type*} [DecidableEq I] (M : Matrix I J ℝ) (i j : I) (t : ℝ) :
    Matrix I J ℝ := fun r p => if r = i then M r p + t * M j p else M r p

theorem main : ∀ (n : ℕ) (_ : 1 ≤ n) (d : Fin n → ℕ) (_ : ∀ k, 1 ≤ d k) (S : Tensor d),
    AllOrthogonal S ↔ ∀ k (i j : Fin (d k)), i ≠ j → ∀ t : ℝ,
      energy (flatten S k) ≤ energy (shear (flatten S k) i j t) := by sorry

end OMA.S_mo_361610
