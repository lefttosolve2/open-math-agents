import Mathlib

/-! # Stably triangular Ga actions
https://mathoverflow.net/questions/355170

Index the larger polynomial ring by finite chains of variables. The value of the
triangular derivation at a variable is the next variable, or zero at the end.
The surjective intertwining map realizes the original derivation on the quotient.
-/
namespace OMA.S_mo_355170
open MvPolynomial
abbrev A (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev Vars {n : ℕ} (k : Fin n → ℕ) := Σ i : Fin n, Fin (k i + 1)
abbrev B (K : Type*) [CommSemiring K] {n : ℕ} (k : Fin n → ℕ) := MvPolynomial (Vars k) K

theorem main : ∀ (K : Type*) [Field K] (n : ℕ) (D : Derivation K (A K n) (A K n)),
    (∀ p : A K n, ∃ m : ℕ, D^[m] p = 0) →
    ∃ (k : Fin n → ℕ) (T : Derivation K (B K k) (B K k)) (π : B K k →ₐ[K] A K n),
      (∀ (i : Fin n) (j : Fin (k i + 1)), T (X ⟨i,j⟩) =
        if h : j.val + 1 < k i + 1 then X ⟨i, ⟨j.val + 1,h⟩⟩ else 0) ∧
      (∀ (i : Fin n) (j : Fin (k i + 1)), π (X ⟨i,j⟩) = D^[j.val] (X i)) ∧
      Function.Surjective π ∧ (∀ p, π (T p) = D (π p)) ∧
      (RingHom.ker π).IsPrime ∧ Nonempty ((B K k ⧸ RingHom.ker π) ≃ₐ[K] A K n) := by sorry
end OMA.S_mo_355170
