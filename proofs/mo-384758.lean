import OMAStatements.S_mo_384758
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Tactic.FinCases

-- Problem: closures of Z₁ - Y and Z₂ - Y versus the closure of Z₁ ∩ Z₂ - Y (MathOverflow 384758)
-- Proof: Z₁ ∩ Z₂ - Y is empty, and the closure of ∅ is ∅ (use f = 1). A polynomial vanishing
-- on the punctured line {(c t, t) : t ≠ 0} restricts to a one-variable polynomial with
-- infinitely many roots, hence zero, so it also vanishes at the origin.

namespace OMA.P384758

open OMA.S_mo_384758

theorem restrict (c t : ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval t (MvPolynomial.aeval ![Polynomial.C c * Polynomial.X, Polynomial.X] f) =
      MvPolynomial.eval ![c * t, t] f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, MvPolynomial.eval_X]
    fin_cases i <;> simp

theorem line (c : ℂ) (f : MvPolynomial (Fin 2) ℂ)
    (h : ∀ t : ℂ, t ≠ 0 → MvPolynomial.eval ![c * t, t] f = 0) :
    MvPolynomial.eval ![0, 0] f = 0 := by
  set g := MvPolynomial.aeval ![Polynomial.C c * Polynomial.X, Polynomial.X] f with hg
  have hinf : Set.Infinite {x | Polynomial.IsRoot g x} := by
    have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    show Polynomial.eval t g = 0
    rw [hg, restrict]
    exact h t ht
  have hg0 := Polynomial.eq_zero_of_infinite_isRoot g hinf
  have := restrict c 0 f
  rw [← hg, hg0, Polynomial.eval_zero, mul_zero] at this
  exact this.symm

end OMA.P384758

open OMA.S_mo_384758 OMA.P384758 in
theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro h
  have hmem : (![0, 0] : Fin 2 → ℂ) ∈ zcl (Z₁ \ Y) ∩ zcl (Z₂ \ Y) := by
    refine ⟨fun f hf => line 0 f fun t ht => hf _ ?_, fun f hf => line 1 f fun t ht => hf _ ?_⟩
    · simp [Z₁, Y, ht]
    · simp [Z₂, Y, ht]
  rw [h] at hmem
  have := hmem 1 (by
    rintro s ⟨⟨h1, h2⟩, h3⟩
    exact absurd (show s 1 = 0 by rw [← h2]; exact h1) h3)
  simp at this
