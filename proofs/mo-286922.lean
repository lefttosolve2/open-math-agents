import OMAStatements.S_mo_286922
import Mathlib

/-!
Let the first family consist of the variables `X i` and let the other two families be empty. The
variables are irreducible of degree one and algebraically independent. No polynomial lies in all
three families, and the condition on pairs taken from two different families is vacuous, since one
of any two different families is empty.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286922.main := by
  intro n
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset (MvPolynomial (Fin n) ℂ),
      ∀ P, P ∈ A ↔ ∃ i : Fin n, MvPolynomial.X i = P :=
    ⟨Finset.univ.image fun i => MvPolynomial.X i, fun P => by simp⟩
  have h10 : ¬ ((1 : Fin 3) = 0) := by decide
  refine ⟨fun j => if j = 0 then A else ∅, ?_, ?_, ?_, ?_⟩
  · intro i P hP
    have hP' : P ∈ (if i = 0 then A else ∅) := hP
    split_ifs at hP' with hi
    · obtain ⟨k, rfl⟩ := (hA P).mp hP'
      exact ⟨MvPolynomial.X_prime.irreducible,
        le_of_eq_of_le (MvPolynomial.totalDegree_X k) one_le_two⟩
    · simp at hP'
  · rintro P ⟨-, h1, -⟩
    have h1' : P ∈ (if (1 : Fin 3) = 0 then A else ∅) := h1
    rw [if_neg h10] at h1'
    simp at h1'
  · intro i j k hij _ _ P hP Q hQ
    by_cases hi : i = 0
    · have hj : ¬ j = 0 := fun h => hij (hi.trans h.symm)
      have hQ' : Q ∈ (if j = 0 then A else ∅) := hQ
      rw [if_neg hj] at hQ'
      simp at hQ'
    · have hP' : P ∈ (if i = 0 then A else ∅) := hP
      rw [if_neg hi] at hP'
      simp at hP'
  · refine ⟨MvPolynomial.X, MvPolynomial.algebraicIndependent_X (Fin n) ℂ, fun i => ⟨0, ?_⟩⟩
    show MvPolynomial.X i ∈ (if (0 : Fin 3) = 0 then A else ∅)
    rw [if_pos rfl]
    exact (hA _).mpr ⟨i, rfl⟩
