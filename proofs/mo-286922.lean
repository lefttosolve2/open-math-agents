import OMAStatements.S_mo_286922
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_286922.main := by
  classical
  intro n
  let F : Fin 3 → Finset (MvPolynomial (Fin n) ℂ) := fun i =>
    if i = 0 then Finset.univ.image (fun j : Fin n => X j) else ∅
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i P hP
    by_cases hi : i = 0
    · subst i
      simp only [F, ↓reduceIte, Finset.mem_image] at hP
      obtain ⟨j, hj, rfl⟩ := hP
      simpa using (MvPolynomial.irreducible_mul_X_add 1 0 j one_ne_zero (by simp) (by simp) (by exact isRelPrime_one_left))
    · simp [F, hi] at hP
  · intro P h
    simp only [F] at h
    simp at h
  · intro i j k hij hik hjk P hP Q hQ
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · exact False.elim (hij (by omega))
      · simp [F, hj] at hQ
    · simp [F, hi] at hP
  · refine ⟨fun i => X i, MvPolynomial.algebraicIndependent_X (Fin n) ℂ, ?_⟩
    intro i
    refine ⟨0, ?_⟩
    simp [F]
