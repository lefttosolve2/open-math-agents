import OMAStatements.S_mo_334247
import Mathlib

open OMA.S_mo_334247 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_334247.main := by
  intro k _ _
  have hm (i : Fin 2) : IsMonomial (X i : MvPolynomial (Fin 2) k) :=
    ⟨_, 1, one_ne_zero, rfl⟩
  have hn : IsMonomial (-X 0 : MvPolynomial (Fin 2) k) :=
    ⟨_, -1, neg_ne_zero.mpr one_ne_zero, by rw [X, map_neg]⟩
  constructor
  · refine ⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ⟨1, one_ne_zero, by simp [map_sub]⟩,
      ?_, ?_, ?_, hm 0, hn, by simp⟩
    · intro h
      have e : (X 1 - X 0 : MvPolynomial (Fin 2) k) = X 1 := congrArg Prod.snd h
      have he : (X 0 : MvPolynomial (Fin 2) k) = 0 := by linear_combination -e
      exact X_ne_zero 0 he
    · simp [IsLead, X_ne_zero, support_X, wdeg]
    · simp [IsLead, X_ne_zero, support_X, wdeg]
  · refine ⟨X 0 + 1, X 1, X 0, X 1, 1, -1, ⟨1, one_ne_zero, by simp [map_add]⟩,
      ?_, ?_, ?_, hm 0, hm 1, by simp⟩
    · intro h
      have e : (X 0 + 1 : MvPolynomial (Fin 2) k) = X 0 := congrArg Prod.fst h
      exact one_ne_zero (show (1 : MvPolynomial (Fin 2) k) = 0 by linear_combination e)
    · simp [IsLead, X_ne_zero, support_X, support_one, wdeg]
    · simp [IsLead, X_ne_zero, support_X, wdeg]
