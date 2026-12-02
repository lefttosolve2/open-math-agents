import OMAStatements.S_mo_298698
import Mathlib
open Polynomial
private lemma bin (d : ℕ) (hd : 0 < d) (c : ℤ) :
    (X^d + C c : Polynomial ℤ).natDegree = d ∧ (X^d + C c : Polynomial ℤ).support.card ≤ 2 := by
  constructor
  · rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp [hd]
  · refine (Finset.card_le_card support_add).trans ((Finset.card_union_le _ _).trans ?_)
    have h := Finset.card_le_card (support_C_subset c)
    simp only [support_X_pow, Finset.card_singleton] at *
    omega

theorem OMA.solution : type_of% @OMA.S_mo_298698.main := by
  intro M d hM hd
  let f : Polynomial ℤ := X^d + C (-1)
  let g : Polynomial ℤ := X^d + C ((M : ℤ)-1)
  refine ⟨f,g,f,(bin d hd _).1,(bin d hd _).1,(bin d hd _).1,(bin d hd _).2,(bin d hd _).2,(bin d hd _).2,dvd_rfl,?_,?_⟩
  · intro u hu hv
    have he : g - f = C (M : ℤ) := by simp [g,f]
    have hh := dvd_sub hv hu
    rw [he] at hh
    have hl := natDegree_le_of_dvd hh (show C (M : ℤ) ≠ 0 by simp; omega)
    simpa using hl
  · intro n hn hdiv
    rcases hdiv with ⟨k, rfl⟩
    simp [f,g]
