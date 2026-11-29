import OMAStatements.S_mo_514799
import Mathlib

open Finset OMA.S_mo_514799

private theorem lower_iff (z : ℤ) (k : ℕ) (a b : List ℕ) (p q : ℕ) :
    lower z k a b p q ↔ z ≤ numerator k a b p q := by
  induction k generalizing a b p q with
  | zero => rfl
  | succ k ih =>
    rw [lower, numerator, le_inf'_iff]
    simp only [ih]
    apply forall₂_congr
    intro i hi
    constructor
    · rintro ⟨j, hj, hz⟩
      exact hz.trans (le_sup' (fun v => numerator k (i :: a) (v :: b) (p - i) (q - v)) hj)
    · intro hz
      obtain ⟨j, hj, he⟩ := exists_mem_eq_sup' (choices_nonempty k q)
        (fun v => numerator k (i :: a) (v :: b) (p - i) (q - v))
      exact ⟨j, hj, he ▸ hz⟩

private theorem upper_iff (z : ℤ) (k : ℕ) (a b : List ℕ) (p q : ℕ) :
    upper z k a b p q ↔ numerator k a b p q ≤ z := by
  induction k generalizing a b p q with
  | zero => rfl
  | succ k ih =>
    rw [upper, numerator]
    simp only [ih, ← sup'_le_iff (choices_nonempty k q)]
    constructor
    · rintro ⟨i, hi, hz⟩
      exact (inf'_le (fun v => (choices k q).sup' (choices_nonempty k q)
        fun j => numerator k (v :: a) (j :: b) (p - v) (q - j)) hi).trans hz
    · intro hz
      obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' (choices_nonempty k p)
        (fun v => (choices k q).sup' (choices_nonempty k q)
          fun j => numerator k (v :: a) (j :: b) (p - v) (q - j))
      exact ⟨i, hi, he ▸ hz⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem example_value : numerator 4 [] [] 9 9 = 1 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_514799.main := by
  refine ⟨?_, example_value⟩
  intro n m _ _
  exact ⟨(lower_iff _ _ _ _ _ _).mpr le_rfl, (upper_iff _ _ _ _ _ _).mpr le_rfl⟩
