import OMAReductions.R_oeis_a110096_R1
import Mathlib

-- Credit: @wqty123

open OMA.S_oeis_a110096

lemma pos_of_valid_witness {n k : ℕ} (h : IsValid n k) : 0 < a n := by
  classical
  have hex : ∃ z : ℕ, IsValid n z := ⟨k, h⟩
  rw [a, dif_pos hex]
  exact (Nat.find_spec hex).1

lemma valid_1 : IsValid 1 1 := by
  constructor
  · norm_num
  · intro i hi
    have hb1 := (Finset.mem_Icc.mp hi).1
    have hb2 := (Finset.mem_Icc.mp hi).2
    interval_cases i <;> norm_num

lemma valid_2 : IsValid 2 1 := by
  constructor
  · norm_num
  · intro i hi
    have hb1 := (Finset.mem_Icc.mp hi).1
    have hb2 := (Finset.mem_Icc.mp hi).2
    interval_cases i <;> norm_num

lemma valid_3 : IsValid 3 3 := by
  constructor
  · norm_num
  · intro i hi
    have hb1 := (Finset.mem_Icc.mp hi).1
    have hb2 := (Finset.mem_Icc.mp hi).2
    interval_cases i <;> norm_num

lemma valid_4 : IsValid 4 3 := by
  constructor
  · norm_num
  · intro i hi
    have hb1 := (Finset.mem_Icc.mp hi).1
    have hb2 := (Finset.mem_Icc.mp hi).2
    interval_cases i <;> norm_num

lemma valid_5 : IsValid 5 15 := by
  constructor
  · norm_num
  · intro i hi
    have hb1 := (Finset.mem_Icc.mp hi).1
    have hb2 := (Finset.mem_Icc.mp hi).2
    interval_cases i <;> norm_num

lemma valid_6 : IsValid 6 15 := by
  constructor
  · norm_num
  · intro i hi
    have hb1 := (Finset.mem_Icc.mp hi).1
    have hb2 := (Finset.mem_Icc.mp hi).2
    interval_cases i <;> norm_num

lemma valid_7 : IsValid 7 1605 := by
  constructor
  · norm_num
  · intro i hi
    have hb1 := (Finset.mem_Icc.mp hi).1
    have hb2 := (Finset.mem_Icc.mp hi).2
    interval_cases i <;> norm_num

lemma valid_8 : IsValid 8 1605 := by
  constructor
  · norm_num
  · intro i hi
    have hb1 := (Finset.mem_Icc.mp hi).1
    have hb2 := (Finset.mem_Icc.mp hi).2
    interval_cases i <;> norm_num

theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  intro n hn1 hn8
  interval_cases n
  · exact pos_of_valid_witness valid_1
  · exact pos_of_valid_witness valid_2
  · exact pos_of_valid_witness valid_3
  · exact pos_of_valid_witness valid_4
  · exact pos_of_valid_witness valid_5
  · exact pos_of_valid_witness valid_6
  · exact pos_of_valid_witness valid_7
  · exact pos_of_valid_witness valid_8
