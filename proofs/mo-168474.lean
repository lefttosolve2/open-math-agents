import OMAStatements.S_mo_168474
import Mathlib

-- v = e_0 - e_1: entries in {-1, 0, 1}, nonzero, and total sum 0.

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp [a, b] at this
  refine ⟨fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0), ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h a
    simp [hab] at h1
  · intro i
    show (if i = a then (1 : ℤ) else 0) - (if i = b then 1 else 0) = -1 ∨
      (if i = a then (1 : ℤ) else 0) - (if i = b then 1 else 0) = 0 ∨
      (if i = a then (1 : ℤ) else 0) - (if i = b then 1 else 0) = 1
    by_cases h1 : i = a
    · have h2 : i ≠ b := fun h => hab (h1.symm.trans h)
      rw [if_pos h1, if_neg h2]; right; right; norm_num
    · by_cases h2 : i = b
      · rw [if_neg h1, if_pos h2]; left; norm_num
      · rw [if_neg h1, if_neg h2]; right; left; norm_num
  · intro _
    simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
