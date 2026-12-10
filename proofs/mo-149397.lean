import OMAStatements.S_mo_149397
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  by_contra h
  push_neg at h
  have hlt : ∑ i, X i < ∑ _i : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ => h i)
  simp at hlt
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn'] at ht
  linarith
