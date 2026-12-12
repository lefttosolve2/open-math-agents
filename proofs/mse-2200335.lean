import OMAStatements.S_mse_2200335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2200335.main := by
  rintro ⟨I, hI⟩
  have h2 : (2 : ℚ) ∈ (I : Set ℚ) := by
    rw [hI]
    exact ⟨2, Ideal.subset_span (Set.mem_singleton 2), by simp⟩
  have h1 : (1 : ℚ) ∈ I := by
    have := I.mul_mem_left (1 / 2 : ℚ) h2
    norm_num at this
    exact this
  have h1' : (1 : ℚ) ∈ (I : Set ℚ) := h1
  rw [hI] at h1'
  obtain ⟨n, hn, hn1⟩ := h1'
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hn
  have hq : (n : ℚ) = 1 := by simpa using hn1
  have hn' : n = 1 := by exact_mod_cast hq
  subst hn'
  omega
