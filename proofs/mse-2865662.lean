import OMAStatements.S_mse_2865662
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2865662.main := by
  rintro ⟨S, hS⟩
  have h1 : (fun _ => (1 : ℝ)) ∈ S := by
    rw [← SetLike.mem_coe, hS]
    intro i
    exact ⟨1, by simp⟩
  have h2 : ((1 : ℝ) / 2) • (fun _ : Fin 3 => (1 : ℝ)) ∈ S := S.smul_mem _ h1
  rw [← SetLike.mem_coe, hS] at h2
  simp only [Set.mem_setOf_eq] at h2
  obtain ⟨z, hz⟩ := h2 0
  have hz' : ((1 : ℝ) / 2) = z := by simpa using hz
  have a : (0 : ℝ) < z := by
    rw [← hz']
    norm_num
  have b : (z : ℝ) < 1 := by
    rw [← hz']
    norm_num
  have a' : 0 < z := by exact_mod_cast a
  have b' : z < 1 := by exact_mod_cast b
  omega
