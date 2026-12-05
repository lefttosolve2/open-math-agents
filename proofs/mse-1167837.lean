import OMAStatements.S_mse_1167837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1167837.main := by
  intro G _ H N _ _ hHN h hh n hn
  have hmem : h * n * h⁻¹ * n⁻¹ ∈ H ⊓ N := by
    constructor
    · have h1 : n * h⁻¹ * n⁻¹ ∈ H := Subgroup.Normal.conj_mem inferInstance h⁻¹ (H.inv_mem hh) n
      have h2 := H.mul_mem hh h1
      simpa [mul_assoc] using h2
    · have h1 : h * n * h⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance n hn h
      exact N.mul_mem h1 (N.inv_mem hn)
  rw [hHN, Subgroup.mem_bot] at hmem
  have h3 : h * n * h⁻¹ = n := mul_inv_eq_one.mp hmem
  calc h * n = (h * n * h⁻¹) * h := by group
    _ = n * h := by rw [h3]
