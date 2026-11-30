import OMAStatements.S_mo_406096

open OMA.S_mo_406096

theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  have hsmall : (Finset.range 2) ⊆ Finset.range (k+1) := Finset.range_mono (by omega)
  have hab : 1+p⁻¹ ≤ abundance p k := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsmall
      (f := fun j => (p⁻¹)^j) (fun j _ _ => by positivity)
    simpa [abundance, Finset.sum_range_succ] using hs
  have hratio : 1 ≤ abundance p k*(p/(p+1)) := by
    calc
      1 = (1+p⁻¹)*(p/(p+1)) := by field_simp <;> ring
      _ ≤ abundance p k*(p/(p+1)) := mul_le_mul_of_nonneg_right hab (by positivity)
  constructor
  · intro a b hab'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio hab') (by positivity)
  · simp [bound]