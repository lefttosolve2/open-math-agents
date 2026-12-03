import OMAStatements.S_mo_121134

open MeasureTheory Set
theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  intro hi
  have hm := hi.mul_continuousOn (g := fun x : ℝ => -(1+x)) (by fun_prop)
  have he : IntervalIntegrable (fun x : ℝ => (x-1)⁻¹) volume (1/2) (3/2) := by
    apply hm.congr_uIoo
    intro x hx
    have hx' : 1/2 < x ∧ x < 3/2 := by rwa [Set.uIoo_of_lt (by norm_num : (1/2:ℝ)<3/2)] at hx
    change 1/(1-x^2) * -(1+x) = (x-1)⁻¹
    by_cases h1 : x=1
    · simp [h1]
    · have hsq : 1-x^2 ≠ 0 := by
        intro h
        have hf : (1-x)*(1+x) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hf with e | e
        · exact h1 (by linarith)
        · linarith [hx'.1]
      field_simp [hsq, sub_ne_zero.mpr h1]
      <;> ring
  have h := intervalIntegrable_sub_inv_iff.mp he
  norm_num [Set.uIcc_of_le (by norm_num : (1/2:ℝ)≤3/2)] at h
