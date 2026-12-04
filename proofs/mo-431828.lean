import OMAStatements.S_mo_431828
open OMA.S_mo_431828

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t he hk ht
  have hkpos : 0 < κ := lt_of_lt_of_le he hk
  have hd1 : 0 < 1+t*κ := by positivity
  have hd2 : 0 < 1+t*ε := by positivity
  constructor
  · change HasDerivAt (fun x : ℝ => κ / (1+x*κ)) (-(κ / (1+t*κ))^2) t
    have h := (hasDerivAt_const t κ).div
      ((hasDerivAt_const t 1).add ((hasDerivAt_id t).mul_const κ)) (ne_of_gt hd1)
    convert h using 1 <;> try rfl
    simp [div_pow, neg_div, pow_two, div_mul_div_comm]
  · have hid : (t+1/ε)⁻¹ = ε/(1+t*ε) := by
      field_simp <;> ring
    rw [hid, parallel, div_le_div_iff₀ hd2 hd1]
    nlinarith