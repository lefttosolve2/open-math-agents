import OMAStatements.S_arxiv_2310_17837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17837.main := by
  intro F _ _ ψ A B x r hψ hr0 hr1 hx hA hB
  set S := ∑ i, A i.rev * B i with hSdef
  have hS : ‖S‖ ≤ r⁻¹ * r⁻¹ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    rw [norm_mul]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) (by positivity)
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 two_ne_zero
  have hx1 : ‖x - 1‖ < 1 := lt_of_le_of_lt hx hr2
  have hxn : ‖x‖ = 1 := by
    have e : x = 1 + (x - 1) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hx1.ne'),
      norm_one]
    exact max_eq_left hx1.le
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hxn
    exact zero_ne_one hxn
  have hdiff : ‖S / x - S‖ ≤ 1 := by
    have e : S / x - S = S * (1 - x) / x := by
      field_simp
    rw [e, norm_div, norm_mul, hxn, div_one, norm_sub_rev]
    calc ‖S‖ * ‖x - 1‖ ≤ (r⁻¹ * r⁻¹) * r ^ 2 :=
          mul_le_mul hS hx (norm_nonneg _) (by positivity)
      _ = 1 := by field_simp
  have h1 := hψ _ hdiff
  calc ψ (S / x) = ψ (S + (S / x - S)) := by rw [add_sub_cancel]
    _ = ψ S * ψ (S / x - S) := AddChar.map_add_eq_mul ψ _ _
    _ = ψ S := by rw [h1, mul_one]
