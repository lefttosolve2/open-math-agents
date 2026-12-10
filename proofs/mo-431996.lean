import OMAStatements.S_mo_431996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs0 hs1
  apply Finset.sum_le_sum
  intro i _
  have ha' := ha i; have hb' := hb i; have hc' := hc i
  have hai : a i ≤ 1 := by linarith [hab i]
  have hbi : b i ≤ 1 := by linarith [hab i]
  have hx : c i * a i * c i = (c i * c i) * a i := by ring
  have hy : c i * b i * c i = (c i * c i) * b i := by ring
  rw [hx, hy]
  set C := c i * c i with hC
  have hC0 : 0 ≤ C := mul_self_nonneg _
  have hxa : 0 ≤ C * a i := mul_nonneg hC0 ha'
  rw [Real.rpow_one_add' hxa (by linarith)]
  rw [Real.mul_rpow hC0 ha', Real.mul_rpow hC0 hb']
  -- LHS: (C a) * (C^s a^s) * b ; RHS: C^s b^s * (C a)
  have h1 : a i ^ s ≤ 1 := Real.rpow_le_one ha' hai hs0.le
  have h2 : b i ≤ b i ^ s := by
    have := Real.rpow_le_rpow_of_exponent_ge' hb' hbi hs0.le hs1.le
    simpa using this
  have hCs : 0 ≤ C ^ s := Real.rpow_nonneg hC0 s
  have has : 0 ≤ a i ^ s := Real.rpow_nonneg ha' s
  have key : a i ^ s * b i ≤ b i ^ s := by
    calc a i ^ s * b i ≤ 1 * b i := by exact mul_le_mul_of_nonneg_right h1 hb'
      _ = b i := one_mul _
      _ ≤ b i ^ s := h2
  have := mul_le_mul_of_nonneg_left key (mul_nonneg hxa hCs)
  nlinarith [this]
