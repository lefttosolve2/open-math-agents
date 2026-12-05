import OMAStatements.S_arxiv_2310_20600
import Mathlib

/-!
Both sides are products over S. The left side equals the product of the factors
q ^ e * (1 + 1 / q) / 2, and each factor is at least q * (1 + 1 / q) / 2 = (q + 1) / 2,
which is at least 3 / 2 since q is at least 2.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20600.main := by
  intro ι S q e hq he
  have hL : (∏ i ∈ S, q i ^ e i) * (∏ i ∈ S, (1 + 1 / q i)) / 2 ^ S.card
      = ∏ i ∈ S, (q i ^ e i * (1 + 1 / q i) / 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  have hR : (3 / 2 : ℚ) ^ S.card = ∏ _i ∈ S, (3 / 2 : ℚ) := by
    rw [Finset.prod_const]
  rw [ge_iff_le, hL, hR]
  apply Finset.prod_le_prod (fun _ _ => by norm_num)
  intro i hi
  have hq2 := hq i hi
  have hpos : 0 < q i := by linarith
  have h1 : q i ≤ q i ^ e i := le_self_pow₀ (by linarith) (Nat.pos_iff_ne_zero.mp (he i hi))
  have h2 : 0 ≤ 1 + 1 / q i := by
    have := one_div_pos.mpr hpos
    linarith
  have h3 : q i * (1 + 1 / q i) = q i + 1 := by
    rw [mul_add, mul_one, mul_one_div_cancel hpos.ne']
  have h4 := mul_le_mul_of_nonneg_right h1 h2
  rw [h3] at h4
  linarith
