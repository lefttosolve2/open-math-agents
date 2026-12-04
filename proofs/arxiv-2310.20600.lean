import OMAStatements.S_arxiv_2310_20600
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20600.main := by
  intro ι S q e hq he
  rw [← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_div_distrib]
  apply Finset.prod_le_prod (fun _ _ => by norm_num)
  intro i hi
  have h2 := hq i hi
  have h1 : q i ≤ q i ^ e i := le_self_pow₀ (by linarith) (Nat.pos_iff_ne_zero.mp (he i hi))
  have : q i * (1 + 1 / q i) = q i + 1 := by field_simp
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [show 0 ≤ 1 + 1 / q i by positivity]
