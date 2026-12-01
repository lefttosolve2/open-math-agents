import OMAStatements.S_arxiv_2504_18739
import Mathlib
open OMA.S_arxiv_2504_18739
open scoped BigOperators
 theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_18739.main) := by
  intro h
  let m : Lattice 20 := Pi.single 0 1
  have hm : radius (embed m) = 1 := by
    simp [radius, embed, m, Pi.single_apply, apply_ite, Finset.sum_ite_eq', eq_comm]
  have H := (((h 20 (by decide) 2 (by norm_num)).1 0 1 (by decide)).2.1.1.2) {0} {m} (fun _ => 1) (fun _ => 1)
  have H' : |coeff 20| ≤ 1 := by
    norm_num [finiteNorm, sampled, hm, Pi.sub_apply, show m 0 = 1 by simp [m], show m 1 = 0 by norm_num [m, Pi.single_apply]] at H ⊢
    exact H
  have hc : 1 < coeff 20 := by
    unfold coeff
    norm_num [Real.Gamma_nat_eq_factorial]
    apply (lt_div_iff₀ (pow_pos Real.pi_pos 10)).2
    have hp : Real.pi ^ 10 ≤ (4 : ℝ)^10 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 10
    linarith
  linarith [le_abs_self (coeff 20)]