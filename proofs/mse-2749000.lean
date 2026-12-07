import OMAStatements.S_mse_2749000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2749000.main := by
  intro F _
  have hm : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial F).Monic := by
    monicity
    all_goals norm_num
  have hnat : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial F).natDegree = 3 := by
    compute_degree
    all_goals norm_num
  have hne1 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial F) ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hnat
    omega
  have hnd : ((Polynomial.X ^ 2018 : Polynomial F) %ₘ (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1)).natDegree < 3 := by
    have := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ 2018 : Polynomial F) hm hne1
    rwa [hnat] at this
  have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ 2018 : Polynomial F) (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1)
  set p : Polynomial F := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 with hp
  set r := (Polynomial.X ^ 2018 : Polynomial F) %ₘ p with hr
  set q := (Polynomial.X ^ 2018 : Polynomial F) /ₘ p with hq
  have hrs : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 2) * Polynomial.X ^ 2 := by
    have h := Polynomial.as_sum_range' r 3 hnd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, mul_one] at h
    linear_combination h
  refine ⟨r.coeff 2, -r.coeff 1, r.coeff 2 - r.coeff 0, q + Polynomial.C (r.coeff 2), ?_⟩
  rw [map_neg, map_sub]
  linear_combination -hdiv + hrs - Polynomial.C (r.coeff 2) * hp
