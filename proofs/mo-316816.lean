import OMAStatements.S_mo_316816
import Mathlib

open OMA.S_mo_316816 Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_316816.main := by
  intro T b c hb
  have hinj : Set.InjOn (node (T := T)) (Finset.univ : Finset (Fin (T+1))) := by
    intro i _ j _ h
    simp only [node, inv_inj, Nat.cast_inj] at h
    exact Fin.ext (by omega)
  have key (t : Fin (T+1)) : ∑ i : Fin (T+1), weight i * node i ^ t.val = (0:ℝ) ^ t.val := by
    have hdeg : (Polynomial.X ^ t.val : Polynomial ℝ).degree < (Finset.univ : Finset (Fin (T+1))).card := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast t.isLt
    simpa [Lagrange.interpolate, Polynomial.eval_finsetSum, weight, mul_comm] using
      (congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hinj hdeg)).symm
  let P (g : ℕ) (i : Fin (T+1)) :=
    ∑ t : Fin (T+1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val
  have hP (g : ℕ) : ∑ i, weight i * P g i = c 0 := by
    have e (i t : Fin (T+1)) :
        weight i * (c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) =
          (weight i * node i ^ t.val) * (c t * (Real.log (g : ℝ))⁻¹ ^ t.val) := by
      rw [Nat.cast_pow, Real.log_pow, mul_inv, mul_pow, node]
      ring
    simp_rw [P, Finset.mul_sum, e]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, key]
    rw [Fin.sum_univ_succ]
    simp
  have hterm (i : Fin (T+1)) :
      (fun g : ℕ => b (g ^ (i.val + 1)) - P g i) =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    refine (hb.comp_tendsto (tendsto_pow_atTop (Nat.succ_ne_zero i.val))).trans
      (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with g hg
    simp only [Function.comp, Nat.cast_pow, norm_inv, norm_pow, Real.norm_natCast, one_mul]
    exact inv_anti₀ (by positivity) (le_self_pow₀ (by exact_mod_cast hg) (Nat.succ_ne_zero _))
  refine (IsBigO.sum (s := Finset.univ) fun i _ => (hterm i).const_mul_left (weight i)).congr_left fun g => ?_
  simp only [Finset.sum_apply]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hP]
