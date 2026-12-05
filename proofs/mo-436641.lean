import OMAStatements.S_mo_436641

namespace OMA.P_mo_436641

open OMA.S_mo_436641
open Filter Topology

private lemma abs_log_le_two_mul_abs_sub {x : ℝ} (hx : |x - 1| ≤ 1 / 2) :
    |Real.log x| ≤ 2 * |x - 1| := by
  have hx_ge : 1 / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_pos : 0 < x := by linarith
  rw [abs_le]
  constructor
  · have h1 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at h1
    have h2 : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx_pos.ne']
    have h3 : (1 - x) / x ≤ 2 * |x - 1| := by
      rw [div_le_iff₀ hx_pos]
      have habs : 1 - x ≤ |x - 1| := by
        have := neg_le_abs (x - 1)
        linarith
      nlinarith [abs_nonneg (x - 1)]
    linarith
  · have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    have h2 : x - 1 ≤ |x - 1| := le_abs_self _
    linarith [abs_nonneg (x - 1)]

theorem solution : ∀ σ : ℝ, 1 < σ → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ,
      |(∏' k : ℕ, ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^
        (-((σ : ℂ) + t * Complex.I))‖) - 1| < ε := by
  intro σ hσ ε hε
  have hσ_pos : 0 < σ := by linarith
  have hpow_summ : Summable (fun m : ℕ => ((m : ℝ) ^ σ)⁻¹) :=
    (Real.summable_nat_rpow_inv).mpr hσ
  have hp_ge : ∀ m : ℕ, m + 2 ≤ Nat.nth Nat.Prime m := by
    intro m
    induction m with
    | zero =>
      have hp0 : Nat.nth Nat.Prime 0 = 2 := by
        simpa using Nat.nth_prime_zero_eq_two
      omega
    | succ k ih =>
      have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
        Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self k)
      omega
  have hr_summ : Summable (fun m : ℕ => ((Nat.nth Nat.Prime m : ℝ) ^ σ)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (hpow_summ.comp_injective (add_left_injective 2))
    have hm_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
    have hle : ((m + 2 : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime m : ℝ) := by exact_mod_cast hp_ge m
    exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos σ) (Real.rpow_le_rpow hm_pos.le hle hσ_pos.le)
  have hr_bound_half : ∀ m : ℕ, ((Nat.nth Nat.Prime m : ℝ) ^ σ)⁻¹ ≤ 1 / 2 := by
    intro m
    have h2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime m : ℝ) := by exact_mod_cast (le_trans (by omega : 2 ≤ m + 2) (hp_ge m))
    have hpow : (2 : ℝ) ≤ (Nat.nth Nat.Prime m : ℝ) ^ σ := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ.le
        _ ≤ (Nat.nth Nat.Prime m : ℝ) ^ σ := Real.rpow_le_rpow (by norm_num) h2 hσ_pos.le
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hexp_cont : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
  have hδ_ex := (Metric.continuousAt_iff.mp hexp_cont) ε hε
  rcases hδ_ex with ⟨δ, hδ_pos, hδ_bound⟩
  have htail_tendsto : Tendsto (fun n : ℕ => ∑' k : ℕ, ((Nat.nth Nat.Prime (k + n) : ℝ) ^ σ)⁻¹)
      atTop (𝓝 0) := by
    have h1 := tendsto_sum_nat_add (fun m : ℕ => ((Nat.nth Nat.Prime m : ℝ) ^ σ)⁻¹)
    simpa [add_comm] using h1
  have hev := (Metric.tendsto_nhds.mp htail_tendsto) (δ / 2) (half_pos hδ_pos)
  rw [eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn t => ?_⟩
  let a : ℕ → ℝ := fun k =>
    ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖
  let r : ℕ → ℝ := fun k => ((Nat.nth Nat.Prime (k + n) : ℝ) ^ σ)⁻¹
  have hnorm_p : ∀ k : ℕ,
      ‖(Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ = r k := by
    intro k
    have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime (k + n) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < k + n + 2) (hp_ge (k + n)))
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
    have hre : (-((σ : ℂ) + t * Complex.I)).re = -σ := by simp
    rw [hre, Real.rpow_neg hp_pos.le]
  have ha_sub : ∀ k : ℕ, |a k - 1| ≤ r k := by
    intro k
    have htri := abs_norm_sub_norm_le
      ((1 : ℂ) - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))) (1 : ℂ)
    rw [norm_one, sub_sub_cancel_left, norm_neg, hnorm_p k] at htri
    exact htri
  have ha_pos : ∀ k : ℕ, 0 < a k := by
    intro k
    have h1 := (abs_le.mp ((ha_sub k).trans (hr_bound_half (k + n)))).1
    linarith
  have hlog_bound : ∀ k : ℕ, |Real.log (a k)| ≤ 2 * r k := fun k =>
    (abs_log_le_two_mul_abs_sub ((ha_sub k).trans (hr_bound_half (k + n)))).trans
      (mul_le_mul_of_nonneg_left (ha_sub k) (by norm_num))
  have hr_shift_summ : Summable r :=
    hr_summ.comp_injective (add_left_injective n)
  have hlog_summ : Summable (fun k => Real.log (a k)) :=
    Summable.of_norm_bounded (hr_shift_summ.mul_left 2) (fun k => by
      rw [Real.norm_eq_abs]; exact hlog_bound k)
  have hhasProd : HasProd a (Real.exp (∑' k, Real.log (a k))) := by
    have hhasSum : HasSum (fun k => Real.log (a k)) (∑' k, Real.log (a k)) := hlog_summ.hasSum
    have hexp_tend := (Real.continuous_exp.tendsto _).comp hhasSum
    refine hexp_tend.congr fun s => ?_
    simp only [Function.comp_apply, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => Real.exp_log (ha_pos k)
  have htprod : ∏' k, a k = Real.exp (∑' k, Real.log (a k)) := hhasProd.tprod_eq
  change |(∏' k, a k) - 1| < ε
  rw [htprod]
  have hsum_le : |∑' k, Real.log (a k)| ≤ 2 * ∑' k, r k := by
    have h1 : ‖∑' k, Real.log (a k)‖ ≤ ∑' k, ‖Real.log (a k)‖ :=
      norm_tsum_le_tsum_norm hlog_summ.norm
    have h2 : (∑' k, ‖Real.log (a k)‖) ≤ ∑' k, 2 * r k :=
      hlog_summ.norm.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hlog_bound k)
        (hr_shift_summ.mul_left 2)
    rw [tsum_mul_left] at h2
    rw [Real.norm_eq_abs] at h1
    exact h1.trans h2
  have hr_lt : ∑' k, r k < δ / 2 := by
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => by positivity)] at hdist
    exact hdist
  have hsum_lt : dist (∑' k, Real.log (a k)) 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    linarith
  have hres := hδ_bound hsum_lt
  simpa [Real.dist_eq, Real.exp_zero] using hres

end OMA.P_mo_436641

theorem OMA.solution : type_of% @OMA.S_mo_436641.main := OMA.P_mo_436641.solution
