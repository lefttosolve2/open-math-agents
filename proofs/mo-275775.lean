import OMAStatements.S_mo_275775

namespace OMA.P_mo_275775

open Real Filter OMA.S_mo_275775
open scoped Topology

private lemma power_eq_four_mul_exp (m : ℕ) :
    power m = 4 * Real.exp (-(6 * Real.log 4) / ((m : ℝ) * (m + 1))) := by
  unfold power charge
  have h4pos : (0 : ℝ) < 4 := by norm_num
  rw [Real.rpow_def_of_pos h4pos]
  conv_rhs => lhs; rw [← Real.exp_log h4pos]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma cos_sq_le_exp_neg_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < π / 2) :
    Real.cos x ^ 2 ≤ Real.exp (-(x ^ 2)) := by
  -- Show `f t = cos t * exp (t^2 / 2)` is antitone on `[0, x]`, so `f x ≤ f 0 = 1`.
  let f : ℝ → ℝ := fun t => Real.cos t * Real.exp (t ^ 2 / 2)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t)) t := by
    intro t _
    have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (u ^ 2 / 2))
        (Real.exp (t ^ 2 / 2) * t) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      simpa [mul_comm] using hp.exp
    have hmul : HasDerivAt f (-Real.sin t * Real.exp (t ^ 2 / 2) +
        Real.cos t * (Real.exp (t ^ 2 / 2) * t)) t := h1.mul h2
    have hEq : -Real.sin t * Real.exp (t ^ 2 / 2) + Real.cos t * (Real.exp (t ^ 2 / 2) * t) =
        Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t) := by ring
    rwa [hEq] at hmul
  have hf_anti : AntitoneOn f (Set.Icc (0 : ℝ) x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht_mem : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
    rw [(hf_deriv t ht_mem).deriv]
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_mem.1, Real.pi_pos], lt_of_le_of_lt ht_mem.2 hx1⟩
    have htan_ge : t ≤ Real.tan t := by
      -- Prove `g u = sin u - u * cos u ≥ 0` on `[0, t]`: `g' u = u * sin u ≥ 0`.
      have hsin : t * Real.cos t ≤ Real.sin t := by
        let g : ℝ → ℝ := fun u => Real.sin u - u * Real.cos u
        have hg_deriv : ∀ u, HasDerivAt g (u * Real.sin u) u := by
          intro u
          have h1 := Real.hasDerivAt_sin u
          have h2 := (hasDerivAt_id u).mul (Real.hasDerivAt_cos u)
          have hsub : HasDerivAt g (Real.cos u - (1 * Real.cos u + u * (-Real.sin u))) u :=
            h1.sub h2
          have hEq : Real.cos u - (1 * Real.cos u + u * (-Real.sin u)) = u * Real.sin u := by ring
          rwa [hEq] at hsub
        have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
            (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt) ?_
          intro u hu
          have hu_mem : u ∈ Set.Icc (0 : ℝ) t := interior_subset hu
          rw [(hg_deriv u).deriv]
          have hsin_nonneg : 0 ≤ Real.sin u :=
            Real.sin_nonneg_of_nonneg_of_le_pi hu_mem.1
              (by linarith [hu_mem.2, ht_mem.2, Real.pi_pos])
          exact mul_nonneg hu_mem.1 hsin_nonneg
        have h0t : g 0 ≤ g t := hg_mono ⟨le_rfl, ht_mem.1⟩ ⟨ht_mem.1, le_rfl⟩ ht_mem.1
        simp only [g, Real.sin_zero, zero_mul, sub_self] at h0t
        linarith
      rw [Real.tan_eq_sin_div_cos]
      exact (le_div_iff₀ hcos_pos).mpr hsin
    have hle : t * Real.cos t - Real.sin t ≤ 0 := by
      rw [Real.tan_eq_sin_div_cos] at htan_ge
      have := (le_div_iff₀ hcos_pos).mp htan_ge
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
  have hfx : f x ≤ f 0 := hf_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [f, Real.cos_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at hfx
  have hcos_nonneg : 0 ≤ Real.cos x :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩).le
  have hsq : (Real.cos x * Real.exp (x ^ 2 / 2)) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [mul_nonneg hcos_nonneg (Real.exp_pos (x ^ 2 / 2)).le]
  have hexp_sq : Real.exp (x ^ 2 / 2) ^ 2 = Real.exp (x ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hmul : Real.cos x ^ 2 * Real.exp (x ^ 2) ≤ 1 := by
    calc Real.cos x ^ 2 * Real.exp (x ^ 2)
        = (Real.cos x * Real.exp (x ^ 2 / 2)) ^ 2 := by rw [mul_pow, hexp_sq]
      _ ≤ 1 := by simpa using hsq
  calc Real.cos x ^ 2
      = Real.cos x ^ 2 * Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(x ^ 2)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = Real.exp (-(x ^ 2)) := one_mul _

private lemma beraha_eq_power_two : berahaNext 2 = power 2 := by
  unfold berahaNext power charge
  norm_num [Real.cos_pi_div_three]

private lemma beraha_eq_power_three : berahaNext 3 = power 3 := by
  unfold berahaNext power charge
  push_cast
  have h4 : (4 : ℝ) ^ (1 - 6 / ((3 : ℝ) * (3 + 1))) = 2 := by
    have hexp : (1 - 6 / ((3 : ℝ) * (3 + 1))) = (1 / 2 : ℝ) := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    norm_num
  rw [h4]
  have hcos : Real.cos (π / ((3 : ℝ) + 1)) = Real.sqrt 2 / 2 := by
    have : π / ((3 : ℝ) + 1) = π / 4 := by ring
    rw [this, Real.cos_pi_div_four]
  rw [hcos]
  ring_nf
  norm_num

private lemma beraha_lt_power_four : berahaNext 4 < power 4 := by
  unfold berahaNext power charge
  push_cast
  have hcos : Real.cos (π / ((4 : ℝ) + 1)) = (1 + Real.sqrt 5) / 4 := by
    have : π / ((4 : ℝ) + 1) = π / 5 := by ring
    rw [this, Real.cos_pi_div_five]
  rw [hcos]
  have hsqrt5 : Real.sqrt 5 < 224 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlhs : 4 * ((1 + Real.sqrt 5) / 4) ^ 2 < (262 / 100 : ℝ) := by
    have hsq : ((1 + Real.sqrt 5) / 4) ^ 2 = (3 + Real.sqrt 5) / 8 := by
      have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hsq]
    linarith
  have hrhs : (262 / 100 : ℝ) < (4 : ℝ) ^ (1 - 6 / ((4 : ℝ) * (4 + 1))) := by
    have hexp : (1 - 6 / ((4 : ℝ) * (4 + 1))) = (7 : ℝ) / 10 := by norm_num
    rw [hexp]
    have hpow : (262 / 100 : ℝ) ^ (10 : ℕ) < ((4 : ℝ) ^ ((7 : ℝ) / 10)) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ ((7 : ℝ) / 10)) 10,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 10 (Real.rpow_nonneg (by norm_num) _) hpow
  exact lt_trans hlhs hrhs

private lemma beraha_lt_power_five : berahaNext 5 < power 5 := by
  unfold berahaNext power charge
  push_cast
  have hcos : Real.cos (π / ((5 : ℝ) + 1)) = Real.sqrt 3 / 2 := by
    have : π / ((5 : ℝ) + 1) = π / 6 := by ring
    rw [this, Real.cos_pi_div_six]
  rw [hcos]
  have hlhs : 4 * (Real.sqrt 3 / 2) ^ 2 = 3 := by
    have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [hlhs]
  have hexp : (1 - 6 / ((5 : ℝ) * (5 + 1))) = (4 : ℝ) / 5 := by norm_num
  rw [hexp]
  have hpow : (3 : ℝ) ^ (5 : ℕ) < ((4 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((4 : ℝ) ^ ((4 : ℝ) / 5)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg (by norm_num) _) hpow

private lemma beraha_lt_power_of_ge_six {m : ℕ} (hm : 6 ≤ m) : berahaNext m < power m := by
  rw [power_eq_four_mul_exp]
  unfold berahaNext
  have hm_r : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have hx0 : 0 ≤ π / ((m : ℝ) + 1) := div_nonneg Real.pi_pos.le hm1_pos.le
  have hx1 : π / ((m : ℝ) + 1) < π / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hcos := cos_sq_le_exp_neg_sq hx0 hx1
  have hlog4 : Real.log 4 < 13863 / 10000 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [h4]
    linarith [Real.log_two_lt_d9]
  have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_sq : (9869 / 1000 : ℝ) < π ^ 2 := by nlinarith
  have hexp_lt : -(π / ((m : ℝ) + 1)) ^ 2 < -(6 * Real.log 4) / ((m : ℝ) * (m + 1)) := by
    rw [div_pow]
    have hnum : 6 * Real.log 4 * ((m : ℝ) + 1) < π ^ 2 * m := by nlinarith
    have h1 : 6 * Real.log 4 / ((m : ℝ) * (m + 1)) < π ^ 2 / ((m : ℝ) + 1) ^ 2 := by
      rw [div_lt_div_iff₀ (mul_pos hm_pos hm1_pos) (sq_pos_of_pos hm1_pos)]
      nlinarith
    rw [neg_div]
    linarith
  have hlt : Real.cos (π / ((m : ℝ) + 1)) ^ 2 <
      Real.exp (-(6 * Real.log 4) / ((m : ℝ) * (m + 1))) :=
    lt_of_le_of_lt hcos (Real.exp_lt_exp.mpr hexp_lt)
  linarith

private lemma tendsto_diff :
    Tendsto (fun m : ℕ => (m : ℝ) * (m + 1) * (power m - berahaNext m))
      atTop (𝓝 (4 * (π ^ 2 - 6 * Real.log 4))) := by
  have h_rew : ∀ m : ℕ,
      (m : ℝ) * (m + 1) * (power m - berahaNext m) =
        4 * ((m : ℝ) * (m + 1) * (Real.exp (-(6 * Real.log 4) / ((m : ℝ) * (m + 1))) - 1) +
             (m : ℝ) * (m + 1) * Real.sin (π / ((m : ℝ) + 1)) ^ 2) := by
    intro m
    rw [power_eq_four_mul_exp]
    unfold berahaNext
    have hcs := Real.sin_sq_add_cos_sq (π / ((m : ℝ) + 1))
    linear_combination -4 * (m : ℝ) * ((m : ℝ) + 1) * hcs
  simp_rw [h_rew]
  -- Term 1: `m(m+1) * (exp(-6 log 4 / (m(m+1))) - 1) → -6 log 4`.
  have h_inv_mm1 : Tendsto (fun m : ℕ => -(6 * Real.log 4) / ((m : ℝ) * (m + 1))) atTop (𝓝 0) := by
    have hden : Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hden
  have h_exp_slope : Tendsto (fun h : ℝ => (Real.exp h - 1) / h) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
    rw [Real.exp_zero] at h
    refine h.congr fun x => ?_
    simp [slope_def_field]
  have h_ne0 : ∀ᶠ m : ℕ in atTop, -(6 * Real.log 4) / ((m : ℝ) * (m + 1)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    exact div_ne_zero (by linarith) (by positivity)
  have h_inv_nhdsWithin :
      Tendsto (fun m : ℕ => -(6 * Real.log 4) / ((m : ℝ) * (m + 1))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_inv_mm1 h_ne0
  have h_term1 :
      Tendsto (fun m : ℕ => (m : ℝ) * (m + 1) * (Real.exp (-(6 * Real.log 4) / ((m : ℝ) * (m + 1))) - 1))
        atTop (𝓝 (-(6 * Real.log 4))) := by
    have hcomp := (h_exp_slope.comp h_inv_nhdsWithin).const_mul (-(6 * Real.log 4))
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hne : -(6 * Real.log 4) ≠ 0 := by linarith
    have hden : ((m : ℝ) * (m + 1)) ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    field_simp [hne, hden]
  -- Term 2: `m(m+1) * sin(π / (m + 1))^2 → π^2`.
  have h_pi_div : Tendsto (fun m : ℕ => π / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_pi_ne0 : ∀ᶠ m : ℕ in atTop, π / ((m : ℝ) + 1) ≠ 0 := by
    filter_upwards with m
    exact div_ne_zero Real.pi_ne_zero (by positivity)
  have h_sin_slope : Tendsto (fun h : ℝ => Real.sin h / h) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
    rw [Real.cos_zero] at h
    refine h.congr fun x => ?_
    simp [slope_def_field]
  have h_sin_lim : Tendsto (fun m : ℕ => Real.sin (π / ((m : ℝ) + 1)) / (π / ((m : ℝ) + 1)))
      atTop (𝓝 1) :=
    h_sin_slope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_pi_div h_pi_ne0)
  have h_ratio : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h1
    refine h1.congr fun m => ?_
    have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have h_term2 :
      Tendsto (fun m : ℕ => (m : ℝ) * (m + 1) * Real.sin (π / ((m : ℝ) + 1)) ^ 2)
        atTop (𝓝 (π ^ 2)) := by
    have hprod := (h_ratio.mul (h_sin_lim.pow 2)).const_mul (π ^ 2)
    have hlim : π ^ 2 * (1 * 1 ^ 2) = π ^ 2 := by ring
    rw [hlim] at hprod
    refine hprod.congr fun m => ?_
    have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hpos]
  have hsum := (h_term1.add h_term2).const_mul 4
  have hlim : 4 * (-(6 * Real.log 4) + π ^ 2) = 4 * (π ^ 2 - 6 * Real.log 4) := by ring
  rwa [hlim] at hsum

theorem solution : type_of% @OMA.S_mo_275775.main := by
  refine ⟨fun m hm => ?_, tendsto_diff⟩
  by_cases h2 : m = 2
  · subst h2; exact ⟨beraha_eq_power_two.le, by simp [beraha_eq_power_two]⟩
  by_cases h3 : m = 3
  · subst h3; exact ⟨beraha_eq_power_three.le, by simp [beraha_eq_power_three]⟩
  have hlt : berahaNext m < power m := by
    by_cases h4 : m = 4
    · subst h4; exact beraha_lt_power_four
    by_cases h5 : m = 5
    · subst h5; exact beraha_lt_power_five
    exact beraha_lt_power_of_ge_six (by omega)
  exact ⟨hlt.le, ⟨fun heq => absurd heq hlt.ne, fun h => by rcases h with rfl | rfl <;> contradiction⟩⟩

end OMA.P_mo_275775

theorem OMA.solution : type_of% @OMA.S_mo_275775.main :=
  OMA.P_mo_275775.solution
