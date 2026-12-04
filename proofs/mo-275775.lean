import OMAStatements.S_mo_275775
import Mathlib

-- Credit: @Oceanswave

open Real Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_275775.main := by
  have hmono_nonneg : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ x, HasDerivAt f (f' x) x) →
      (∀ x, 0 ≤ x → 0 ≤ f' x) → ∀ x, 0 ≤ x → 0 ≤ f x := by
    intro f f' hf0 hfd hpos x hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · linarith
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (continuous_iff_continuousAt.mpr fun t => (hfd t).continuousAt).continuousOn
        (fun t _ => hfd t)
      have hc0 : 0 ≤ f' c := hpos c hc.1.le
      rw [hce, hf0, sub_zero, sub_zero, div_nonneg_iff] at hc0
      rcases hc0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
  have hcos_ub : ∀ x : ℝ, 0 ≤ x → cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - sin x := by
      refine hmono_nonneg (fun x => x - sin x) (fun x => 1 - cos x) (by simp) ?_ ?_
      · intro x
        exact (hasDerivAt_id x).sub (hasDerivAt_sin x)
      · intro x _
        linarith [cos_le_one x]
    have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 2 / 2 + cos x - 1 := by
      refine hmono_nonneg (fun x => x ^ 2 / 2 + cos x - 1) (fun x => x - sin x) (by simp) ?_ h1
      · intro x
        have hd := (((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_cos x)).sub
          (hasDerivAt_const x (1 : ℝ))
        exact hd.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 3 / 6 + sin x - x := by
      refine hmono_nonneg (fun x => x ^ 3 / 6 + sin x - x) (fun x => x ^ 2 / 2 + cos x - 1)
        (by simp) ?_ h2
      · intro x
        have hd := (((hasDerivAt_pow 3 x).div_const 6).add (hasDerivAt_sin x)).sub (hasDerivAt_id x)
        exact hd.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
    have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x := by
      refine hmono_nonneg (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x)
        (fun x => x ^ 3 / 6 + sin x - x) (by simp) ?_ h3
      · intro x
        have hd := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (hasDerivAt_cos x)
        exact hd.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    intro x hx
    linarith [h4 x hx]
  have hexp_lb : ∀ y : ℝ, 0 ≤ y → 1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ exp (-y) := by
    have h0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ 1 - exp y * (1 - y + y ^ 2 / 2 - y ^ 3 / 6) := by
      refine hmono_nonneg (fun y => 1 - exp y * (1 - y + y ^ 2 / 2 - y ^ 3 / 6))
        (fun y => (y ^ 3 / 6) * exp y) (by simp) ?_ (fun y hy => by positivity)
      · intro y
        have hp : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
            (-1 + y - y ^ 2 / 2) y := by
          have hd := (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
            ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)
          exact hd.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
        have hmul := (hasDerivAt_exp y).mul hp
        have hd := (hasDerivAt_const y (1 : ℝ)).sub hmul
        exact hd.congr_deriv (by ring)
    intro y hy
    have h1 := h0 y hy
    have hprod : exp (-y) * exp y = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have h2 := mul_le_mul_of_nonneg_left (by linarith : exp y * (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ≤ 1)
      (exp_pos (-y)).le
    rw [← mul_assoc, hprod, one_mul, mul_one] at h2
    exact h2
  have hpower_eq : ∀ m : ℕ, OMA.S_mo_275775.power m =
      4 * exp (-(6 * log 4) / ((m : ℝ) * ((m : ℝ) + 1))) := by
    intro m
    unfold OMA.S_mo_275775.power OMA.S_mo_275775.charge
    rw [sub_eq_add_neg, rpow_add (by norm_num : (0 : ℝ) < 4), rpow_one,
      rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    congr 2
    ring
  constructor
  · intro m hm
    have h2 : OMA.S_mo_275775.berahaNext 2 = OMA.S_mo_275775.power 2 := by
      unfold OMA.S_mo_275775.berahaNext OMA.S_mo_275775.power OMA.S_mo_275775.charge
      simp only [Nat.cast_ofNat]
      rw [show ((2 : ℝ) + 1) = 3 by norm_num,
        show (1 - 6 / ((2 : ℝ) * 3)) = 0 by norm_num,
        cos_pi_div_three, rpow_zero]
      norm_num
    have h3 : OMA.S_mo_275775.berahaNext 3 = OMA.S_mo_275775.power 3 := by
      unfold OMA.S_mo_275775.berahaNext OMA.S_mo_275775.power OMA.S_mo_275775.charge
      simp only [Nat.cast_ofNat]
      have harg : (1 - 6 / ((3 : ℝ) * (3 + 1))) = 1 / 2 := by norm_num
      have hden : ((3 : ℝ) + 1) = 4 := by norm_num
      have h4 : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
        rw [← sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
      rw [harg, hden, h4, cos_pi_div_four]
      linear_combination hs2
    have h4_lt : ∀ k : ℕ, 4 ≤ k → OMA.S_mo_275775.berahaNext k < OMA.S_mo_275775.power k := by
      intro k hk
      have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hcos_pos : 0 < cos (π / ((k : ℝ) + 1)) := by
        refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · have h1 : 0 < π / ((k : ℝ) + 1) := div_pos pi_pos hk1
          linarith [pi_pos]
        · rw [div_lt_div_iff₀ hk1 (by norm_num)]
          nlinarith [pi_pos]
      have hpi_lo : (314 / 100 : ℝ) < π := by
        have h : (314 / 100 : ℝ) = 3.14 := by norm_num
        linarith [pi_gt_d2]
      have hx_lt : (314 / 100 : ℝ) / ((k : ℝ) + 1) < π / ((k : ℝ) + 1) :=
        div_lt_div_of_pos_right hpi_lo hk1
      have hpi_le : π / ((k : ℝ) + 1) ≤ π :=
        div_le_self pi_pos.le (by linarith)
      have hcos_lt1 : cos (π / ((k : ℝ) + 1)) < cos ((314 / 100 : ℝ) / ((k : ℝ) + 1)) :=
        cos_lt_cos_of_nonneg_of_le_pi (by positivity) hpi_le hx_lt
      have hcos_lt2 : cos (π / ((k : ℝ) + 1)) <
          1 - ((314 / 100 : ℝ) / ((k : ℝ) + 1)) ^ 2 / 2 +
            ((314 / 100 : ℝ) / ((k : ℝ) + 1)) ^ 4 / 24 :=
        lt_of_lt_of_le hcos_lt1 (hcos_ub _ (by positivity))
      have hlog4 : 3 * log 4 < (416 / 100 : ℝ) := by
        have h4eq : log (4 : ℝ) = 2 * log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
          norm_num
        have h2lt : log 2 < (6932 / 10000 : ℝ) :=
          lt_trans log_two_lt_d9 (by norm_num)
        linarith
      have hy_lt : 3 * log 4 / ((k : ℝ) * ((k : ℝ) + 1)) <
          (416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) :=
        div_lt_div_of_pos_right hlog4 (mul_pos hk0 hk1)
      have hexp_gt : 1 - (416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) +
          ((416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 2 / 2 -
          ((416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 3 / 6 <
          exp (-(3 * log 4 / ((k : ℝ) * ((k : ℝ) + 1)))) :=
        lt_of_le_of_lt (hexp_lb _ (by positivity)) (exp_lt_exp.mpr (by linarith))
      have hpoly : 1 - ((314 / 100 : ℝ) / ((k : ℝ) + 1)) ^ 2 / 2 +
          ((314 / 100 : ℝ) / ((k : ℝ) + 1)) ^ 4 / 24 <
          1 - (416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) +
            ((416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 2 / 2 -
            ((416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 3 / 6 := by
        set t : ℝ := (k : ℝ) - 4
        have ht : 0 ≤ t := by dsimp only [t]; linarith
        have hkt : (k : ℝ) = 4 + t := by dsimp only [t]; ring
        have hpos_den : 0 < 24 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) ^ 4 := by positivity
        have hnum : (1 - (416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) +
            ((416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 2 / 2 -
            ((416 / 100 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 3 / 6 -
            (1 - ((314 / 100 : ℝ) / ((k : ℝ) + 1)) ^ 2 / 2 +
              ((314 / 100 : ℝ) / ((k : ℝ) + 1)) ^ 4 / 24)) *
            (24 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) ^ 4) =
            (1066275196 / 390625 : ℝ) + (2576643997 / 390625) * t +
            (8208170397 / 1562500) * t ^ 2 + (11744056799 / 6250000) * t ^ 3 +
            (191634 / 625) * t ^ 4 + (11547 / 625) * t ^ 5 := by
          rw [hkt]
          have h1 : (4 + t : ℝ) ≠ 0 := by linarith
          have h2 : (4 + t : ℝ) + 1 ≠ 0 := by linarith
          field_simp; ring
        have hnum_pos : 0 < (1066275196 / 390625 : ℝ) + (2576643997 / 390625) * t +
            (8208170397 / 1562500) * t ^ 2 + (11744056799 / 6250000) * t ^ 3 +
            (191634 / 625) * t ^ 4 + (11547 / 625) * t ^ 5 := by positivity
        nlinarith
      have hcos_lt_exp : cos (π / ((k : ℝ) + 1)) <
          exp (-(3 * log 4 / ((k : ℝ) * ((k : ℝ) + 1)))) :=
        lt_trans (lt_trans hcos_lt2 hpoly) hexp_gt
      have hsq_lt : cos (π / ((k : ℝ) + 1)) ^ 2 <
          exp (-(3 * log 4 / ((k : ℝ) * ((k : ℝ) + 1)))) ^ 2 := by
        nlinarith
      have hexp_sq : exp (-(3 * log 4 / ((k : ℝ) * ((k : ℝ) + 1)))) ^ 2 =
          exp (-(6 * log 4) / ((k : ℝ) * ((k : ℝ) + 1))) := by
        rw [sq, ← exp_add]
        congr 1
        ring
      rw [hpower_eq k, ← hexp_sq]
      unfold OMA.S_mo_275775.berahaNext
      linarith
    rcases eq_or_lt_of_le hm with rfl | hgt2
    · exact ⟨h2.le, by simp [h2]⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with rfl | hgt3
      · exact ⟨h3.le, by simp [h3]⟩
      · have hlt := h4_lt m hgt3
        exact ⟨hlt.le, ⟨fun heq => absurd heq hlt.ne, fun h => by omega⟩⟩
  · have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hfun : (fun m : ℕ => ((m : ℝ) + 1)⁻¹) = fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹ := by
        funext m; push_cast; rfl
      rw [hfun]
      exact hinv.comp (tendsto_add_atTop_nat 1)
    have hu_gt : Tendsto (fun m : ℕ => 1 / ((m : ℝ) * ((m : ℝ) + 1))) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_atTop.mpr ⟨1, fun m hm => by
        show 0 < 1 / ((m : ℝ) * ((m : ℝ) + 1))
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
        positivity⟩⟩
      have hfun : (fun m : ℕ => 1 / ((m : ℝ) * ((m : ℝ) + 1))) =
          fun m : ℕ => (m : ℝ)⁻¹ * ((m : ℝ) + 1)⁻¹ := by
        funext m; rw [one_div, mul_inv]
      rw [hfun]
      simpa only [mul_zero] using hinv.mul hinv1
    have hv_gt : Tendsto (fun m : ℕ => π / ((m : ℝ) + 1)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun m => by
        show 0 < π / ((m : ℝ) + 1)
        have := pi_pos; positivity⟩
      have hfun : (fun m : ℕ => π / ((m : ℝ) + 1)) = fun m : ℕ => π * ((m : ℝ) + 1)⁻¹ := by
        funext m; rw [div_eq_mul_inv]
      rw [hfun]
      simpa only [mul_zero] using tendsto_const_nhds.mul hinv1
    have hterm1 : Tendsto (fun m : ℕ =>
        (m : ℝ) * ((m : ℝ) + 1) * (exp (-(6 * log 4) / ((m : ℝ) * ((m : ℝ) + 1))) - 1))
        atTop (𝓝 (-(6 * log 4))) := by
      have hd : HasDerivAt (fun u : ℝ => exp (-(6 * log 4) * u)) (-(6 * log 4)) 0 := by
        have hlin : HasDerivAt (fun u : ℝ => -(6 * log 4) * u) (-(6 * log 4)) 0 := by
          simpa only [mul_one, id_eq] using (hasDerivAt_id (0 : ℝ)).const_mul (-(6 * log 4))
        simpa only [mul_zero, exp_zero, one_mul] using hlin.exp
      have hs := hd.tendsto_slope_zero_right.comp hu_gt
      refine hs.congr fun m => ?_
      simp only [Function.comp_def, zero_add, mul_zero, exp_zero, smul_eq_mul, one_div, inv_inv,
        ← div_eq_mul_inv]
    have hsin_ratio : Tendsto (fun m : ℕ => sin (π / ((m : ℝ) + 1)) / (π / ((m : ℝ) + 1)))
        atTop (𝓝 1) := by
      have hd : HasDerivAt sin 1 0 := by simpa only [cos_zero] using hasDerivAt_sin (0 : ℝ)
      have hs := hd.tendsto_slope_zero_right.comp hv_gt
      refine hs.congr fun m => ?_
      simp only [Function.comp_def, zero_add, sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
    have hratio : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / (1 + (m : ℝ)⁻¹)) atTop (𝓝 1) := by
        have hd := (tendsto_const_nhds (x := (1 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add hinv) (by norm_num)
        rw [add_zero, div_one] at hd
        exact hd
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm).ne'
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hterm2 : Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1) * sin (π / ((m : ℝ) + 1)) ^ 2)
        atTop (𝓝 (π ^ 2)) := by
      have hprod := (hratio.mul (tendsto_const_nhds (x := π ^ 2))).mul (hsin_ratio.pow 2)
      simp only [one_mul, one_pow, mul_one] at hprod
      refine hprod.congr fun m => ?_
      have hpi : π ≠ 0 := pi_pos.ne'
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hcomb := (tendsto_const_nhds (x := (4 : ℝ))).mul (hterm1.add hterm2)
    have hlim : (4 : ℝ) * (-(6 * log 4) + π ^ 2) = 4 * (π ^ 2 - 6 * log 4) := by ring
    rw [hlim] at hcomb
    refine hcomb.congr fun m => ?_
    rw [hpower_eq m]
    unfold OMA.S_mo_275775.berahaNext
    have htrig : 1 - cos (π / ((m : ℝ) + 1)) ^ 2 = sin (π / ((m : ℝ) + 1)) ^ 2 := by
      linarith [sin_sq_add_cos_sq (π / ((m : ℝ) + 1))]
    rw [← htrig]
    ring
