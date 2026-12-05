import OMAStatements.S_mo_455929

namespace OMA.P_mo_455929

open OMA.S_mo_455929 Filter Topology
open scoped NNReal

theorem solution : type_of% @OMA.S_mo_455929.main := by
  -- Limit drift: b(y) = 2 * √(max 0 y)
  let b : ℝ → ℝ := fun y => 2 * Real.sqrt (max 0 y)
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp only [eps]; positivity
  -- Even n: bN n y = 0 if y ≤ 0, (2 / eps n) * y if 0 < y ≤ (eps n)^2, 2 * √y if y > (eps n)^2; Y n t = 0
  -- Odd n: bN n y = 2 * √(max 0 y + (eps n)^2); Y n t = t^2 + 2 * eps n * t
  let bN : ℕ → ℝ → ℝ := fun n y =>
    if Even n then
      if y ≤ 0 then 0
      else if y ≤ (eps n) ^ 2 then (2 / eps n) * y
      else 2 * Real.sqrt y
    else
      2 * Real.sqrt (max 0 y + (eps n) ^ 2)
  let Y : ℕ → ℝ → ℝ := fun n t =>
    if Even n then 0 else t ^ 2 + 2 * eps n * t
  refine ⟨b, bN, Y, ?_, ?_, ?_, ?_⟩
  · -- Each bN n is Lipschitz!
    intro n
    set e := eps n
    have he : 0 < e := heps_pos n
    by_cases hn : Even n
    · -- Even case: piecewise Lipschitz with constant 2 / e
      refine ⟨⟨2 / e, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      simp only [bN, if_pos hn, NNReal.coe_mk, Real.dist_eq]
      -- Helper: on [0, ∞), f_e(x) has slope ≤ 2 / e everywhere!
      have hmono : ∀ u v : ℝ, u ≤ v →
          (if v ≤ 0 then 0 else if v ≤ e ^ 2 then (2 / e) * v else 2 * Real.sqrt v) -
          (if u ≤ 0 then 0 else if u ≤ e ^ 2 then (2 / e) * u else 2 * Real.sqrt u) ≤
            (2 / e) * (v - u) ∧
          0 ≤ (if v ≤ 0 then 0 else if v ≤ e ^ 2 then (2 / e) * v else 2 * Real.sqrt v) -
          (if u ≤ 0 then 0 else if u ≤ e ^ 2 then (2 / e) * u else 2 * Real.sqrt u) := by
        intro u v huv
        by_cases hv0 : v ≤ 0
        · have hu0 : u ≤ 0 := huv.trans hv0
          simp only [if_pos hv0, if_pos hu0, sub_self]
          exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr huv), le_rfl⟩
        · by_cases hu0 : u ≤ 0
          · simp only [if_neg hv0, if_pos hu0, sub_zero]
            by_cases hv1 : v ≤ e ^ 2
            · simp only [if_pos hv1]
              exact ⟨by nlinarith [div_pos two_pos he], by nlinarith [div_pos two_pos he]⟩
            · simp only [if_neg hv1]
              have hv_pos : 0 < v := not_le.mp hv0
              have hsq : e < Real.sqrt v := by
                rw [← Real.sqrt_sq he.le]
                exact Real.sqrt_lt_sqrt (sq_nonneg e) (not_le.mp hv1)
              constructor
              · have h1 : 2 * Real.sqrt v ≤ (2 / e) * v := by
                  have h2 : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
                  rw [div_mul_eq_mul_div, le_div_iff₀ he]; nlinarith
                have : (2 / e) * v ≤ (2 / e) * (v - u) := by nlinarith [div_pos two_pos he]
                linarith
              · linarith [Real.sqrt_nonneg v]
          · simp only [if_neg hv0, if_neg hu0]
            by_cases hv1 : v ≤ e ^ 2
            · have hu1 : u ≤ e ^ 2 := huv.trans hv1
              simp only [if_pos hv1, if_pos hu1]
              exact ⟨by nlinarith [div_pos two_pos he], by nlinarith [div_pos two_pos he]⟩
            · simp only [if_neg hv1]
              by_cases hu1 : u ≤ e ^ 2
              · simp only [if_pos hu1]
                have hv_pos : 0 < v := not_le.mp hv0
                have hsqv : e < Real.sqrt v := by
                  rw [← Real.sqrt_sq he.le]
                  exact Real.sqrt_lt_sqrt (sq_nonneg e) (not_le.mp hv1)
                constructor
                · have h1 : 2 * Real.sqrt v ≤ (2 / e) * v := by
                    have h2 : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
                    rw [div_mul_eq_mul_div, le_div_iff₀ he]; nlinarith
                  linarith
                · have h1 : (2 / e) * u ≤ 2 * e := by
                    rw [div_mul_eq_mul_div, div_le_iff₀ he]; nlinarith
                  linarith
              · simp only [if_neg hu1]
                have hu_pos : 0 < u := not_le.mp hu0
                have hv_pos : 0 < v := not_le.mp hv0
                have hsqu : e < Real.sqrt u := by
                  rw [← Real.sqrt_sq he.le]
                  exact Real.sqrt_lt_sqrt (sq_nonneg e) (not_le.mp hu1)
                have hsqv : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
                constructor
                · have hdiff : (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) = v - u := by
                    nlinarith [Real.mul_self_sqrt hu_pos.le, Real.mul_self_sqrt hv_pos.le]
                  have hsum : e ≤ Real.sqrt v + Real.sqrt u := by linarith
                  have h1 : 2 * (Real.sqrt v - Real.sqrt u) * e ≤ 2 * (v - u) := by nlinarith
                  rw [div_mul_eq_mul_div, le_div_iff₀ he]; linarith
                · linarith
      rcases le_total x y with hxy | hyx
      · have ⟨h1, h2⟩ := hmono x y hxy
        rw [abs_sub_comm, abs_of_nonneg h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact h1
      · have ⟨h1, h2⟩ := hmono y x hyx
        rw [abs_of_nonneg h2, abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact h1
    · -- Odd case: 2 * √(max 0 y + e^2) is Lipschitz with constant 1 / e
      refine ⟨⟨1 / e, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      simp only [bN, if_neg hn, Real.dist_eq]
      change |2 * Real.sqrt (max 0 x + e ^ 2) - 2 * Real.sqrt (max 0 y + e ^ 2)| ≤ (1 / e) * |x - y|
      have hx_pos : 0 < max 0 x + e ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_pos he) (by linarith [le_max_left (0 : ℝ) x])
      have hy_pos : 0 < max 0 y + e ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_pos he) (by linarith [le_max_left (0 : ℝ) y])
      have hsq_x : e ≤ Real.sqrt (max 0 x + e ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq he.le]
        exact Real.sqrt_le_sqrt (by linarith [le_max_left (0 : ℝ) x])
      have hsq_y : e ≤ Real.sqrt (max 0 y + e ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq he.le]
        exact Real.sqrt_le_sqrt (by linarith [le_max_left (0 : ℝ) y])
      have hdiff : (Real.sqrt (max 0 x + e ^ 2) - Real.sqrt (max 0 y + e ^ 2)) *
          (Real.sqrt (max 0 x + e ^ 2) + Real.sqrt (max 0 y + e ^ 2)) =
          max 0 x - max 0 y := by
        nlinarith [Real.mul_self_sqrt hx_pos.le, Real.mul_self_sqrt hy_pos.le]
      have hmax_lip : |max (0 : ℝ) x - max 0 y| ≤ |x - y| := by
        rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
        · rw [max_eq_right hx0, max_eq_right hy0]
        · rw [max_eq_right hx0, max_eq_left hy0, sub_zero, abs_of_nonneg hx0, abs_of_nonneg (by linarith)]
          linarith
        · rw [max_eq_left hx0, max_eq_right hy0, zero_sub, abs_neg, abs_of_nonneg hy0,
            abs_of_nonpos (by linarith)]
          linarith
        · rw [max_eq_left hx0, max_eq_left hy0, sub_self, abs_zero]
          exact abs_nonneg _
      have hsum_pos : 0 < Real.sqrt (max 0 x + e ^ 2) + Real.sqrt (max 0 y + e ^ 2) := by linarith
      have h1 : |2 * Real.sqrt (max 0 x + e ^ 2) - 2 * Real.sqrt (max 0 y + e ^ 2)| * (2 * e) ≤
          2 * |x - y| := by
        have hmul : |2 * Real.sqrt (max 0 x + e ^ 2) - 2 * Real.sqrt (max 0 y + e ^ 2)| *
            (Real.sqrt (max 0 x + e ^ 2) + Real.sqrt (max 0 y + e ^ 2)) =
            2 * |max 0 x - max 0 y| := by
          rw [show 2 * Real.sqrt (max 0 x + e ^ 2) - 2 * Real.sqrt (max 0 y + e ^ 2) =
              2 * (Real.sqrt (max 0 x + e ^ 2) - Real.sqrt (max 0 y + e ^ 2)) by ring,
            abs_mul, abs_of_pos two_pos, mul_assoc,
            ← abs_of_pos hsum_pos, ← abs_mul, hdiff]
        have hle : 2 * e ≤ Real.sqrt (max 0 x + e ^ 2) + Real.sqrt (max 0 y + e ^ 2) := by linarith
        calc |2 * Real.sqrt (max 0 x + e ^ 2) - 2 * Real.sqrt (max 0 y + e ^ 2)| * (2 * e)
            ≤ |2 * Real.sqrt (max 0 x + e ^ 2) - 2 * Real.sqrt (max 0 y + e ^ 2)| *
                (Real.sqrt (max 0 x + e ^ 2) + Real.sqrt (max 0 y + e ^ 2)) :=
              mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = 2 * |max 0 x - max 0 y| := hmul
          _ ≤ 2 * |x - y| := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ he]
      linarith
  · -- Uniform convergence of bN to b on all of ℝ (hence every compact K)!
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hunif : ∀ n y, |b y - bN n y| ≤ 2 * eps n := by
      intro n y
      set e := eps n
      have he : 0 < e := heps_pos n
      dsimp only [b, bN]
      split_ifs with hn hy0 hye
      · rw [max_eq_left hy0, Real.sqrt_zero, mul_zero, sub_zero, abs_zero]; linarith
      · have hy_pos : 0 < y := not_le.mp hy0
        rw [max_eq_right hy_pos.le]
        have hsqy : Real.sqrt y ≤ e := by
          rw [← Real.sqrt_sq he.le]; exact Real.sqrt_le_sqrt hye
        have hlin_nn : 0 ≤ (2 / e) * y := by positivity
        have hlin_le : (2 / e) * y ≤ 2 * e := by
          rw [div_mul_eq_mul_div, div_le_iff₀ he]; nlinarith
        rw [abs_le]
        constructor <;> linarith [Real.sqrt_nonneg y]
      · have hy_pos : 0 < y := by nlinarith [sq_pos_of_pos he]
        rw [max_eq_right hy_pos.le, sub_self, abs_zero]; linarith
      · -- Odd case: 0 ≤ √(m + e^2) - √m ≤ e
        have hm : 0 ≤ max (0 : ℝ) y := le_max_left 0 y
        have hle1 : Real.sqrt (max 0 y) ≤ Real.sqrt (max 0 y + e ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg e])
        have hle2 : Real.sqrt (max 0 y + e ^ 2) ≤ Real.sqrt (max 0 y) + e := by
          rw [← Real.sqrt_sq (by linarith [Real.sqrt_nonneg (max 0 y)] : 0 ≤ Real.sqrt (max 0 y) + e)]
          apply Real.sqrt_le_sqrt
          nlinarith [Real.mul_self_sqrt hm, Real.sqrt_nonneg (max 0 y)]
        rw [abs_le]
        constructor <;> linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    refine eventually_atTop.mpr ⟨N, fun n hn y _ => ?_⟩
    rw [Real.dist_eq]
    have h1 := hunif n y
    have h2 : 2 * eps n < δ := by
      dsimp only [eps]
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hN' : 2 / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
      have hN'' : 2 < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hN'
      linarith
    linarith
  · -- Each Y n solves Y' = bN n (Y), Y 0 = 0 on [0, 1]
    intro n
    by_cases hn : Even n
    · refine ⟨by simp [Y, hn], fun t _ => ?_⟩
      have hfun : Y n = fun _ => (0 : ℝ) := funext fun _ => if_pos hn
      rw [hfun]
      simp only [bN, if_pos hn, le_refl, ↓reduceIte]
      exact hasDerivWithinAt_const t _ (0 : ℝ)
    · refine ⟨by simp [Y, hn], fun t ht => ?_⟩
      have hfun : Y n = fun s => s ^ 2 + 2 * eps n * s := funext fun _ => if_neg hn
      rw [hfun]
      have hd : HasDerivAt (fun s : ℝ => s ^ 2 + 2 * eps n * s) (2 * t + 2 * eps n) t := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_id t).fun_pow 2
        have h2 : HasDerivAt (fun s : ℝ => 2 * eps n * s) (2 * eps n) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * eps n)
        exact h1.fun_add h2
      have hval : bN n (t ^ 2 + 2 * eps n * t) = 2 * t + 2 * eps n := by
        simp only [bN, if_neg hn]
        have ht0 : 0 ≤ t := ht.1
        have hnn : 0 ≤ t ^ 2 + 2 * eps n * t := by nlinarith [heps_pos n]
        rw [max_eq_right hnn]
        have hsq : t ^ 2 + 2 * eps n * t + (eps n) ^ 2 = (t + eps n) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (by linarith [heps_pos n])]
        ring
      rw [hval]
      exact hd.hasDerivWithinAt
  · -- Y n 1 does not converge (even terms = 0, odd terms ≥ 1)!
    rintro ⟨y, hy⟩
    have h0 : Tendsto (fun k : ℕ => Y (2 * k) 1) atTop (𝓝 y) :=
      hy.comp (tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩)
    have h0_eq : (fun k : ℕ => Y (2 * k) 1) = fun _ => (0 : ℝ) := by
      ext k; simp [Y]
    rw [h0_eq] at h0
    have hy0 : y = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
    have h1 : Tendsto (fun k : ℕ => Y (2 * k + 1) 1) atTop (𝓝 0) := by
      rw [← hy0]
      exact hy.comp (tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩)
    have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ Y (2 * k + 1) 1 := by
      intro k
      have hodd : ¬ Even (2 * k + 1) := by simp [Nat.even_add_one]
      simp only [Y, if_neg hodd]
      nlinarith [heps_pos (2 * k + 1)]
    have hlim_ge : (1 : ℝ) ≤ 0 := ge_of_tendsto' h1 hge1
    linarith

end OMA.P_mo_455929

theorem OMA.solution : type_of% @OMA.S_mo_455929.main :=
  OMA.P_mo_455929.solution
