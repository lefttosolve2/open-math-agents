import OMAStatements.S_mo_432360

open OMA.S_mo_432360
open Set Filter MeasureTheory
open scoped Topology

namespace OMA.P_mo_432360

lemma mono_aux {f g : ℝ → ℝ} (hd : ∀ t ≥ 0, HasDerivAt f (g t) t)
    (hg : ∀ t ≥ 0, 0 ≤ g t) : MonotoneOn f (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact hg t (interior_subset ht)

lemma expneg_deriv (t : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_id' t).neg.exp

lemma expneg_integral (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-t)) = 1 - Real.exp (-T) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := T) (f := fun t => -Real.exp (-t))
    (f' := fun t => Real.exp (-t))
    (fun t _ => by simpa using (expneg_deriv t).fun_neg)
    (Real.continuous_exp.comp continuous_neg |>.intervalIntegrable 0 T)
  simpa [sub_eq_add_neg, add_comm] using h

lemma bounds {S I R : ℝ → ℝ} (h : SIR S I R) (hs0 : S 0 = 1)
    (hi0 : I 0 = 1) (hr0 : R 0 = 1) (T : ℝ) (hT : 0 ≤ T) :
    1 - Real.exp (-T) ≤ cumulative S I R T ∧ cumulative S I R T ≤ 5/2 := by
  have hs (t : ℝ) (ht : 0 ≤ t) : S t ≤ 1 := by
    have hm : MonotoneOn (fun x => Real.exp x * (1-S x)) (Ici 0) := by
      apply mono_aux (g := fun x => Real.exp x * (S x * I x))
      · intro x hx
        convert (Real.hasDerivAt_exp x).fun_mul ((h x hx).2.2.2.1.const_sub 1) using 1 <;> first | rfl | ring
      · intro x hx
        exact mul_nonneg (Real.exp_pos x).le (mul_nonneg (h x hx).1 (h x hx).2.1)
    have hx := hm (show (0 : ℝ) ∈ Ici 0 from by simp) (show t ∈ Ici 0 from ht) ht
    simp [hs0] at hx
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (Real.exp_pos t)).mp hx)
  have hr (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ R t := by
    have hm : MonotoneOn (fun x => Real.exp x * R x) (Ici 0) := by
      apply mono_aux (g := fun x => Real.exp x * I x)
      · intro x hx
        convert (Real.hasDerivAt_exp x).fun_mul (h x hx).2.2.2.2.2 using 1 <;> first | rfl | ring
      · intro x hx
        exact mul_nonneg (Real.exp_pos x).le (h x hx).2.1
    have hx := hm (show (0 : ℝ) ∈ Ici 0 from by simp) (show t ∈ Ici 0 from ht) ht
    simp [hr0] at hx
    have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    exact (mul_le_mul_iff_right₀ (Real.exp_pos t)).mp (he.trans_le hx)
  have cs : ContinuousOn S (Icc 0 T) := fun t ht =>
    (h t ht.1).2.2.2.1.continuousAt.continuousWithinAt
  have ci : ContinuousOn I (Icc 0 T) := fun t ht =>
    (h t ht.1).2.2.2.2.1.continuousAt.continuousWithinAt
  have cr : ContinuousOn R (Icc 0 T) := fun t ht =>
    (h t ht.1).2.2.2.2.2.continuousAt.continuousWithinAt
  let e : ℝ → ℝ := fun t => (S t-1)^2 + (I t)^2 + R t
  let g : ℝ → ℝ := fun t => (S t-1)^2 + (3-S t)*(I t)^2 + ((S t-1)^2+1)*I t + R t
  let f : ℝ → ℝ := fun t => -((S t-1)^2/2 + (I t)^2/2 + I t + R t)
  have ce : ContinuousOn e (Icc 0 T) := by dsimp [e]; fun_prop
  have cg : ContinuousOn g (Icc 0 T) := by dsimp [g]; fun_prop
  have he : IntervalIntegrable e volume 0 T := ce.intervalIntegrable_of_Icc hT
  have hg : IntervalIntegrable g volume 0 T := cg.intervalIntegrable_of_Icc hT
  have hft : (∫ t in (0 : ℝ)..T, g t) = f T - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hg
    intro t ht
    rw [uIcc_of_le hT] at ht
    obtain ⟨_, _, _, hdS, hdI, hdR⟩ := h t ht.1
    dsimp [f, g]
    convert (((((hdS.sub_const 1).fun_pow 2).div_const 2).add
      ((hdI.fun_pow 2).div_const 2 )).fun_add hdI |>.fun_add hdR).fun_neg using 1 <;> first | rfl | ring
  constructor
  · rw [← expneg_integral T]
    apply intervalIntegral.integral_mono_on hT
      (Real.continuous_exp.comp continuous_neg |>.intervalIntegrable 0 T) he
    intro t ht
    dsimp [e]
    linarith [hr t ht.1, sq_nonneg (S t-1), sq_nonneg (I t)]
  · have hm : cumulative S I R T ≤ ∫ t in (0 : ℝ)..T, g t := by
      apply intervalIntegral.integral_mono_on hT he hg
      intro t ht
      dsimp [e, g]
      have ha := mul_nonneg (show 0 ≤ 2-S t by linarith [hs t ht.1]) (sq_nonneg (I t))
      have hb := mul_nonneg (show 0 ≤ (S t-1)^2+1 by positivity) (h t ht.1).2.1
      linarith
    rw [hft] at hm
    dsimp [f] at hm
    rw [hs0, hi0, hr0] at hm
    nlinarith [(h T hT).2.1, (h T hT).2.2.1, sq_nonneg (S T-1), sq_nonneg (I T)]

end OMA.P_mo_432360

open OMA.P_mo_432360

theorem OMA.solution : type_of% @OMA.S_mo_432360.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro S I R h hs hi hr
    have hb := bounds h hs hi hr
    refine ⟨hb, ?_, ?_⟩
    · apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto
        (fun t : ℝ => (5/2:ℝ) / t) atTop (𝓝 0))
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact div_nonneg (le_trans (by
          have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
          linarith) (hb t ht).1) ht
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact div_le_div_of_nonneg_right (hb t ht).2 ht
    · intro hsmall
      have hp : 0 < 1 - Real.exp (-1) := by
        have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
        linarith
      obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
        (hsmall ((1-Real.exp (-1))/2) (by linarith))).exists
      have he : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      linarith [(hb t (by linarith)).1]
  · constructor
    · intro t ht
      refine ⟨by norm_num, le_rfl, (Real.exp_pos _).le, ?_, ?_, ?_⟩
      · simpa using (hasDerivAt_const t (1 : ℝ))
      · simpa using (hasDerivAt_const t (0 : ℝ))
      · simpa using expneg_deriv t
    · intro T _
      simpa [cumulative] using expneg_integral T
