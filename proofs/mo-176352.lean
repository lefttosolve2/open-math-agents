import OMAStatements.S_mo_176352
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_176352.main := by
  intro Ω E _ _ _ _ P _ X g h K _ C D subcrit supp mg pos localBd free decay mild mx ix energy
  let q := K.real univ
  have int (t : ℝ) : Integrable (fun s => g (t-s)) K := by
    obtain ⟨B,hB⟩ := localBd t
    apply Integrable.mono' (integrable_const B) (mg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    filter_upwards [supp] with s hs
    change ‖g (t-s)‖ ≤ B
    rw [Real.norm_of_nonneg (pos _)]
    exact hB ⟨_,sub_le_self t hs,rfl⟩
  let M := D / (1-q)
  have bd (t : ℝ) : g t ≤ M := by
    let B := sSup (g '' Iic t)
    have le (r : ℝ) (hr : r ≤ t) : g r ≤ B := le_csSup (localBd t) ⟨r,hr,rfl⟩
    have top : B ≤ D + q*B := by
      unfold B
      apply csSup_le ((nonempty_Iic (a := t)).image g)
      rintro _ ⟨r,hr,rfl⟩
      apply (mild r).trans
      apply add_le_add (free r)
      have e : (∫ _ : ℝ, B ∂K) = q*B := by rw [integral_const,smul_eq_mul]
      rw [← e]
      apply integral_mono_ae (int r) (integrable_const _)
      filter_upwards [supp] with s hs using le _ ((sub_le_self r hs).trans hr)
    apply (le t le_rfl).trans
    exact (le_div_iff₀ (sub_pos.mpr subcrit)).mpr (by linarith)
  have ub : IsBoundedUnder (· ≤ ·) atTop g := isBoundedUnder_of ⟨M,bd⟩
  have lb : IsCoboundedUnder (· ≤ ·) atTop g :=
    (isBoundedUnder_of (f := atTop) (u := g) (r := (· ≥ ·)) ⟨0,pos⟩).isCoboundedUnder_le
  let L := limsup g atTop
  have vanish : L ≤ 0 := by
    by_contra! hL
    let b := L + (1-q)*L
    have inc : L < b := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr subcrit) hL)
    have hb := eventually_lt_of_limsup_lt inc ub
    let f := fun t s => max (g (t-s)) b
    have meas (t : ℝ) : AEStronglyMeasurable (f t) K :=
      ((mg.comp (measurable_const.sub measurable_id)).max measurable_const).aestronglyMeasurable
    have dom (t s : ℝ) : ‖f t s‖ ≤ max M b := by
      unfold f
      rw [Real.norm_of_nonneg ((pos _).trans (le_max_left _ _))]
      exact max_le_max (bd _) le_rfl
    have conv (s : ℝ) : Tendsto (fun t => f t s) atTop (𝓝 b) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_atTop_add_const_right atTop (-s) tendsto_id).eventually hb] with t ht
      exact (max_eq_right (by simpa [sub_eq_add_neg] using ht.le)).symm
    have lim : Tendsto (fun t => ∫ s, f t s ∂K) atTop (𝓝 (q*b)) := by
      have l := tendsto_integral_filter_of_dominated_convergence (μ := K)
        (F := f) (f := fun _ => b) (fun _ => max M b) (Eventually.of_forall meas)
        (Eventually.of_forall (fun t => Eventually.of_forall (dom t))) (integrable_const _)
        (Eventually.of_forall conv)
      simpa only [integral_const,smul_eq_mul,q] using l
    have upper : g ≤ᶠ[atTop] (fun t => h t + ∫ s, f t s ∂K) := by
      refine Eventually.of_forall fun t => (mild t).trans (add_le_add le_rfl ?_)
      exact integral_mono (int t) (Integrable.mono' (integrable_const _) (meas t)
        (Eventually.of_forall (dom t))) (fun _ => le_max_left _ _)
    have l := decay.add lim
    have hl : L ≤ 0 + q*b := (limsup_le_limsup upper lb l.isBoundedUnder_le).trans l.limsup_eq.le
    have hh := mul_pos (sq_pos_of_pos (show 0 < 1-q from sub_pos.mpr subcrit)) hL
    unfold b at hl
    linarith
  have zero : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_order]
    exact ⟨fun _ ha => Eventually.of_forall fun t => ha.trans_le (pos t),
      fun _ ha => eventually_lt_of_limsup_lt (vanish.trans_lt ha) ub⟩
  have cv : TendstoInMeasure P X atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε he
    have lim : Tendsto (fun t => C*g t / ε^2) atTop (𝓝 0) := by
      simpa using (zero.const_mul C).div_const (ε^2)
    apply squeeze_zero (fun _ => measureReal_nonneg) _ lim
    intro t
    rw [le_div_iff₀ (by positivity),mul_comm]
    have mk := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ => sq_nonneg _) (ix t) (ε^2)
    apply le_trans _ (mk.trans (energy t))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine measureReal_mono ?_
    intro ω hw
    exact pow_le_pow_left₀ he.le (by simpa using hw) 2
  exact ⟨bd,zero,cv,cv.tendstoInDistribution mx⟩
