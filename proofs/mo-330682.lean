import OMAStatements.S_mo_330682

open MeasureTheory Filter Topology Asymptotics

namespace OMA.X_mo_330682

/-- derivative data of a `C³` function -/
theorem c3 (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) :
    Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧ Differentiable ℝ (deriv (deriv φ)) ∧
      Continuous (deriv (deriv (deriv φ))) := by
  have h3 : ContDiff ℝ (2 + 1) φ := (by norm_num : (3 : WithTop ℕ∞) = 2 + 1) ▸ hφ
  obtain ⟨hd0, -, h2⟩ := contDiff_succ_iff_deriv.mp h3
  have h2' : ContDiff ℝ (1 + 1) (deriv φ) := (by norm_num : (2 : WithTop ℕ∞) = 1 + 1) ▸ h2
  obtain ⟨hd1, -, h1⟩ := contDiff_succ_iff_deriv.mp h2'
  have h1' : ContDiff ℝ (0 + 1) (deriv (deriv φ)) := (by norm_num : (1 : WithTop ℕ∞) = 0 + 1) ▸ h1
  obtain ⟨hd2, -, h0⟩ := contDiff_succ_iff_deriv.mp h1'
  exact ⟨hd0, hd1, hd2, h0.continuous⟩

theorem abs_deriv_le (φ : ℝ → ℝ) (hd : Differentiable ℝ φ) (z : ℝ) :
    |deriv (fun w => |φ w|) z| ≤ |deriv φ z| := by
  rcases lt_trichotomy (φ z) 0 with h | h | h
  · have heq : (fun w => |φ w|) =ᶠ[𝓝 z] fun w => -φ w := by
      filter_upwards [hd.continuous.continuousAt.eventually (gt_mem_nhds h)] with w hw
      exact abs_of_neg hw
    rw [heq.deriv_eq, deriv.fun_neg, abs_neg]
  · by_cases hda : DifferentiableAt ℝ (fun w => |φ w|) z
    · have : IsLocalMin (fun w => |φ w|) z :=
        Eventually.of_forall fun w => by simp only [h, abs_zero]; exact abs_nonneg _
      rw [this.deriv_eq_zero, abs_zero]; exact abs_nonneg _
    · rw [deriv_zero_of_not_differentiableAt hda, abs_zero]; exact abs_nonneg _
  · have heq : (fun w => |φ w|) =ᶠ[𝓝 z] fun w => φ w := by
      filter_upwards [hd.continuous.continuousAt.eventually (lt_mem_nhds h)] with w hw
      exact abs_of_pos hw
    rw [heq.deriv_eq]

/-- if `|φ| = s φ` near `z0`, both differentiability claims hold -/
theorem of_local (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (z0 s : ℝ)
    (heq : (fun w => |φ w|) =ᶠ[𝓝 z0] fun w => s * φ w) :
    DifferentiableAt ℝ (fun w => |φ w|) z0 ∧
      DifferentiableAt ℝ (deriv (fun w => |φ w|)) z0 := by
  obtain ⟨hd0, hd1, -, -⟩ := c3 φ hφ
  refine ⟨((hd0 z0).const_mul s).congr_of_eventuallyEq heq, ?_⟩
  have h2 : deriv (fun w => |φ w|) =ᶠ[𝓝 z0] fun w => s * deriv φ w := by
    filter_upwards [heq.eventuallyEq_nhds] with w hw
    rw [hw.deriv_eq, deriv_const_mul _ (hd0 w)]
  exact ((hd1 z0).const_mul s).congr_of_eventuallyEq h2

theorem step (g : ℝ → ℝ) (hg : Differentiable ℝ g) (z0 r K : ℝ) (k : ℕ) (hK : 0 ≤ K)
    (h0 : g z0 = 0) (hb : ∀ w ∈ Metric.closedBall z0 r, |deriv g w| ≤ K * |w - z0| ^ k) :
    ∀ z ∈ Metric.closedBall z0 r, |g z| ≤ K * |z - z0| ^ (k + 1) := by
  intro z hz
  have hzr : |z - z0| ≤ r := by rw [Metric.mem_closedBall, Real.dist_eq] at hz; exact hz
  have := (convex_closedBall z0 |z - z0|).norm_image_sub_le_of_norm_deriv_le
    (f := g) (C := K * |z - z0| ^ k) (fun w _ => hg w) (fun w hw => ?_)
    (Metric.mem_closedBall_self (abs_nonneg _)) (by rw [Metric.mem_closedBall, Real.dist_eq])
  · rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
    rw [pow_succ, ← mul_assoc]; exact this
  · rw [Metric.mem_closedBall, Real.dist_eq] at hw
    rw [Real.norm_eq_abs]
    refine (hb w ?_).trans ?_
    · rw [Metric.mem_closedBall, Real.dist_eq]; linarith
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw k) hK

theorem cubic (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (z0 : ℝ) (h0 : φ z0 = 0)
    (h1 : deriv φ z0 = 0) (h2 : deriv (deriv φ) z0 = 0) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ Metric.closedBall z0 1,
      |φ z| ≤ C * |z - z0| ^ 3 ∧ |deriv φ z| ≤ C * |z - z0| ^ 2 := by
  obtain ⟨hd0, hd1, hd2, hc3⟩ := c3 φ hφ
  obtain ⟨M, hM⟩ := (isCompact_closedBall z0 1).exists_bound_of_continuousOn hc3.continuousOn
  set C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have b3 : ∀ w ∈ Metric.closedBall z0 1, |deriv (deriv (deriv φ)) w| ≤ C * |w - z0| ^ 0 := by
    intro w hw; rw [pow_zero, mul_one]; exact (hM w hw).trans (le_max_left _ _)
  have b2 := step _ hd2 z0 1 C 0 hC h2 b3
  have b1 := step _ hd1 z0 1 C 1 hC h1 b2
  have b0 := step _ hd0 z0 1 C 2 hC h0 b1
  exact ⟨C, hC, fun z hz => ⟨b0 z hz, b1 z hz⟩⟩

theorem deg3 (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (z0 : ℝ) (h0 : φ z0 = 0)
    (h1 : deriv φ z0 = 0) (h2 : deriv (deriv φ) z0 = 0) :
    DifferentiableAt ℝ (fun w => |φ w|) z0 ∧
      DifferentiableAt ℝ (deriv (fun w => |φ w|)) z0 := by
  obtain ⟨hd0, -, -, -⟩ := c3 φ hφ
  obtain ⟨C, hC, hb⟩ := cubic φ hφ z0 h0 h1 h2
  have hball : Metric.closedBall z0 1 ∈ 𝓝 z0 := Metric.closedBall_mem_nhds z0 one_pos
  have hA : HasDerivAt (fun w => |φ w|) 0 z0 := by
    rw [hasDerivAt_iff_isLittleO]
    have : (fun x => |φ x| - |φ z0| - (x - z0) • (0 : ℝ)) =O[𝓝 z0] fun x => ‖x - z0‖ ^ 3 := by
      refine IsBigO.of_bound C ?_
      filter_upwards [hball] with x hx
      rw [h0, abs_zero, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, abs_abs,
        norm_pow, norm_norm, Real.norm_eq_abs]
      exact (hb x hx).1
    exact this.trans_isLittleO (isLittleO_pow_sub_sub z0 (m := 3) (by norm_num))
  refine ⟨hA.differentiableAt, ?_⟩
  have hB : HasDerivAt (deriv (fun w => |φ w|)) 0 z0 := by
    rw [hasDerivAt_iff_isLittleO]
    have : (fun x => deriv (fun w => |φ w|) x - deriv (fun w => |φ w|) z0 - (x - z0) • (0 : ℝ))
        =O[𝓝 z0] fun x => ‖x - z0‖ ^ 2 := by
      refine IsBigO.of_bound C ?_
      filter_upwards [hball] with x hx
      rw [hA.deriv, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, norm_pow, norm_norm,
        Real.norm_eq_abs]
      exact (abs_deriv_le φ hd0 x).trans (hb x hx).2
    exact this.trans_isLittleO (isLittleO_pow_sub_sub z0 (m := 2) (by norm_num))
  exact hB.differentiableAt

theorem deg2 (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (z0 : ℝ) (h0 : φ z0 = 0)
    (h1 : deriv φ z0 = 0) (h2 : deriv (deriv φ) z0 ≠ 0) :
    DifferentiableAt ℝ (fun w => |φ w|) z0 ∧
      DifferentiableAt ℝ (deriv (fun w => |φ w|)) z0 := by
  obtain ⟨hd0, hd1, hd2, -⟩ := c3 φ hφ
  set s : ℝ := if 0 < deriv (deriv φ) z0 then 1 else -1 with hs
  have hs2 : s * s = 1 := by rw [hs]; split_ifs <;> norm_num
  have hsabs : |s| = 1 := by rw [hs]; split_ifs <;> norm_num
  have hpos0 : 0 < s * deriv (deriv φ) z0 := by
    rw [hs]; split_ifs with h
    · linarith
    · have : deriv (deriv φ) z0 < 0 := lt_of_le_of_ne (not_lt.mp h) h2
      linarith
  have hev : ∀ᶠ w in 𝓝 z0, 0 < s * deriv (deriv φ) w :=
    ((continuous_const.mul hd2.continuous).continuousAt (x := z0)).eventually (lt_mem_nhds hpos0)
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have key : ∀ z ∈ Metric.ball z0 r, 0 ≤ s * φ z := by
    intro z hz
    have hψ : ∀ w, HasDerivAt (fun w => s * φ w) (s * deriv φ w) w :=
      fun w => (hd0 w).hasDerivAt.const_mul s
    have hψ1 : ∀ w, HasDerivAt (fun w => s * deriv φ w) (s * deriv (deriv φ) w) w :=
      fun w => (hd1 w).hasDerivAt.const_mul s
    have hc : Continuous fun w => s * φ w := continuous_const.mul hd0.continuous
    have hc1 : Continuous fun w => s * deriv φ w := continuous_const.mul hd1.continuous
    rcases lt_trichotomy z z0 with hlt | heq | hgt
    · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun w => s * φ w) (fun w => s * deriv φ w)
        hlt hc.continuousOn (fun w _ => hψ w)
      obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope (fun w => s * deriv φ w)
        (fun w => s * deriv (deriv φ) w) hξ.2 hc1.continuousOn (fun w _ => hψ1 w)
      have hηb : η ∈ Metric.ball z0 r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
        constructor <;> linarith [hη.1, hη.2, hξ.1, hξ.2]
      have hp := hrb η hηb
      rw [hηe, h1, mul_zero, zero_sub] at hp
      have hden : 0 < z0 - ξ := by linarith [hξ.2]
      have hneg : s * deriv φ ξ < 0 := by
        rw [div_pos_iff_of_pos_right hden] at hp; linarith
      rw [h0, mul_zero, zero_sub] at hξe
      have hden2 : 0 < z0 - z := by linarith
      rw [hξe] at hneg
      have := (div_neg_iff.mp hneg)
      rcases this with ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · linarith
    · subst heq; rw [h0, mul_zero]
    · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun w => s * φ w) (fun w => s * deriv φ w)
        hgt hc.continuousOn (fun w _ => hψ w)
      obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope (fun w => s * deriv φ w)
        (fun w => s * deriv (deriv φ) w) hξ.1 hc1.continuousOn (fun w _ => hψ1 w)
      have hηb : η ∈ Metric.ball z0 r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
        constructor <;> linarith [hη.1, hη.2, hξ.1, hξ.2]
      have hp := hrb η hηb
      rw [hηe, h1, mul_zero, sub_zero] at hp
      have hden : 0 < ξ - z0 := by linarith [hξ.1]
      have hposξ : 0 < s * deriv φ ξ := by
        rw [div_pos_iff_of_pos_right hden] at hp; exact hp
      rw [h0, mul_zero, sub_zero] at hξe
      have hden2 : 0 < z - z0 := by linarith
      rw [hξe, div_pos_iff_of_pos_right hden2] at hposξ
      exact hposξ.le
  apply of_local φ hφ z0 s
  filter_upwards [Metric.ball_mem_nhds z0 hr] with z hz
  have := key z hz
  rw [show |φ z| = |s * φ z| by rw [abs_mul, hsabs, one_mul], abs_of_nonneg this]

theorem good (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (z0 : ℝ) (h : ¬ (φ z0 = 0 ∧ deriv φ z0 ≠ 0)) :
    DifferentiableAt ℝ (fun w => |φ w|) z0 ∧
      DifferentiableAt ℝ (deriv (fun w => |φ w|)) z0 := by
  obtain ⟨hd0, -, -, -⟩ := c3 φ hφ
  by_cases h0 : φ z0 = 0
  · have h1 : deriv φ z0 = 0 := by by_contra h1; exact h ⟨h0, h1⟩
    by_cases h2 : deriv (deriv φ) z0 = 0
    · exact deg3 φ hφ z0 h0 h1 h2
    · exact deg2 φ hφ z0 h0 h1 h2
  · rcases lt_or_gt_of_ne h0 with hn | hp
    · apply of_local φ hφ z0 (-1)
      filter_upwards [hd0.continuous.continuousAt.eventually (gt_mem_nhds hn)] with w hw
      rw [abs_of_neg hw]; ring
    · apply of_local φ hφ z0 1
      filter_upwards [hd0.continuous.continuousAt.eventually (lt_mem_nhds hp)] with w hw
      rw [abs_of_pos hw]; ring

theorem countable_bad (φ : ℝ → ℝ) (hd : Differentiable ℝ φ) :
    {z | φ z = 0 ∧ deriv φ z ≠ 0}.Countable := by
  have hdisc : IsDiscrete {z | φ z = 0 ∧ deriv φ z ≠ 0} := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hz
    rw [inf_principal_eq_bot]
    filter_upwards [(hd z).hasDerivAt.eventually_ne hz.2 (c := 0)] with w hw
    exact fun h => hw h.1
  exact (HereditarilyLindelofSpace.isHereditarilyLindelof_univ.isLindelof_subset
    (Set.subset_univ _)).countable_of_isDiscrete hdisc

end OMA.X_mo_330682

open OMA.X_mo_330682 in
theorem OMA.solution : type_of% @OMA.S_mo_330682.main := by
  intro n f hf hpos _ _ x a c _
  intro h
  set L : ℝ → ℝ := fun t => Real.log (f t) with hLdef
  have hL : ContDiff ℝ 3 L := hf.log fun t => (hpos t).ne'
  have hLd : Differentiable ℝ L := hL.differentiable (by norm_num)
  have hLc : Continuous (deriv L) := hL.continuous_deriv (by norm_num)
  set φ : (Fin n → ℝ) → ℝ → ℝ := fun y z =>
    Real.exp (Real.log (f (x + c * z)) - Real.log (f x) +
      ∑ i, (Real.log (f (y i)) - Real.log (f (a i)))) - 1 with hφ
  set Dv : ℝ × (Fin n → ℝ) → ℝ := fun p =>
    Real.exp (Real.log (f (x + c * p.1)) - Real.log (f x) +
      ∑ i, (Real.log (f (p.2 i)) - Real.log (f (a i)))) * (deriv L (x + c * p.1) * c) with hDv
  have hderiv : ∀ y z, HasDerivAt (φ y) (Dv (z, y)) z := by
    intro y z
    have h1 : HasDerivAt (fun z => x + c * z) c z := by
      simpa using ((hasDerivAt_id z).const_mul c).const_add x
    have h2 : HasDerivAt (fun z => L (x + c * z)) (deriv L (x + c * z) * c) z := by
      have := HasDerivAt.comp z ((hLd (x + c * z)).hasDerivAt) h1
      simpa [Function.comp_def] using this
    have h3 := ((h2.sub_const (L x)).add_const
      (∑ i, (Real.log (f (y i)) - Real.log (f (a i))))).exp.sub_const 1
    exact h3
  have hC3 : ∀ y, ContDiff ℝ 3 (φ y) := by
    intro y
    have : ContDiff ℝ 3 fun z => L (x + c * z) := hL.comp (by fun_prop)
    exact ((this.sub contDiff_const).add contDiff_const).exp.sub contDiff_const
  have hφc : Continuous fun p : ℝ × (Fin n → ℝ) => φ p.2 p.1 := by
    have h1 : Continuous fun p : ℝ × (Fin n → ℝ) => L (x + c * p.1) :=
      hL.continuous.comp (by fun_prop)
    have h2 : Continuous fun p : ℝ × (Fin n → ℝ) => ∑ i, (L (p.2 i) - L (a i)) :=
      continuous_finsetSum _ fun i _ => (hL.continuous.comp (by fun_prop)).sub continuous_const
    exact (Real.continuous_exp.comp ((h1.sub continuous_const).add h2)).sub continuous_const
  have hDc : Continuous Dv := by
    have h1 : Continuous fun p : ℝ × (Fin n → ℝ) => L (x + c * p.1) :=
      hL.continuous.comp (by fun_prop)
    have h2 : Continuous fun p : ℝ × (Fin n → ℝ) => ∑ i, (L (p.2 i) - L (a i)) :=
      continuous_finsetSum _ fun i _ => (hL.continuous.comp (by fun_prop)).sub continuous_const
    have h3 : Continuous fun p : ℝ × (Fin n → ℝ) => deriv L (x + c * p.1) * c :=
      (hLc.comp (by fun_prop)).mul continuous_const
    exact (Real.continuous_exp.comp ((h1.sub continuous_const).add h2)).mul h3
  set N : Set (ℝ × (Fin n → ℝ)) := {p | φ p.2 p.1 = 0 ∧ Dv p ≠ 0} with hN
  have hNm : MeasurableSet N :=
    (isClosed_eq hφc continuous_const).measurableSet.inter
      (isOpen_ne_fun hDc continuous_const).measurableSet
  refine ⟨N, hNm, ?_, ?_⟩
  · rw [Measure.prod_apply_symm hNm]
    have : ∀ y : Fin n → ℝ, volume ((fun z => (z, y)) ⁻¹' N) = 0 := by
      intro y
      apply Set.Countable.measure_zero
      have hc := countable_bad (φ y) (hC3 y |>.differentiable (by norm_num))
      have e : (fun z => (z, y)) ⁻¹' N = {z | φ y z = 0 ∧ deriv (φ y) z ≠ 0} := by
        ext z
        show (φ y z = 0 ∧ Dv (z, y) ≠ 0) ↔ (φ y z = 0 ∧ deriv (φ y) z ≠ 0)
        rw [(hderiv y z).deriv]
      rw [e]; exact hc
    simp [this]
  · intro p hp
    have hnot : ¬ (φ p.2 p.1 = 0 ∧ deriv (φ p.2) p.1 ≠ 0) := by
      rw [(hderiv p.2 p.1).deriv]; exact hp
    exact good (φ p.2) (hC3 p.2) p.1 hnot
