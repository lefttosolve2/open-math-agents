import OMAStatements.S_mo_508253

open Set Filter Topology
open scoped ContDiff
open OMA.S_mo_508253

private lemma hasDerivAt_congr' {f g : ℝ → ℝ} {a b x : ℝ}
    (h : HasDerivAt f a x) (hfg : ∀ t, f t = g t) (hab : a = b) : HasDerivAt g b x := by
  rw [← hab]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hfg t).symm)

private lemma pd_unit (u : ℝ → ℝ) (x : ℝ) :
    pd (Module.Basis.singleton Unit ℝ) u () x = deriv u x := by
  unfold pd
  simp only [Module.Basis.singleton_apply]
  rfl

private lemma deriv_pos_of_pos_second_deriv {f : ℝ → ℝ} {x0 : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hx0 : x0 ∈ U) (hmax : IsLocalMax f x0)
    (hf1 : DifferentiableOn ℝ f U)
    (hf2 : HasDerivAt (deriv f) (deriv (deriv f) x0) x0) :
    deriv (deriv f) x0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have h0 : deriv f x0 = 0 := hmax.deriv_eq_zero
  have hgt : {t : ℝ | 0 < t⁻¹ • (deriv f (x0 + t) - deriv f x0)} ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    hf2.tendsto_slope_zero_right (Ioi_mem_nhds hpos)
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.mem_nhdsWithin_iff.mp hgt
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.isOpen_iff.mp hU x0 hx0
  obtain ⟨δ3, hδ3_pos, hδ3⟩ := Metric.eventually_nhds_iff.mp hmax
  let δ : ℝ := min (min δ1 δ2) δ3 / 2
  have hδ_pos : 0 < δ := by positivity
  have hIcc_sub : Icc x0 (x0 + δ) ⊆ U := by
    intro y hy
    apply hδ2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle2 : δ < δ2 := by
      have : min (min δ1 δ2) δ3 ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
      dsimp only [δ]; linarith
    constructor <;> linarith [hy.1, hy.2]
  have hcont : ContinuousOn f (Icc x0 (x0 + δ)) :=
    (hf1.mono hIcc_sub).continuousOn
  have hdiff : DifferentiableOn ℝ f (Ioo x0 (x0 + δ)) :=
    hf1.mono (Ioo_subset_Icc_self.trans hIcc_sub)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f (by linarith : x0 < x0 + δ) hcont hdiff
  have hc_pos : 0 < deriv f c := by
    have ht_mem : c - x0 ∈ Metric.ball (0 : ℝ) δ1 ∩ Ioi 0 := by
      refine ⟨?_, sub_pos.mpr hc.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hle1 : δ < δ1 := by
        have : min (min δ1 δ2) δ3 ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
        dsimp only [δ]; linarith
      constructor <;> linarith [hc.1, hc.2]
    have h1 := hδ1 ht_mem
    simp only [Set.mem_ofPred_eq, h0, sub_zero, add_sub_cancel, smul_eq_mul] at h1
    have hinv_pos : 0 < (c - x0)⁻¹ := inv_pos.mpr (sub_pos.mpr hc.1)
    nlinarith
  have hfle : f (x0 + δ) ≤ f x0 := by
    apply hδ3
    rw [Real.dist_eq, abs_lt]
    have hle3 : δ < δ3 := by
      have : min (min δ1 δ2) δ3 ≤ δ3 := min_le_right _ _
      dsimp only [δ]; linarith
    constructor <;> linarith
  have hslope_le : (f (x0 + δ) - f x0) / ((x0 + δ) - x0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfle) (by linarith)
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508253.main) := by
  intro hmain
  let B : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let ρ : ℝ → ℝ := fun x => x * (x - 1)
  have hρ_smooth : ContDiff ℝ ∞ ρ := contDiff_id.mul (contDiff_id.sub contDiff_const)
  have hρ_reg : ∀ x : ℝ, ρ x = 0 → fderiv ℝ ρ x ≠ 0 := by
    intro x hx h0
    have hderiv : HasDerivAt ρ (2 * x - 1) x :=
      hasDerivAt_congr' ((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1))
        (fun _ => rfl) (by dsimp; ring)
    have h1 : 2 * x - 1 = 0 := by
      have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h0
      simp only [zero_apply] at this
      change deriv ρ x = 0 at this
      rw [hderiv.deriv] at this
      exact this
    rcases mul_eq_zero.mp hx with rfl | hx1
    · linarith
    · linarith
  have hU_eq : {x : ℝ | ρ x < 0} = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, ρ, mem_Ioo]
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨h0, h1⟩
      nlinarith
  have hU_conn : IsConnected {x : ℝ | ρ x < 0} := by
    rw [hU_eq]; exact isConnected_Ioo (by norm_num)
  have hU_bdd : Bornology.IsBounded {x : ℝ | ρ x < 0} := by
    rw [hU_eq]; exact Metric.isBounded_Ioo 0 1
  have hcl_eq : closure {x : ℝ | ρ x < 0} = Icc (0 : ℝ) 1 := by
    rw [hU_eq, closure_Ioo (by norm_num)]
  have hfr_eq : frontier {x : ℝ | ρ x < 0} = {0, 1} := by
    rw [hU_eq, frontier_Ioo (by norm_num)]
  let a : Unit → Unit → ℝ → ℝ := fun _ _ x => x ^ 2
  let b : Unit → ℝ → ℝ := fun _ _ => -1
  have ha_holder : ∀ i j, Holder 1 (closure {x : ℝ | ρ x < 0}) (a i j) := by
    intro _ _
    refine ⟨2, by norm_num, fun x hx y hy => ?_⟩
    rw [hcl_eq] at hx hy
    simp only [a, Real.rpow_one, Real.dist_eq]
    have hfac : |x ^ 2 - y ^ 2| = |x + y| * |x - y| := by
      rw [← abs_mul]; congr 1; ring
    rw [hfac]
    have hsum : |x + y| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have hb_holder : ∀ i, Holder 1 (closure {x : ℝ | ρ x < 0}) (b i) := by
    intro _
    exact ⟨0, le_rfl, fun x _ y _ => by simp [b]⟩
  have ha_symm : ∀ x ∈ {x : ℝ | ρ x < 0}, ∀ i j, a i j x = a j i x := fun _ _ _ _ => rfl
  have ha_pos : ∀ x ∈ {x : ℝ | ρ x < 0}, ∀ ξ : Unit → ℝ, ξ ≠ 0 →
      0 < ∑ i : Unit, ∑ j : Unit, a i j x * ξ i * ξ j := by
    intro x hx ξ hξ
    rw [hU_eq] at hx
    have hξ0 : ξ () ≠ 0 := by
      intro h0; exact hξ (funext fun u => by cases u; exact h0)
    simp only [Fintype.sum_unique, a]
    have h1 : 0 < x ^ 2 := sq_pos_of_pos hx.1
    have h2 : 0 < ξ () ^ 2 := sq_pos_of_ne_zero hξ0
    nlinarith
  obtain ⟨eig, u, hpair, _⟩ := hmain ℝ Unit B ρ hρ_smooth hρ_reg hU_conn hU_bdd
    1 a b (by norm_num) le_rfl ha_holder hb_holder ha_symm ha_pos
  rcases hpair with ⟨hu_c2, hu_cont, hu_fr, hu_ode⟩
  rw [hU_eq] at hu_c2 hu_ode
  rw [hcl_eq] at hu_cont
  rw [hfr_eq] at hu_fr
  have hu0 : u 0 = 0 := hu_fr (by simp)
  have hu1 : u 1 = 0 := hu_fr (by simp)
  have hu_eq : ∀ x ∈ Ioo (0 : ℝ) 1, -(x ^ 2 * deriv (deriv u) x) - deriv u x = eig * u x := by
    intro x hx
    have h := (hu_ode x hx).2
    simp only [op, Fintype.sum_unique, a, b, neg_one_mul] at h
    have hpd1 : pd B u () x = deriv u x := pd_unit u x
    have hpd2 : pd B (fun y => pd B u () y) () x = deriv (deriv u) x := by
      have heq : (fun y => pd B u () y) = deriv u := funext (pd_unit u)
      rw [heq, pd_unit]
    rw [hpd1, hpd2] at h
    linarith
  have hu_diff : DifferentiableOn ℝ u (Ioo 0 1) :=
    hu_c2.differentiableOn (by norm_num)
  have hdu_diff : DifferentiableOn ℝ (deriv u) (Ioo 0 1) := by
    have h1 : ContDiffOn ℝ 1 (deriv u) (Ioo 0 1) :=
      hu_c2.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact h1.differentiableOn (by norm_num)
  obtain ⟨x0, hx0_cl, hx0_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1 / 2, by norm_num, by norm_num⟩ hu_cont
  have hx0_mem : x0 ∈ Ioo (0 : ℝ) 1 := by
    have hhalf_pos : 0 < u (1 / 2) := (hu_ode (1 / 2) (by norm_num)).1
    have hge : u (1 / 2) ≤ u x0 := hx0_max ⟨by norm_num, by norm_num⟩
    have hx0_ne0 : x0 ≠ 0 := by intro h; subst h; linarith
    have hx0_ne1 : x0 ≠ 1 := by intro h; subst h; linarith
    exact ⟨lt_of_le_of_ne hx0_cl.1 hx0_ne0.symm, lt_of_le_of_ne hx0_cl.2 hx0_ne1⟩
  have hloc_max : IsLocalMax u x0 := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hx0_mem.1 hx0_mem.2) fun y hy => ?_
    exact hx0_max (Ioo_subset_Icc_self hy)
  have hdu_x0 : deriv u x0 = 0 := hloc_max.deriv_eq_zero
  have hddu_x0 : deriv (deriv u) x0 ≤ 0 :=
    deriv_pos_of_pos_second_deriv isOpen_Ioo hx0_mem hloc_max hu_diff
      (hdu_diff.differentiableAt (Ioo_mem_nhds hx0_mem.1 hx0_mem.2)).hasDerivAt
  have heig_nn : 0 ≤ eig := by
    have h := hu_eq x0 hx0_mem
    rw [hdu_x0, sub_zero] at h
    have hux0 : 0 < u x0 := (hu_ode x0 hx0_mem).1
    have hx02 : 0 ≤ x0 ^ 2 := sq_nonneg x0
    nlinarith
  let F : ℝ → ℝ := fun x => Real.exp (-1 / x) * deriv u x
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (-eig * u x * Real.exp (-1 / x) / x ^ 2) x := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx.1
    have hinv : HasDerivAt (fun t : ℝ => -1 / t) (1 / x ^ 2) x :=
      hasDerivAt_congr' (hasDerivAt_inv hxne).neg (fun t => by simp [Pi.neg_apply]; ring) (by ring)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-1 / t))
        (Real.exp (-1 / x) * (1 / x ^ 2)) x := hinv.exp
    have hdux : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
      (hdu_diff.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
    have hode := hu_eq x hx
    refine hasDerivAt_congr' (hexp.mul hdux) (fun _ => rfl) ?_
    field_simp [hxne]
    nlinarith
  have heig_pos : 0 < eig := by
    rcases eq_or_lt_of_le heig_nn with rfl | hpos
    · have hF0 : ∀ x ∈ Ioo (0 : ℝ) 1, F x = 0 := by
        have hFx0 : F x0 = 0 := by simp [F, hdu_x0]
        have hF_const : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a < b → F b = F a := by
          intro a b ha hb hab
          have hsub : Icc a b ⊆ Ioo 0 1 := fun t ht => ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
          obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope F hab
            (fun t ht => (hF_deriv t (hsub ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hF_deriv t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
          have hdc : deriv F c = 0 := by
            have h := (hF_deriv c (hsub (Ioo_subset_Icc_self hc))).deriv
            simpa using h
          rw [hdc] at hslope
          exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith))
        intro x hx
        rcases lt_trichotomy x x0 with hlt | rfl | hgt
        · rw [← hF_const x x0 hx hx0_mem hlt, hFx0]
        · exact hFx0
        · rw [hF_const x0 x hx0_mem hx hgt, hFx0]
      have hdu0 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv u x = 0 := by
        intro x hx
        have h := hF0 x hx
        simp only [F, mul_eq_zero] at h
        exact h.resolve_left (ne_of_gt (Real.exp_pos _))
      have hu_const : ∀ x ∈ Icc (0 : ℝ) 1, u x = u 0 := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hxpos
        · rfl
        · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope u hxpos
            (hu_cont.mono (Icc_subset_Icc_right hx.2))
            (hu_diff.mono (Ioo_subset_Ioo le_rfl hx.2))
          have hc_mem : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, lt_of_lt_of_le hc.2 hx.2⟩
          rw [hdu0 c hc_mem] at hslope
          exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith))
      have hhalf := hu_const (1 / 2) ⟨by norm_num, by norm_num⟩
      have hpos := (hu_ode (1 / 2) (by norm_num)).1
      linarith
    · exact hpos
  have hF_anti : StrictAntiOn F (Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
    · exact fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hF_deriv x hx).deriv]
      have hux : 0 < u x := (hu_ode x hx).1
      have hexp : 0 < Real.exp (-1 / x) := Real.exp_pos _
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
      have hnum : 0 < eig * u x * Real.exp (-1 / x) := by positivity
      have : -eig * u x * Real.exp (-1 / x) / x ^ 2 =
          -(eig * u x * Real.exp (-1 / x) / x ^ 2) := by ring
      rw [this]
      exact neg_lt_zero.mpr (div_pos hnum hx2)
  let x1 : ℝ := x0 / 2
  have hx1_pos : 0 < x1 := by dsimp only [x1]; linarith [hx0_mem.1]
  have hx1_lt : x1 < x0 := by dsimp only [x1]; linarith [hx0_mem.1]
  have hx1_mem : x1 ∈ Ioo (0 : ℝ) 1 := ⟨hx1_pos, lt_trans hx1_lt hx0_mem.2⟩
  let c : ℝ := F x1
  have hc_pos : 0 < c := by
    have hFx0 : F x0 = 0 := by simp [F, hdu_x0]
    have hlt := hF_anti hx1_mem hx0_mem hx1_lt
    linarith
  let hfun : ℝ → ℝ := fun t => u t - c * Real.log t
  have hh_mono : MonotoneOn hfun (Ioc 0 x1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x1) ?_ ?_ ?_
    · refine (hu_cont.mono (fun t ht => ⟨ht.1.le, le_trans ht.2 hx1_mem.2.le⟩)).sub ?_
      exact continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)
    · rw [interior_Ioc]
      refine (hu_diff.mono (Ioo_subset_Ioo le_rfl hx1_mem.2.le)).sub ?_
      exact (differentiableOn_const c).mul
        (Real.differentiableOn_log.mono fun t ht => ne_of_gt ht.1)
    · intro t ht
      rw [interior_Ioc] at ht
      have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hx1_mem.2⟩
      have hd_u : HasDerivAt u (deriv u t) t :=
        (hu_diff.differentiableAt (Ioo_mem_nhds ht_mem.1 ht_mem.2)).hasDerivAt
      have hd_log : HasDerivAt (fun s => c * Real.log s) (c * t⁻¹) t :=
        (Real.hasDerivAt_log (ne_of_gt ht.1)).const_mul c
      have hd_h : HasDerivAt hfun (deriv u t - c * t⁻¹) t :=
        hasDerivAt_congr' (hd_u.sub hd_log) (fun _ => rfl) rfl
      rw [hd_h.deriv]
      have hFt : c ≤ F t := (hF_anti ht_mem hx1_mem ht.2).le
      have hdu_ge : c * Real.exp (1 / t) ≤ deriv u t := by
        have h1 : F t * Real.exp (1 / t) = deriv u t := by
          simp only [F]
          rw [mul_comm (Real.exp (-1 / t)), mul_assoc, ← Real.exp_add]
          have : -1 / t + 1 / t = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
        rw [← h1]
        exact mul_le_mul_of_nonneg_right hFt (Real.exp_pos _).le
      have hexp_ge : t⁻¹ ≤ Real.exp (1 / t) := by
        have := Real.add_one_le_exp (1 / t)
        rw [one_div] at this ⊢
        linarith
      have hc_ge : c * t⁻¹ ≤ c * Real.exp (1 / t) :=
        mul_le_mul_of_nonneg_left hexp_ge hc_pos.le
      linarith
  let M : ℝ := u x1 / c + 1
  let ε : ℝ := min (x1 / 2) (x1 * Real.exp (-M))
  have hε_pos : 0 < ε := lt_min (by linarith) (mul_pos hx1_pos (Real.exp_pos _))
  have hε_le : ε ≤ x1 := le_trans (min_le_left _ _) (by linarith)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt hε_le hx1_mem.2
  have hmono_le : hfun ε ≤ hfun x1 := hh_mono ⟨hε_pos, hε_le⟩ ⟨hx1_pos, le_rfl⟩ hε_le
  have huε_pos : 0 < u ε := (hu_ode ε ⟨hε_pos, hε_lt1⟩).1
  have hlog_ge : M ≤ Real.log x1 - Real.log ε := by
    have hε_le2 : ε ≤ x1 * Real.exp (-M) := min_le_right _ _
    have h1 : Real.log ε ≤ Real.log (x1 * Real.exp (-M)) :=
      Real.log_le_log hε_pos hε_le2
    rw [Real.log_mul (ne_of_gt hx1_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    linarith
  have hmul : c * M ≤ c * (Real.log x1 - Real.log ε) :=
    mul_le_mul_of_nonneg_left hlog_ge hc_pos.le
  have hcM : c * M = u x1 + c := by
    simp only [M]
    field_simp [ne_of_gt hc_pos]
  simp only [hfun] at hmono_le
  linarith
