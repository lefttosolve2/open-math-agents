import OMAStatements.S_mo_252932
-- Credit: @hooplajoop (thanking @yizhizhangxiu for formalizing the problem statement)

namespace MO252932

open scoped Manifold ContDiff ENNReal Pointwise
open Set Metric Filter Topology MeasureTheory

abbrev E (n : ℕ) := OMA.S_mo_252932.E n




/-! ### Part 1: Inverse Function Theorem for global `C^∞` bijections -/

lemma contDiff_symm_of_equiv_cle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (F : X ≃ X) (hF : ContDiff ℝ ∞ F)
    (hderiv : ∀ x, ∃ e : X ≃L[ℝ] X, HasFDerivAt F (e : X →L[ℝ] X) x) :
    ContDiff ℝ ∞ F.symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let x := F.symm y
  have hFx : F x = y := F.apply_symm_apply y
  obtain ⟨e, he⟩ := hderiv x
  have hcd : ContDiffAt ℝ ∞ F x := hF.contDiffAt
  have hstrict0 : HasStrictFDerivAt F (fderiv ℝ F x) x :=
    hcd.hasStrictFDerivAt (by simp)
  have hfeq : fderiv ℝ F x = (e : X →L[ℝ] X) := he.fderiv
  rw [hfeq] at hstrict0
  have hloc_cd : ContDiffAt ℝ ∞ (hcd.localInverse he (by simp)) (F x) :=
    hcd.to_localInverse he (by simp)
  have hev : F.symm =ᶠ[𝓝 (F x)] hcd.localInverse he (by simp) := by
    have hst : HasStrictFDerivAt F (e : X →L[ℝ] X) x :=
      hcd.hasStrictFDerivAt (by simp) |> fun hs => by rwa [hs.hasFDerivAt.unique he] at hs
    filter_upwards [hst.eventually_right_inverse] with z hz
    apply F.injective
    rw [F.apply_symm_apply]
    exact hz.symm
  rw [← hFx]
  exact hloc_cd.congr_of_eventuallyEq hev

/-! ### Part 2: 1D smooth diffeomorphisms from positive smooth derivatives -/

lemma strictMono_and_surjective_of_deriv_ge {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ x, HasDerivAt g (deriv g x) x) (hge : ∀ x, c ≤ deriv g x) :
    StrictMono g ∧ Function.Surjective g := by
  have hmono : StrictMono g := by
    apply strictMono_of_deriv_pos
    intro x
    linarith [hge x]
  have hdiff : Differentiable ℝ (fun t => g t - c * t) := fun t =>
    ((hd t).sub ((hasDerivAt_id t).const_mul c)).differentiableAt
  have hmono' : Monotone (fun t => g t - c * t) := by
    apply monotone_of_deriv_nonneg hdiff
    intro t
    have h1 : HasDerivAt (fun s => g s - c * s) (deriv g t - c * 1) t :=
      (hd t).sub ((hasDerivAt_id t).const_mul c)
    rw [h1.deriv]; linarith [hge t]
  have hsurj : Function.Surjective g := by
    intro y
    have hcont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    let a : ℝ := min 0 ((y - g 0) / c - 1)
    let b : ℝ := max 0 ((y - g 0) / c + 1)
    have ha0 : a ≤ 0 := min_le_left _ _
    have hb0 : 0 ≤ b := le_max_left _ _
    have hab : a ≤ b := ha0.trans hb0
    have hga : g a ≤ y := by
      have h1 : g a - c * a ≤ g 0 - c * 0 := hmono' ha0
      have h2 : a ≤ (y - g 0) / c - 1 := min_le_right _ _
      have h3 : c * a ≤ c * ((y - g 0) / c - 1) := mul_le_mul_of_nonneg_left h2 hc.le
      have h4 : c * ((y - g 0) / c - 1) = y - g 0 - c := by field_simp [hc.ne']
      linarith
    have hgb : y ≤ g b := by
      have h1 : g 0 - c * 0 ≤ g b - c * b := hmono' hb0
      have h2 : (y - g 0) / c + 1 ≤ b := le_max_right _ _
      have h3 : c * ((y - g 0) / c + 1) ≤ c * b := mul_le_mul_of_nonneg_left h2 hc.le
      have h4 : c * ((y - g 0) / c + 1) = y - g 0 + c := by field_simp [hc.ne']
      linarith
    obtain ⟨x, _, rfl⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hga, hgb⟩
    exact ⟨x, rfl⟩
  exact ⟨hmono, hsurj⟩

lemma contDiff_real_symm {g : ℝ ≃ ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ x, deriv g x ≠ 0) :
    ContDiff ℝ ∞ g.symm := by
  apply contDiff_symm_of_equiv_cle g hg
  intro x
  have h1 : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv g x) (hd x)), ?_⟩
  have hclm : ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv g x) (hd x)) : ℝ ≃L[ℝ] ℝ) :
      ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g x) := by
    ext
    simp
  rw [hclm]
  exact h1.hasFDerivAt

/-! ### Part 3: Smooth radial diffeomorphisms on `E n` -/

lemma contDiff_radial_scale {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c δ : ℝ} (hδ : 0 < δ)
    (hlin : ∀ s, 0 ≤ s → s ≤ δ → g s = c * s) :
    ContDiff ℝ ∞ (fun u : ℝ => if u ≤ 0 then c else g (Real.sqrt u) / Real.sqrt u) := by
  set ψ : ℝ → ℝ := fun u => if u ≤ 0 then c else g (Real.sqrt u) / Real.sqrt u
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u < δ ^ 2
  · have hev : ψ =ᶠ[𝓝 u] fun _ => c := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      change (if t ≤ 0 then c else g (Real.sqrt t) / Real.sqrt t) = c
      split_ifs with hle
      · rfl
      · push Not at hle
        have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr hle
        have hsq_le : Real.sqrt t ≤ δ := by
          rw [Real.sqrt_le_left hδ.le]
          exact ht.le
        rw [hlin (Real.sqrt t) hsq_pos.le hsq_le]
        field_simp [hsq_pos.ne']
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (sq_pos_of_pos hδ) hu
    have hev : ψ =ᶠ[𝓝 u] fun t => g (Real.sqrt t) / Real.sqrt t := by
      filter_upwards [Ioi_mem_nhds hu_pos] with t ht
      change (if t ≤ 0 then c else g (Real.sqrt t) / Real.sqrt t) = g (Real.sqrt t) / Real.sqrt t
      rw [if_neg (not_le.mpr ht)]
    have hsqrt : ContDiffAt ℝ ∞ Real.sqrt u := Real.contDiffAt_sqrt hu_pos.ne'
    have hnum : ContDiffAt ℝ ∞ (fun t => g (Real.sqrt t)) u := hg.contDiffAt.comp u hsqrt
    have hdiv : ContDiffAt ℝ ∞ (fun t => g (Real.sqrt t) / Real.sqrt t) u :=
      hnum.div hsqrt (Real.sqrt_pos.mpr hu_pos).ne'
    exact hdiv.congr_of_eventuallyEq hev

/-- Build a smooth radial diffeomorphism `F : E n ≃ E n` with `‖F x‖ = g ‖x‖` from a 1D smooth
diffeomorphism `g : ℝ ≃ ℝ` that is linear `g s = c * s` near `0`. -/
noncomputable def radialDiffeo {n : ℕ} (g : ℝ ≃ ℝ) (hg : ContDiff ℝ ∞ g)
    (hgd : ∀ s, deriv g s ≠ 0) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hlin : ∀ s, 0 ≤ s → s ≤ δ → g s = c * s)
    (hpos : ∀ s, 0 < s → 0 < g s) (hzero : g 0 = 0) :
    { F : E n ≃ E n //
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ x, ‖F x‖ = g ‖x‖) ∧
      (∀ x, g ‖x‖ = ‖x‖ → F x = x) } := by
  let ψ : ℝ → ℝ := fun u => if u ≤ 0 then c else g (Real.sqrt u) / Real.sqrt u
  let ψinv : ℝ → ℝ := fun u => if u ≤ 0 then c⁻¹ else g.symm (Real.sqrt u) / Real.sqrt u
  let fwd : E n → E n := fun x => ψ (‖x‖ ^ 2) • x
  let bwd : E n → E n := fun y => ψinv (‖y‖ ^ 2) • y
  have hnorm_fwd : ∀ x : E n, ‖fwd x‖ = g ‖x‖ := by
    intro x
    change ‖ψ (‖x‖ ^ 2) • x‖ = g ‖x‖
    by_cases hx : x = 0
    · subst hx; simp [hzero]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      have hψ : ψ (‖x‖ ^ 2) = g ‖x‖ / ‖x‖ := by
        simp only [ψ, if_neg (not_le.mpr hsq), Real.sqrt_sq hnx.le]
      rw [hψ, norm_smul, Real.norm_of_nonneg (div_nonneg (hpos ‖x‖ hnx).le hnx.le)]
      field_simp [hnx.ne']
  have hginv_pos : ∀ t, 0 < t → 0 < g.symm t := by
    intro t ht
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hlt
    · have : t = g 0 := by rw [← h0, g.apply_symm_apply]
      rw [hzero] at this; linarith
    · -- Wait: g must preserve sign! Let's check g s > 0 for s > 0 and g 0 = 0, plus StrictMono?
      -- Actually let's derive StrictMono from hgd (since deriv g ≠ 0 and g(δ) = c*δ > 0 = g 0)!
      have hderiv_cont : Continuous (deriv g) :=
        (hg.continuous_deriv (by simp))
      have hderiv_pos : ∀ s, 0 < deriv g s := by
        -- deriv g (δ/2) = c > 0
        have hδ2 : deriv g (δ / 2) = c := by
          have hev : g =ᶠ[𝓝 (δ / 2)] fun s => c * s := by
            filter_upwards [Ioo_mem_nhds (by linarith : (0 : ℝ) < δ / 2) (by linarith : δ / 2 < δ)]
              with s hs
            exact hlin s hs.1.le hs.2.le
          rw [hev.deriv_eq]
          simp
        intro s
        by_contra hns
        push Not at hns
        have hneg : deriv g s < 0 := lt_of_le_of_ne hns (hgd s)
        rcases le_total s (δ / 2) with hle' | hle'
        · obtain ⟨z, _, hz⟩ := intermediate_value_Icc hle' hderiv_cont.continuousOn
            ⟨hneg.le, by rw [hδ2]; exact hc.le⟩
          exact hgd z hz
        · obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hle' hderiv_cont.continuousOn
            ⟨hneg.le, by rw [hδ2]; exact hc.le⟩
          exact hgd z hz
      have hmono : StrictMono g := strictMono_of_deriv_pos hderiv_pos
      have : g (g.symm t) < g 0 := hmono hlt
      rw [g.apply_symm_apply, hzero] at this
      linarith
  have hginv_zero : g.symm 0 = 0 := by
    apply g.injective; rw [g.apply_symm_apply, hzero]
  have hginv_lin : ∀ t, 0 ≤ t → t ≤ c * δ → g.symm t = c⁻¹ * t := by
    intro t ht0 ht1
    apply g.injective
    rw [g.apply_symm_apply]
    have hs0 : 0 ≤ c⁻¹ * t := mul_nonneg (inv_nonneg.mpr hc.le) ht0
    have hs1 : c⁻¹ * t ≤ δ := by
      rw [inv_mul_le_iff₀ hc]; exact ht1
    rw [hlin (c⁻¹ * t) hs0 hs1]
    field_simp [hc.ne']
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    change ψinv (‖fwd x‖ ^ 2) • (ψ (‖x‖ ^ 2) • x) = x
    by_cases hx : x = 0
    · subst hx; simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      have hgnx : 0 < g ‖x‖ := hpos ‖x‖ hnx
      have hgsq : 0 < g ‖x‖ ^ 2 := sq_pos_of_pos hgnx
      rw [hnorm_fwd x]
      have hψ : ψ (‖x‖ ^ 2) = g ‖x‖ / ‖x‖ := by
        simp only [ψ, if_neg (not_le.mpr hsq), Real.sqrt_sq hnx.le]
      have hψinv : ψinv (g ‖x‖ ^ 2) = ‖x‖ / g ‖x‖ := by
        simp only [ψinv, if_neg (not_le.mpr hgsq), Real.sqrt_sq hgnx.le, g.symm_apply_apply]
      rw [hψ, hψinv, smul_smul]
      have hmul : (‖x‖ / g ‖x‖) * (g ‖x‖ / ‖x‖) = 1 := by field_simp [hnx.ne', hgnx.ne']
      rw [hmul, one_smul]
  have hright : Function.RightInverse bwd fwd := by
    intro y
    change ψ (‖bwd y‖ ^ 2) • (ψinv (‖y‖ ^ 2) • y) = y
    by_cases hy : y = 0
    · subst hy; simp
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hsq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hny
      have hginvy : 0 < g.symm ‖y‖ := hginv_pos ‖y‖ hny
      have hψinv : ψinv (‖y‖ ^ 2) = g.symm ‖y‖ / ‖y‖ := by
        simp only [ψinv, if_neg (not_le.mpr hsq), Real.sqrt_sq hny.le]
      have hnbwd : ‖bwd y‖ = g.symm ‖y‖ := by
        change ‖ψinv (‖y‖ ^ 2) • y‖ = g.symm ‖y‖
        rw [hψinv, norm_smul, Real.norm_of_nonneg (div_nonneg hginvy.le hny.le)]
        field_simp [hny.ne']
      have hgsq : 0 < g.symm ‖y‖ ^ 2 := sq_pos_of_pos hginvy
      rw [hnbwd]
      have hψ : ψ (g.symm ‖y‖ ^ 2) = ‖y‖ / g.symm ‖y‖ := by
        simp only [ψ, if_neg (not_le.mpr hgsq), Real.sqrt_sq hginvy.le, g.apply_symm_apply]
      rw [hψ, hψinv, smul_smul]
      have hmul : (‖y‖ / g.symm ‖y‖) * (g.symm ‖y‖ / ‖y‖) = 1 := by
        field_simp [hny.ne', hginvy.ne']
      rw [hmul, one_smul]
  let F : E n ≃ E n := ⟨fwd, bwd, hleft, hright⟩
  have hnsq : ContDiff ℝ ∞ (fun x : E n => ‖x‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_radial_scale hg hδ hlin
  have hgsymm_cd : ContDiff ℝ ∞ g.symm := contDiff_real_symm hg hgd
  have hψinv_cd : ContDiff ℝ ∞ ψinv :=
    contDiff_radial_scale hgsymm_cd (mul_pos hc hδ) hginv_lin
  have hF_cd : ContDiff ℝ ∞ F := (hψ_cd.comp hnsq).smul contDiff_id
  have hFinv_cd : ContDiff ℝ ∞ F.symm := (hψinv_cd.comp hnsq).smul contDiff_id
  have hfix : ∀ x, g ‖x‖ = ‖x‖ → F x = x := by
    intro x hgx
    change ψ (‖x‖ ^ 2) • x = x
    by_cases hx : x = 0
    · subst hx; simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      have hψ : ψ (‖x‖ ^ 2) = 1 := by
        simp only [ψ, if_neg (not_le.mpr hsq), Real.sqrt_sq hnx.le, hgx, div_self hnx.ne']
      rw [hψ, one_smul]
  exact ⟨F, hF_cd, hFinv_cd, hnorm_fwd, hfix⟩

/-! ### Part 4: `shrinkBallDiffeo` and `expandDiffeo` -/

/-- Smooth diffeomorphism `Φ : E n ≃ E n` fixing `closedBall 0 r` and mapping `ball 0 1`
onto `ball 0 r'`, for `0 < r < r' < 1`. -/
lemma exists_shrinkBallDiffeo {n : ℕ} {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') (hr' : r' < 1) :
    ∃ Φ : E n ≃ E n,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ x, ‖x‖ ≤ r → Φ x = x) ∧
      (∀ x, ‖Φ x‖ < r' ↔ ‖x‖ < 1) ∧
      (∀ x, ‖Φ x‖ ≤ ‖x‖) := by
  let m : ℝ := (r + r') / 2
  have hrm : r < m := by dsimp only [m]; linarith
  have hmr' : m < r' := by dsimp only [m]; linarith
  have hm1 : m < 1 := by dsimp only [m]; linarith
  let b : ℝ → ℝ := fun t => Real.smoothTransition ((t - r) / (m - r))
  have hb_cd : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (m - r))
  have hb_cont : Continuous b := hb_cd.continuous
  have hb_nonneg : ∀ t, 0 ≤ b t := fun t => Real.smoothTransition.nonneg _
  have hb_le_one : ∀ t, b t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hb_zero : ∀ t ≤ r, b t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hb_one : ∀ t ≥ m, b t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  let I : ℝ := ∫ t in r..1, b t
  have hI_ge : 1 - m ≤ I := by
    have hsplit : I = (∫ t in r..m, b t) + (∫ t in m..1, b t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hb_cont.intervalIntegrable r m) (hb_cont.intervalIntegrable m 1)).symm
    have h1 : 0 ≤ ∫ t in r..m, b t :=
      intervalIntegral.integral_nonneg hrm.le fun t _ => hb_nonneg t
    have h2 : ∫ t in m..1, b t = 1 - m := by
      have heq : EqOn b (fun _ => (1 : ℝ)) (uIcc m 1) := by
        intro t ht
        rw [uIcc_of_le hm1.le] at ht
        exact hb_one t ht.1
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  have hI_pos : 0 < I := by linarith
  let c : ℝ := (1 - r') / I
  have hc_pos : 0 < c := div_pos (by linarith) hI_pos
  have hc_lt_one : c < 1 := by
    rw [div_lt_one hI_pos]; linarith
  let gfun : ℝ → ℝ := fun s => s - c * ∫ t in r..s, b t
  have hderiv : ∀ s, HasDerivAt gfun (1 - c * b s) s := by
    intro s
    have h1 : HasDerivAt (fun u => ∫ t in r..u, b t) (b s) s :=
      intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable r s)
        (hb_cont.stronglyMeasurableAtFilter _ _) hb_cont.continuousAt
    exact (hasDerivAt_id s).sub (h1.const_mul c)
  have hderiv_eq : deriv gfun = fun s => 1 - c * b s := by
    ext s; exact (hderiv s).deriv
  have hderiv_ge : ∀ s, (1 - c) ≤ deriv gfun s := by
    intro s; rw [hderiv_eq]
    have : c * b s ≤ c * 1 := mul_le_mul_of_nonneg_left (hb_le_one s) hc_pos.le
    linarith
  have hg_cd : ContDiff ℝ ∞ gfun := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hderiv s).differentiableAt, ?_⟩
    rw [hderiv_eq]
    exact contDiff_const.sub (contDiff_const.mul hb_cd)
  have ⟨hmono, hsurj⟩ := strictMono_and_surjective_of_deriv_ge (by linarith : 0 < 1 - c)
    (fun s => by rw [hderiv_eq]; exact hderiv s) hderiv_ge
  let g : ℝ ≃ ℝ := Equiv.ofBijective gfun ⟨hmono.injective, hsurj⟩
  have hg_le_r : ∀ s ≤ r, g s = s := by
    intro s hs
    change s - c * ∫ t in r..s, b t = s
    have hint : ∫ t in r..s, b t = 0 := by
      have heq : EqOn b (fun _ => (0 : ℝ)) (uIcc r s) := by
        intro t ht
        rw [uIcc_of_ge hs] at ht
        exact hb_zero t ht.2
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    rw [hint, mul_zero, sub_zero]
  have hg_one : g 1 = r' := by
    change 1 - c * I = r'
    have : c * I = 1 - r' := div_mul_cancel₀ (1 - r') hI_pos.ne'
    linarith
  have hg_zero : g 0 = 0 := hg_le_r 0 hr.le
  have hg_pos : ∀ s, 0 < s → 0 < g s := fun s hs => by rw [← hg_zero]; exact hmono hs
  have hg_dne : ∀ s, deriv g s ≠ 0 := fun s => by
    change deriv gfun s ≠ 0
    have := hderiv_ge s; linarith
  have hg_le_id : ∀ s ≥ 0, g s ≤ s := by
    intro s hs
    by_cases hsr : s ≤ r
    · rw [hg_le_r s hsr]
    · push Not at hsr
      change s - c * ∫ t in r..s, b t ≤ s
      have hint : 0 ≤ ∫ t in r..s, b t :=
        intervalIntegral.integral_nonneg hsr.le fun t _ => hb_nonneg t
      have : 0 ≤ c * ∫ t in r..s, b t := mul_nonneg hc_pos.le hint
      linarith
  obtain ⟨Φ, hΦ_cd, hΦinv_cd, hnorm, hfix⟩ := radialDiffeo (n := n) g hg_cd hg_dne
    one_pos hr (fun s _ hs => by rw [hg_le_r s hs, one_mul]) hg_pos hg_zero
  refine ⟨Φ, hΦ_cd, hΦinv_cd, ?_, ?_, ?_⟩
  · intro x hx
    exact hfix x (hg_le_r ‖x‖ hx)
  · intro x
    rw [hnorm x, ← hg_one]
    exact hmono.lt_iff_lt
  · intro x
    rw [hnorm x]
    exact hg_le_id ‖x‖ (norm_nonneg x)

/-- Smooth diffeomorphism `Φ : E n ≃ E n` fixing `{x | R ≤ ‖x‖}` and sending `ball 0 ε`
over `closedBall 0 s`, for `0 < ε < s < R`. -/
lemma exists_expandDiffeo {n : ℕ} {ε s R : ℝ} (hε : 0 < ε) (hεs : ε < s) (hsR : s < R) :
    ∃ Φ : E n ≃ E n,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ x, R ≤ ‖x‖ → Φ x = x) ∧
      closedBall (0 : E n) s ⊆ Φ '' ball (0 : E n) ε := by
  have hs : 0 < s := hε.trans hεs
  let α : ℝ := (ε / 2) / s
  have hα_pos : 0 < α := div_pos (by linarith) hs
  have hα_lt_one : α < 1 := by rw [div_lt_one hs]; linarith
  have hαs : α * s = ε / 2 := div_mul_cancel₀ (ε / 2) hs.ne'
  let u1 : ℝ → ℝ := fun t => α + (1 - α) * Real.smoothTransition ((t - s) / (R - s))
  have hu1_cd : ContDiff ℝ ∞ u1 :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (R - s))))
  have hu1_cont : Continuous u1 := hu1_cd.continuous
  have hu1_ge : ∀ t, α ≤ u1 t := fun t => by
    have : 0 ≤ (1 - α) * Real.smoothTransition ((t - s) / (R - s)) :=
      mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
    linarith
  have hu1_le : ∀ t, u1 t ≤ 1 := fun t => by
    have : (1 - α) * Real.smoothTransition ((t - s) / (R - s)) ≤ (1 - α) * 1 :=
      mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by linarith)
    linarith
  have hu1_left : ∀ t ≤ s, u1 t = α := fun t ht => by
    change α + (1 - α) * Real.smoothTransition ((t - s) / (R - s)) = α
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring
  have hu1_right : ∀ t ≥ R, u1 t = 1 := fun t ht => by
    change α + (1 - α) * Real.smoothTransition ((t - s) / (R - s)) = 1
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)]
    ring
  let J1 : ℝ := ∫ t in s..R, u1 t
  have hJ1_le : J1 ≤ R - s := by
    have h1 : ∫ t in s..R, u1 t ≤ ∫ t in s..R, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hsR.le (hu1_cont.intervalIntegrable s R)
        intervalIntegrable_const (fun t _ => hu1_le t)
    simpa using h1
  let D : ℝ := (R - α * s) - J1
  have hD_pos : 0 < D := by
    have : α * s < s := by linarith
    linarith
  let d : ℝ := (R - s) / 3
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  let B : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - s) / d) * Real.smoothTransition ((R - t) / d)
  have hB_cd : ContDiff ℝ ∞ B :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const d))
  have hB_cont : Continuous B := hB_cd.continuous
  have hB_nonneg : ∀ t, 0 ≤ B t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hB_left : ∀ t ≤ s, B t = 0 := fun t ht => by
    change Real.smoothTransition ((t - s) / d) * _ = 0
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le),
      zero_mul]
  have hB_right : ∀ t ≥ R, B t = 0 := fun t ht => by
    change Real.smoothTransition ((t - s) / d) * Real.smoothTransition ((R - t) / d) = 0
    have h0 : Real.smoothTransition ((R - t) / d) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le)
    rw [h0, mul_zero]
  have hB_mid : ∀ t, s + d ≤ t → t ≤ R - d → B t = 1 := fun t ht1 ht2 => by
    change Real.smoothTransition ((t - s) / d) * Real.smoothTransition ((R - t) / d) = 1
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hd_pos]; linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hd_pos]; linarith), mul_one]
  let JB : ℝ := ∫ t in s..R, B t
  have hJB_ge : d ≤ JB := by
    have hs1 : s ≤ s + d := by linarith
    have hs2 : s + d ≤ R - d := by dsimp [d]; linarith
    have hs3 : R - d ≤ R := by linarith
    have hsplit1 : JB = (∫ t in s..(s + d), B t) + (∫ t in (s + d)..R, B t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hB_cont.intervalIntegrable _ _) (hB_cont.intervalIntegrable _ _)).symm
    have hsplit2 : (∫ t in (s + d)..R, B t) =
        (∫ t in (s + d)..(R - d), B t) + (∫ t in (R - d)..R, B t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hB_cont.intervalIntegrable _ _) (hB_cont.intervalIntegrable _ _)).symm
    have h1 : 0 ≤ ∫ t in s..(s + d), B t :=
      intervalIntegral.integral_nonneg hs1 fun t _ => hB_nonneg t
    have h3 : 0 ≤ ∫ t in (R - d)..R, B t :=
      intervalIntegral.integral_nonneg hs3 fun t _ => hB_nonneg t
    have h2 : ∫ t in (s + d)..(R - d), B t = d := by
      have heq : EqOn B (fun _ => (1 : ℝ)) (uIcc (s + d) (R - d)) := by
        intro t ht
        rw [uIcc_of_le hs2] at ht
        exact hB_mid t ht.1 ht.2
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      dsimp [d]; ring
    linarith
  have hJB_pos : 0 < JB := hd_pos.trans_le hJB_ge
  let p : ℝ → ℝ := fun t => u1 t + (D / JB) * B t
  have hp_cd : ContDiff ℝ ∞ p := hu1_cd.add (contDiff_const.mul hB_cd)
  have hp_cont : Continuous p := hp_cd.continuous
  have hp_ge : ∀ t, α ≤ p t := fun t => by
    have : 0 ≤ (D / JB) * B t := mul_nonneg (div_pos hD_pos hJB_pos).le (hB_nonneg t)
    linarith [hu1_ge t]
  have hp_left : ∀ t ≤ s, p t = α := fun t ht => by
    change u1 t + (D / JB) * B t = α
    rw [hu1_left t ht, hB_left t ht, mul_zero, add_zero]
  have hp_right : ∀ t ≥ R, p t = 1 := fun t ht => by
    change u1 t + (D / JB) * B t = 1
    rw [hu1_right t ht, hB_right t ht, mul_zero, add_zero]
  have hp_int : ∫ t in s..R, p t = R - α * s := by
    have h1 : ∫ t in s..R, p t = (∫ t in s..R, u1 t) + (D / JB) * (∫ t in s..R, B t) := by
      change ∫ t in s..R, (u1 t + (D / JB) * B t) = _
      have hmul_int : IntervalIntegrable (fun t => (D / JB) * B t) MeasureTheory.volume s R :=
        (hB_cont.intervalIntegrable s R).const_mul (D / JB)
      rw [intervalIntegral.integral_add (hu1_cont.intervalIntegrable s R) hmul_int,
        intervalIntegral.integral_const_mul]
    rw [h1]
    change J1 + (D / JB) * JB = R - α * s
    rw [div_mul_cancel₀ D hJB_pos.ne']
    dsimp [D]; ring
  let hfun : ℝ → ℝ := fun t => α * s + ∫ τ in s..t, p τ
  have hderiv : ∀ t, HasDerivAt hfun (p t) t := fun t => by
    have h1 : HasDerivAt (fun u => ∫ τ in s..u, p τ) (p t) t :=
      intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable s t)
        (hp_cont.stronglyMeasurableAtFilter _ _) hp_cont.continuousAt
    exact h1.const_add (α * s)
  have hderiv_eq : deriv hfun = p := by ext t; exact (hderiv t).deriv
  have hh_cd : ContDiff ℝ ∞ hfun := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
    rw [hderiv_eq]; exact hp_cd
  obtain ⟨hmono, hsurj⟩ := strictMono_and_surjective_of_deriv_ge (g := hfun) hα_pos
    (fun t => by rw [hderiv_eq]; exact hderiv t) (fun t => by rw [hderiv_eq]; exact hp_ge t)
  let h : ℝ ≃ ℝ := Equiv.ofBijective hfun ⟨hmono.injective, hsurj⟩
  have hh_left : ∀ t ≤ s, h t = α * t := by
    intro t ht
    change α * s + ∫ τ in s..t, p τ = α * t
    have heq : EqOn p (fun _ => α) (uIcc s t) := by
      intro τ hτ
      rw [uIcc_of_ge ht] at hτ
      exact hp_left τ hτ.2
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hh_right : ∀ t ≥ R, h t = t := by
    intro t ht
    change α * s + ∫ τ in s..t, p τ = t
    have hsplit : (∫ τ in s..t, p τ) = (∫ τ in s..R, p τ) + (∫ τ in R..t, p τ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable _ _) (hp_cont.intervalIntegrable _ _)).symm
    have heq : EqOn p (fun _ => (1 : ℝ)) (uIcc R t) := by
      intro τ hτ
      rw [uIcc_of_le ht] at hτ
      exact hp_right τ hτ.1
    rw [hsplit, hp_int, intervalIntegral.integral_congr heq, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    ring
  have hh_zero : h 0 = 0 := by rw [hh_left 0 hs.le, mul_zero]
  have hh_pos : ∀ t, 0 < t → 0 < h t := fun t ht => by rw [← hh_zero]; exact hmono ht
  have hh_dne : ∀ t, deriv h t ≠ 0 := fun t => by
    change deriv hfun t ≠ 0
    have := hp_ge t; rw [← hderiv_eq] at this; linarith
  obtain ⟨Ψ, hΨ_cd, hΨinv_cd, hnormΨ, hfixΨ⟩ := radialDiffeo (n := n) h hh_cd hh_dne
    hα_pos hs (fun t _ ht => hh_left t ht) hh_pos hh_zero
  -- Set Φ = Ψ.symm!
  refine ⟨Ψ.symm, hΨinv_cd, hΨ_cd, ?_, ?_⟩
  · intro x hx
    apply Ψ.injective
    rw [Ψ.apply_symm_apply, hfixΨ x (hh_right ‖x‖ hx)]
  · intro y hy
    rw [mem_closedBall_zero_iff] at hy
    refine ⟨Ψ y, ?_, Ψ.symm_apply_apply y⟩
    rw [mem_ball_zero_iff, hnormΨ y]
    have hle : h ‖y‖ ≤ h s := hmono.monotone hy
    rw [hh_left s le_rfl, hαs] at hle
    linarith

/-! ### Part 5: Compactly supported translation diffeomorphism on `E n` -/

/-- For `0 < r < R`, a small smooth translation `x ↦ x + ρ(‖x‖²) • v` is a global `C^∞`
diffeomorphism fixing `{x | R ≤ ‖x‖}` and translating `closedBall 0 r` by `v`. -/
lemma exists_small_translateDiffeo {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ δ > 0, ∀ v : E n, ‖v‖ < δ →
      ∃ Φ : E n ≃ E n,
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        (∀ x, R ≤ ‖x‖ → Φ x = x) ∧
        (∀ x, ‖x‖ ≤ r → Φ x = x + v) := by
  let ρ : E n → ℝ := fun x => Real.smoothTransition ((R ^ 2 - ‖x‖ ^ 2) / (R ^ 2 - r ^ 2))
  have hden : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const (R ^ 2 - r ^ 2))
  have hρ_one : ∀ x : E n, ‖x‖ ≤ r → ρ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hden]; nlinarith [norm_nonneg x])
  have hρ_zero : ∀ x : E n, R ≤ ‖x‖ → ρ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [norm_nonneg x]) hden.le)
  have hfd_cont : Continuous (fderiv ℝ ρ) := hρ_cd.continuous_fderiv (by simp)
  have hfd_zero : ∀ x : E n, R < ‖x‖ → fderiv ℝ ρ x = 0 := by
    intro x hx
    have hev : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {y : E n | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hρ_zero y hy.le
    rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfd_bound : ∀ x : E n, ‖fderiv ℝ ρ x‖ ≤ M := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · exact (hM0 x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
    · push Not at hx
      rw [hfd_zero x hx, norm_zero]
      exact hM_pos.le
  have hρ_lip : LipschitzWith (Real.toNNReal M) ρ :=
    lipschitzWith_of_nnnorm_fderiv_le (hρ_cd.differentiable (by simp)) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal M hM_pos.le]
      exact hfd_bound x
  refine ⟨1 / (2 * M), by positivity, ?_⟩
  intro v hv
  let fwd : E n → E n := fun x => x + ρ x • v
  have hfwd_cd : ContDiff ℝ ∞ fwd := contDiff_id.add (hρ_cd.smul contDiff_const)
  have hcontr : ∀ y : E n, ContractingWith (1 / 2 : NNReal) (fun x => y - ρ x • v) := by
    intro y
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x1 x2
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (y - ρ x1 • v) - (y - ρ x2 • v) = (ρ x2 - ρ x1) • v := by
      rw [sub_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have h1 : |ρ x2 - ρ x1| ≤ M * ‖x1 - x2‖ := by
      have := hρ_lip.dist_le_mul x2 x1
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev, Real.coe_toNNReal M hM_pos.le] at this
      exact this
    have h2 : M * ‖v‖ ≤ 1 / 2 := by
      have hlt : M * ‖v‖ < M * (1 / (2 * M)) := mul_lt_mul_of_pos_left hv hM_pos
      have heq : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
      linarith
    calc |ρ x2 - ρ x1| * ‖v‖
        ≤ (M * ‖x1 - x2‖) * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
      _ = (M * ‖v‖) * ‖x1 - x2‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x1 - x2‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ↑(1 / 2 : NNReal) * ‖x1 - x2‖ := by norm_num
  have hbij : Function.Bijective fwd := by
    constructor
    · intro x1 x2 h
      have hfix1 : (fun x => fwd x1 - ρ x • v) x1 = x1 := by dsimp [fwd]; abel
      have hfix2 : (fun x => fwd x1 - ρ x • v) x2 = x2 := by rw [h]; dsimp [fwd]; abel
      exact ((hcontr (fwd x1)).fixedPoint_unique hfix1).trans
        ((hcontr (fwd x1)).fixedPoint_unique hfix2).symm
    · intro y
      let x := (hcontr y).fixedPoint (fun x => y - ρ x • v)
      have hfix : y - ρ x • v = x := (hcontr y).fixedPoint_isFixedPt
      refine ⟨x, ?_⟩
      change x + ρ x • v = y
      calc x + ρ x • v = (y - ρ x • v) + ρ x • v := by rw [hfix]
        _ = y := sub_add_cancel y _
  let Φ : E n ≃ E n := Equiv.ofBijective fwd hbij
  have hΦ_inv_cd : ContDiff ℝ ∞ Φ.symm := by
    apply contDiff_symm_of_equiv_cle Φ hfwd_cd
    intro x
    have hfd_ρ : HasFDerivAt ρ (fderiv ℝ ρ x) x :=
      (hρ_cd.differentiable (by simp) x).hasFDerivAt
    let L : E n →L[ℝ] E n := ContinuousLinearMap.id ℝ (E n) + (fderiv ℝ ρ x).smulRight v
    have hL : HasFDerivAt fwd L x := (hasFDerivAt_id x).add (hfd_ρ.smul_const v)
    have hLinj : Function.Injective L.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      have hw' : w + (fderiv ℝ ρ x w) • v = 0 := by simpa [L] using hw
      have hnorm_eq : ‖w‖ = |fderiv ℝ ρ x w| * ‖v‖ := by
        have hw_neg : w = -(fderiv ℝ ρ x w • v) := eq_neg_of_add_eq_zero_left hw'
        calc ‖w‖ = ‖-(fderiv ℝ ρ x w • v)‖ := congrArg norm hw_neg
          _ = |fderiv ℝ ρ x w| * ‖v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
      have hle1 : |fderiv ℝ ρ x w| ≤ M * ‖w‖ := by
        calc |fderiv ℝ ρ x w| = ‖fderiv ℝ ρ x w‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ ρ x‖ * ‖w‖ := (fderiv ℝ ρ x).le_opNorm w
          _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hfd_bound x) (norm_nonneg w)
      have hle2 : M * ‖v‖ ≤ 1 / 2 := by
        have hlt : M * ‖v‖ < M * (1 / (2 * M)) := mul_lt_mul_of_pos_left hv hM_pos
        have heq : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
        linarith
      have hle3 : ‖w‖ ≤ (1 / 2) * ‖w‖ := by
        calc ‖w‖ = |fderiv ℝ ρ x w| * ‖v‖ := hnorm_eq
          _ ≤ (M * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg v)
          _ = (M * ‖v‖) * ‖w‖ := by ring
          _ ≤ (1 / 2) * ‖w‖ := mul_le_mul_of_nonneg_right hle2 (norm_nonneg w)
      have : ‖w‖ = 0 := by linarith [norm_nonneg w]
      exact norm_eq_zero.mp this
    let eLin : E n ≃ₗ[ℝ] E n := LinearEquiv.ofInjectiveEndo L.toLinearMap hLinj
    let eCLE : E n ≃L[ℝ] E n := eLin.toContinuousLinearEquiv
    refine ⟨eCLE, ?_⟩
    have hEq : (eCLE : E n →L[ℝ] E n) = L := by ext w; rfl
    rw [hEq]
    exact hL
  refine ⟨Φ, hfwd_cd, hΦ_inv_cd, ?_, ?_⟩
  · intro x hx
    change x + ρ x • v = x
    rw [hρ_zero x hx, zero_smul, add_zero]
  · intro x hx
    change x + ρ x • v = x + v
    rw [hρ_one x hx, one_smul]

/-- Smooth diffeomorphism `Φ : E n ≃ E n` fixing `{x | R ≤ ‖x‖}` and mapping `a` to `b`,
for any `a, b ∈ ball (0 : E n) R`. -/
lemma exists_translateDiffeo {n : ℕ} {R : ℝ} (hR : 0 < R) {a b : E n}
    (ha : a ∈ ball (0 : E n) R) (hb : b ∈ ball (0 : E n) R) :
    ∃ Φ : E n ≃ E n,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ x, R ≤ ‖x‖ → Φ x = x) ∧
      Φ a = b := by
  rw [mem_ball_zero_iff] at ha hb
  let r : ℝ := (max (max ‖a‖ ‖b‖) (R / 2) + R) / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    have : R / 2 ≤ max (max ‖a‖ ‖b‖) (R / 2) := le_max_right _ _
    linarith
  have hr_lt_R : r < R := by
    dsimp only [r]
    have : max (max ‖a‖ ‖b‖) (R / 2) < R := max_lt (max_lt ha hb) (by linarith)
    linarith
  have har : ‖a‖ ≤ r := by
    dsimp only [r]
    have h1 : ‖a‖ ≤ max (max ‖a‖ ‖b‖) (R / 2) := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : max (max ‖a‖ ‖b‖) (R / 2) < R := max_lt (max_lt ha hb) (by linarith)
    linarith
  have hbr : ‖b‖ ≤ r := by
    dsimp only [r]
    have h1 : ‖b‖ ≤ max (max ‖a‖ ‖b‖) (R / 2) := (le_max_right _ _).trans (le_max_left _ _)
    have h2 : max (max ‖a‖ ‖b‖) (R / 2) < R := max_lt (max_lt ha hb) (by linarith)
    linarith
  obtain ⟨δ, hδ, hstep⟩ := exists_small_translateDiffeo (n := n) hr_pos hr_lt_R
  obtain ⟨K, hK⟩ := exists_nat_gt (‖b - a‖ / δ)
  let N : ℕ := K + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos K)
  let v : E n := ((1 : ℝ) / N) • (b - a)
  have hv : ‖v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖b - a‖ / δ < N := hK.trans (by exact_mod_cast Nat.lt_succ_self K)
    rw [div_lt_iff₀ hδ] at h1
    rw [one_div, inv_mul_lt_iff₀ hN_pos]
    linarith
  obtain ⟨Ψ, hΨ_cd, hΨinv_cd, hΨ_fix, hΨ_trans⟩ := hstep v hv
  let Φ : E n ≃ E n := Ψ ^ N
  have hpow_cd : ∀ k : ℕ, ContDiff ℝ ∞ (Ψ ^ k : E n ≃ E n) ∧
      ContDiff ℝ ∞ ((Ψ ^ k : E n ≃ E n).symm) ∧
      (∀ x, R ≤ ‖x‖ → (Ψ ^ k : E n ≃ E n) x = x) := by
    intro k
    induction k with
    | zero =>
      refine ⟨contDiff_id, contDiff_id, fun _ _ => rfl⟩
    | succ k ih =>
      have hmul : ((Ψ ^ (k + 1) : E n ≃ E n) : E n → E n) = (Ψ : E n → E n) ∘ (Ψ ^ k : E n ≃ E n) := by
        ext x; rw [pow_succ']; rfl
      have hmul_symm : (((Ψ ^ (k + 1) : E n ≃ E n).symm) : E n → E n) =
          ((Ψ ^ k : E n ≃ E n).symm : E n → E n) ∘ (Ψ.symm : E n → E n) := by
        ext x; rw [pow_succ']; rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hmul]; exact hΨ_cd.comp ih.1
      · rw [hmul_symm]; exact ih.2.1.comp hΨinv_cd
      · intro x hx
        rw [pow_succ']
        change Ψ ((Ψ ^ k : E n ≃ E n) x) = x
        rw [ih.2.2 x hx, hΨ_fix x hx]
  have htrack : ∀ k : ℕ, k ≤ N →
      (Ψ ^ k : E n ≃ E n) a = a + (k : ℝ) • v := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      rw [pow_succ']
      change Ψ ((Ψ ^ k : E n ≃ E n) a) = a + ((k + 1 : ℕ) : ℝ) • v
      rw [ih hk']
      have hpt_norm : ‖a + (k : ℝ) • v‖ ≤ r := by
        let t : ℝ := (k : ℝ) / N
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := by
          rw [div_le_one hN_pos]
          exact_mod_cast hk'
        have hconv : a + (k : ℝ) • v = (1 - t) • a + t • b := by
          dsimp [v, t]
          rw [smul_smul, smul_sub, sub_smul, one_smul]
          have hcoeff : (k : ℝ) * (1 / (N : ℝ)) = (k : ℝ) / (N : ℝ) := by ring
          rw [hcoeff]
          abel
        rw [hconv]
        calc ‖(1 - t) • a + t • b‖
            ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
          _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ ≤ (1 - t) * r + t * r := by nlinarith
          _ = r := by ring
      rw [hΨ_trans _ hpt_norm]
      rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  have hΦa : Φ a = b := by
    rw [htrack N le_rfl]
    dsimp [v]
    rw [smul_smul, mul_one_div_cancel hN_pos.ne', one_smul, add_sub_cancel]
  exact ⟨Φ, (hpow_cd N).1, (hpow_cd N).2.1, (hpow_cd N).2.2, hΦa⟩



/-- Package of the three Euclidean diffeomorphism primitives proved in Block 1. -/
structure EuclidDiffeos (n : ℕ) : Prop where
  shrink : ∀ {r r' : ℝ}, 0 < r → r < r' → r' < 1 →
    ∃ Φ : E n ≃ E n,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ x, ‖x‖ ≤ r → Φ x = x) ∧
      (∀ x, ‖Φ x‖ < r' ↔ ‖x‖ < 1) ∧
      (∀ x, ‖Φ x‖ ≤ ‖x‖)
  expand : ∀ {ε s R : ℝ}, 0 < ε → ε < s → s < R →
    ∃ Φ : E n ≃ E n,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ x, R ≤ ‖x‖ → Φ x = x) ∧
      closedBall (0 : E n) s ⊆ Φ '' ball (0 : E n) ε
  translate : ∀ {R : ℝ}, 0 < R → ∀ {a b : E n}, a ∈ ball (0 : E n) R → b ∈ ball (0 : E n) R →
    ∃ Φ : E n ≃ E n,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ x, R ≤ ‖x‖ → Φ x = x) ∧
      Φ a = b

/-! ### Part 1: Smooth embeddings of the unit ball and manifold diffeomorphisms -/

/-- A smooth diffeomorphism of a smooth `E n`-manifold `M`. -/
structure SmoothDiffeo {n : ℕ} (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] where
  toEquiv : M ≃ M
  contMDiff_toFun : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ toEquiv
  contMDiff_invFun : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ toEquiv.symm

namespace SmoothDiffeo

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

def refl : SmoothDiffeo (n := n) M where
  toEquiv := Equiv.refl M
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

def symm (Φ : SmoothDiffeo (n := n) M) : SmoothDiffeo (n := n) M where
  toEquiv := Φ.toEquiv.symm
  contMDiff_toFun := Φ.contMDiff_invFun
  contMDiff_invFun := Φ.contMDiff_toFun

def trans (Φ Ψ : SmoothDiffeo (n := n) M) : SmoothDiffeo (n := n) M where
  toEquiv := Φ.toEquiv.trans Ψ.toEquiv
  contMDiff_toFun := Ψ.contMDiff_toFun.comp Φ.contMDiff_toFun
  contMDiff_invFun := Φ.contMDiff_invFun.comp Ψ.contMDiff_invFun

def toHomeomorph (Φ : SmoothDiffeo (n := n) M) : M ≃ₜ M where
  toEquiv := Φ.toEquiv
  continuous_toFun := Φ.contMDiff_toFun.continuous
  continuous_invFun := Φ.contMDiff_invFun.continuous

end SmoothDiffeo

/-- A smooth open chart on `M` with target `U ⊆ E n`. -/
structure SmoothChart {n : ℕ} (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] where
  toOPH : OpenPartialHomeomorph M (E n)
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ toOPH toOPH.source
  contMDiffOn_invFun : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ toOPH.symm toOPH.target

/-- A smooth open embedding of `ball (0 : E n) 1` into `M`. -/
structure SmoothBall {n : ℕ} (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] where
  toOPH : OpenPartialHomeomorph (E n) M
  source_eq : toOPH.source = ball (0 : E n) 1
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ toOPH toOPH.source
  contMDiffOn_invFun : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ toOPH.symm toOPH.target

/-- Post-compose a `SmoothBall` with a `SmoothDiffeo`. -/
def SmoothBall.postComp {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (Φ : SmoothDiffeo (n := n) M) (φ : SmoothBall (n := n) M) :
    SmoothBall (n := n) M where
  toOPH := φ.toOPH.transHomeomorph Φ.toHomeomorph
  source_eq := by simp [φ.source_eq]
  contMDiffOn_toFun := by
    intro x hx
    exact (Φ.contMDiff_toFun.contMDiffAt).comp_contMDiffWithinAt x (φ.contMDiffOn_toFun x hx)
  contMDiffOn_invFun := by
    intro y hy
    have hy' : Φ.toEquiv.symm y ∈ φ.toOPH.target := by
      simpa [SmoothDiffeo.toHomeomorph] using hy
    exact (φ.contMDiffOn_invFun _ hy').comp y (Φ.contMDiff_invFun.contMDiffAt.contMDiffWithinAt)
      (fun z hz => by simpa [SmoothDiffeo.toHomeomorph] using hz)

/-- Pre-compose a `SmoothBall` with a smooth diffeomorphism `S : E n ≃ E n` mapping
`ball 0 1` into `ball 0 1`. -/
def SmoothBall.preComp {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (φ : SmoothBall (n := n) M) (S : E n ≃ E n)
    (hS : ContDiff ℝ ∞ S) (hSinv : ContDiff ℝ ∞ S.symm)
    (hsub : S '' ball (0 : E n) 1 ⊆ ball (0 : E n) 1) :
    SmoothBall (n := n) M := by
  let hS_homeo : E n ≃ₜ E n := ⟨S, hS.continuous, hSinv.continuous⟩
  let e0 : OpenPartialHomeomorph (E n) (E n) :=
    hS_homeo.toOpenPartialHomeomorph.restrOpen (ball (0 : E n) 1) isOpen_ball
  let e : OpenPartialHomeomorph (E n) M := e0.trans φ.toOPH
  have hsrc : e.source = ball (0 : E n) 1 := by
    ext x
    simp only [e, e0, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.restrOpen_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter, mem_inter_iff, mem_preimage, φ.source_eq]
    constructor
    · intro h; exact h.1
    · intro hx; exact ⟨hx, hsub ⟨x, hx, rfl⟩⟩
  refine ⟨e, hsrc, ?_, ?_⟩
  · intro x hx
    rw [hsrc] at hx
    have hSx : S x ∈ φ.toOPH.source := by rw [φ.source_eq]; exact hsub ⟨x, hx, rfl⟩
    have h1 : ContMDiffWithinAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ φ.toOPH φ.toOPH.source (S x) :=
      φ.contMDiffOn_toFun (S x) hSx
    have h2 : ContMDiffWithinAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ S e.source x :=
      hS.contMDiff.contMDiffAt.contMDiffWithinAt
    exact h1.comp x h2 (fun z hz => by rw [hsrc] at hz; rw [φ.source_eq]; exact hsub ⟨z, hz, rfl⟩)
  · intro y hy
    have hy_t : y ∈ φ.toOPH.target := by
      have := OpenPartialHomeomorph.trans_target e0 φ.toOPH ▸ hy
      exact this.1
    have h1 : ContMDiffWithinAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ S.symm univ (φ.toOPH.symm y) :=
      hSinv.contMDiff.contMDiffAt.contMDiffWithinAt
    have h2 : ContMDiffWithinAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ φ.toOPH.symm e.target y :=
      (φ.contMDiffOn_invFun y hy_t).mono (by
        intro z hz
        have := OpenPartialHomeomorph.trans_target e0 φ.toOPH ▸ hz
        exact this.1)
    exact h1.comp y h2 (fun _ _ => mem_univ _)

/-! ### Part 2: Transfer compactly supported Euclidean diffeomorphisms to `M` -/

lemma transfer_chart_diffeo {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (ψ : SmoothChart (n := n) M) {c : E n} {R : ℝ} (_hR : 0 < R)
    (hball : closedBall c R ⊆ ψ.toOPH.target)
    (F : E n ≃ E n) (hF : ContDiff ℝ ∞ F) (hFinv : ContDiff ℝ ∞ F.symm)
    (hfix : ∀ x, R ≤ ‖x - c‖ → F x = x) :
    ∃ Φ : SmoothDiffeo (n := n) M,
      (∀ p ∈ ψ.toOPH.source, Φ.toEquiv p = ψ.toOPH.symm (F (ψ.toOPH p))) ∧
      (∀ p, p ∉ ψ.toOPH.symm '' ball c R → Φ.toEquiv p = p) := by
  have hfix_inv : ∀ y, R ≤ ‖y - c‖ → F.symm y = y := by
    intro y hy
    apply F.injective
    rw [F.apply_symm_apply, hfix y hy]
  have hF_ball : ∀ x ∈ ball c R, F x ∈ ball c R := by
    intro x hx
    by_contra hnot
    rw [Metric.mem_ball, dist_eq_norm] at hx hnot
    push Not at hnot
    have heq : x = F x := by
      have := hfix_inv (F x) hnot
      rwa [F.symm_apply_apply] at this
    have hnorm : ‖x - c‖ = ‖F x - c‖ := congrArg (fun z => ‖z - c‖) heq
    linarith
  have hFinv_ball : ∀ y ∈ ball c R, F.symm y ∈ ball c R := by
    intro y hy
    by_contra hnot
    rw [Metric.mem_ball, dist_eq_norm] at hy hnot
    push Not at hnot
    have heq : y = F.symm y := by
      have := hfix (F.symm y) hnot
      rwa [F.apply_symm_apply] at this
    have hnorm : ‖y - c‖ = ‖F.symm y - c‖ := congrArg (fun z => ‖z - c‖) heq
    linarith
  have hF_target : ∀ x ∈ ψ.toOPH.target, F x ∈ ψ.toOPH.target := by
    intro x hx
    by_cases hxb : x ∈ ball c R
    · exact hball (ball_subset_closedBall (hF_ball x hxb))
    · rw [Metric.mem_ball, dist_eq_norm] at hxb; push Not at hxb
      rw [hfix x hxb]; exact hx
  have hFinv_target : ∀ y ∈ ψ.toOPH.target, F.symm y ∈ ψ.toOPH.target := by
    intro y hy
    by_cases hyb : y ∈ ball c R
    · exact hball (ball_subset_closedBall (hFinv_ball y hyb))
    · rw [Metric.mem_ball, dist_eq_norm] at hyb; push Not at hyb
      rw [hfix_inv y hyb]; exact hy
  classical
  let fwd : M → M := fun p => if p ∈ ψ.toOPH.source then ψ.toOPH.symm (F (ψ.toOPH p)) else p
  let bwd : M → M := fun p => if p ∈ ψ.toOPH.source then ψ.toOPH.symm (F.symm (ψ.toOPH p)) else p
  have hleft : Function.LeftInverse bwd fwd := by
    intro p
    dsimp only [fwd, bwd]
    by_cases hp1 : p ∈ ψ.toOPH.source
    · rw [if_pos hp1]
      have hFt : F (ψ.toOPH p) ∈ ψ.toOPH.target := hF_target _ (ψ.toOPH.map_source hp1)
      rw [if_pos (ψ.toOPH.map_target hFt), ψ.toOPH.right_inv hFt, F.symm_apply_apply,
        ψ.toOPH.left_inv hp1]
    · rw [if_neg hp1, if_neg hp1]
  have hright : Function.RightInverse bwd fwd := by
    intro p
    dsimp only [fwd, bwd]
    by_cases hp1 : p ∈ ψ.toOPH.source
    · rw [if_pos hp1]
      have hFt : F.symm (ψ.toOPH p) ∈ ψ.toOPH.target := hFinv_target _ (ψ.toOPH.map_source hp1)
      rw [if_pos (ψ.toOPH.map_target hFt), ψ.toOPH.right_inv hFt, F.apply_symm_apply,
        ψ.toOPH.left_inv hp1]
    · rw [if_neg hp1, if_neg hp1]
  have hfix_fwd : ∀ p, p ∉ ψ.toOPH.symm '' ball c R → fwd p = p := by
    intro p hp
    dsimp only [fwd]
    split_ifs with hps
    · have hnotb : ψ.toOPH p ∉ ball c R := by
        intro hb
        exact hp ⟨ψ.toOPH p, hb, ψ.toOPH.left_inv hps⟩
      rw [Metric.mem_ball, dist_eq_norm] at hnotb; push Not at hnotb
      rw [hfix _ hnotb, ψ.toOPH.left_inv hps]
    · rfl
  have hfix_bwd : ∀ p, p ∉ ψ.toOPH.symm '' ball c R → bwd p = p := by
    intro p hp
    dsimp only [bwd]
    split_ifs with hps
    · have hnotb : ψ.toOPH p ∉ ball c R := by
        intro hb
        exact hp ⟨ψ.toOPH p, hb, ψ.toOPH.left_inv hps⟩
      rw [Metric.mem_ball, dist_eq_norm] at hnotb; push Not at hnotb
      rw [hfix_inv _ hnotb, ψ.toOPH.left_inv hps]
    · rfl
  have hK_closed : IsClosed (ψ.toOPH.symm '' closedBall c R) := by
    have hcomp : IsCompact (closedBall c R) := isCompact_closedBall c R
    have hcont : ContinuousOn ψ.toOPH.symm (closedBall c R) :=
      ψ.toOPH.continuousOn_invFun.mono hball
    exact (hcomp.image_of_continuousOn hcont).isClosed
  have hcd_aux : ∀ (G : E n ≃ E n) (g : M → M), ContDiff ℝ ∞ G →
      (∀ x ∈ ψ.toOPH.target, G x ∈ ψ.toOPH.target) →
      (∀ p ∈ ψ.toOPH.source, g p = ψ.toOPH.symm (G (ψ.toOPH p))) →
      (∀ p, p ∉ ψ.toOPH.symm '' ball c R → g p = p) →
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ g := by
    intro G g hG hGt hg_in hg_out p
    by_cases hp : p ∈ ψ.toOPH.source
    · have hev : g =ᶠ[𝓝 p] fun q => ψ.toOPH.symm (G (ψ.toOPH q)) := by
        filter_upwards [ψ.toOPH.open_source.mem_nhds hp] with q hq
        exact hg_in q hq
      have h1 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ ψ.toOPH p :=
        (ψ.contMDiffOn_toFun p hp).contMDiffAt (ψ.toOPH.open_source.mem_nhds hp)
      have h2 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ G (ψ.toOPH p) := hG.contMDiff.contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ ψ.toOPH.symm (G (ψ.toOPH p)) :=
        (ψ.contMDiffOn_invFun _ (hGt _ (ψ.toOPH.map_source hp))).contMDiffAt
          (ψ.toOPH.open_target.mem_nhds (hGt _ (ψ.toOPH.map_source hp)))
      exact (h3.comp p (h2.comp p h1)).congr_of_eventuallyEq hev
    · have hp_notK : p ∉ ψ.toOPH.symm '' closedBall c R := by
        rintro ⟨x, hx, rfl⟩
        exact hp (ψ.toOPH.map_target (hball hx))
      have hev : g =ᶠ[𝓝 p] id := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hp_notK] with q hq
        apply hg_out q
        intro hqb
        exact hq (image_mono ball_subset_closedBall hqb)
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let Φ : SmoothDiffeo (n := n) M :=
    { toEquiv := ⟨fwd, bwd, hleft, hright⟩
      contMDiff_toFun := hcd_aux F fwd hF hF_target (fun p hp => if_pos hp) hfix_fwd
      contMDiff_invFun := hcd_aux F.symm bwd hFinv hFinv_target (fun p hp => if_pos hp) hfix_bwd }
  refine ⟨Φ, fun p hp => if_pos hp, hfix_fwd⟩

lemma exists_manifold_translate {n : ℕ} (hd : EuclidDiffeos n) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (ψ : SmoothChart (n := n) M) {O : Set M} {c : E n} {R : ℝ} (hR : 0 < R)
    (hball : closedBall c R ⊆ ψ.toOPH.target) (hO : ψ.toOPH.symm '' ball c R ⊆ O)
    {p q : M} (hp : p ∈ ψ.toOPH.symm '' ball c R) (hq : q ∈ ψ.toOPH.symm '' ball c R) :
    ∃ Φ : SmoothDiffeo (n := n) M, (∀ x ∉ O, Φ.toEquiv x = x) ∧ Φ.toEquiv p = q := by
  rcases hp with ⟨a, ha, rfl⟩
  rcases hq with ⟨b, hb, rfl⟩
  have ha0 : a - c ∈ ball (0 : E n) R := by
    simpa [Metric.mem_ball, dist_eq_norm] using ha
  have hb0 : b - c ∈ ball (0 : E n) R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hb
  obtain ⟨F0, hF0, hF0inv, hF0fix, hF0ab⟩ := hd.translate hR ha0 hb0
  let T : E n ≃ E n := Equiv.addRight c
  let F : E n ≃ E n := (T.symm.trans F0).trans T
  have hT_cd : ContDiff ℝ ∞ (T : E n → E n) := contDiff_id.add contDiff_const
  have hTinv_cd : ContDiff ℝ ∞ (T.symm : E n → E n) := contDiff_id.sub contDiff_const
  have hF_cd : ContDiff ℝ ∞ F := hT_cd.comp (hF0.comp hTinv_cd)
  have hFinv_cd : ContDiff ℝ ∞ F.symm := hT_cd.comp (hF0inv.comp hTinv_cd)
  have hF_fix : ∀ x, R ≤ ‖x - c‖ → F x = x := by
    intro x hx
    change F0 (x - c) + c = x
    rw [hF0fix (x - c) hx, sub_add_cancel]
  obtain ⟨Φ, hΦ_in, hΦ_out⟩ := transfer_chart_diffeo ψ hR hball F hF_cd hFinv_cd hF_fix
  refine ⟨Φ, fun x hx => hΦ_out x (fun hx' => hx (hO hx')), ?_⟩
  have ha_t : a ∈ ψ.toOPH.target := hball (ball_subset_closedBall ha)
  rw [hΦ_in _ (ψ.toOPH.map_target ha_t), ψ.toOPH.right_inv ha_t]
  change ψ.toOPH.symm (F0 (a - c) + c) = ψ.toOPH.symm b
  rw [hF0ab, sub_add_cancel]

lemma exists_manifold_expand {n : ℕ} (hd : EuclidDiffeos n) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (ψ : SmoothChart (n := n) M) {O : Set M} {c : E n} {ε s R : ℝ}
    (hε : 0 < ε) (hεs : ε < s) (hsR : s < R)
    (hball : closedBall c R ⊆ ψ.toOPH.target) (hO : ψ.toOPH.symm '' ball c R ⊆ O) :
    ∃ Φ : SmoothDiffeo (n := n) M,
      (∀ x ∉ O, Φ.toEquiv x = x) ∧
      ψ.toOPH.symm '' closedBall c s ⊆ Φ.toEquiv '' (ψ.toOPH.symm '' ball c ε) := by
  have hR : 0 < R := (hε.trans hεs).trans hsR
  obtain ⟨F0, hF0, hF0inv, hF0fix, hF0exp⟩ := hd.expand hε hεs hsR
  let T : E n ≃ E n := Equiv.addRight c
  let F : E n ≃ E n := (T.symm.trans F0).trans T
  have hT_cd : ContDiff ℝ ∞ (T : E n → E n) := contDiff_id.add contDiff_const
  have hTinv_cd : ContDiff ℝ ∞ (T.symm : E n → E n) := contDiff_id.sub contDiff_const
  have hF_cd : ContDiff ℝ ∞ F := hT_cd.comp (hF0.comp hTinv_cd)
  have hFinv_cd : ContDiff ℝ ∞ F.symm := hT_cd.comp (hF0inv.comp hTinv_cd)
  have hF_fix : ∀ x, R ≤ ‖x - c‖ → F x = x := by
    intro x hx
    change F0 (x - c) + c = x
    rw [hF0fix (x - c) hx, sub_add_cancel]
  obtain ⟨Φ, hΦ_in, hΦ_out⟩ := transfer_chart_diffeo ψ hR hball F hF_cd hFinv_cd hF_fix
  refine ⟨Φ, fun x hx => hΦ_out x (fun hx' => hx (hO hx')), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy0 : y - c ∈ closedBall (0 : E n) s := by
    simpa [mem_closedBall, dist_eq_norm] using hy
  obtain ⟨u, hu, hFu⟩ := hF0exp hy0
  have hu' : u + c ∈ ball c ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hu_t : u + c ∈ ψ.toOPH.target := hball (ball_subset_closedBall (ball_subset_ball (by linarith) hu'))
  refine ⟨ψ.toOPH.symm (u + c), ⟨u + c, hu', rfl⟩, ?_⟩
  rw [hΦ_in _ (ψ.toOPH.map_target hu_t), ψ.toOPH.right_inv hu_t]
  change ψ.toOPH.symm (F0 ((u + c) - c) + c) = ψ.toOPH.symm y
  rw [add_sub_cancel_right, hFu, sub_add_cancel]

/-! ### Part 3: Smooth chart around any point & moving points along connected components -/

def smoothChartAt {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (p : M) : SmoothChart (n := n) M where
  toOPH := chartAt (E n) p
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

lemma exists_diffeo_move_point {n : ℕ} (hd : EuclidDiffeos n) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {O : Set M} (hO : IsOpen O) {p q : M} (hq : q ∈ connectedComponentIn O p) :
    ∃ Φ : SmoothDiffeo (n := n) M, (∀ x ∉ O, Φ.toEquiv x = x) ∧ Φ.toEquiv p = q := by
  have hpO : p ∈ O := by
    by_contra hp
    rw [connectedComponentIn_eq_empty hp] at hq
    exact hq
  let S : Set M := {y ∈ O | ∃ Φ : SmoothDiffeo (n := n) M,
    (∀ x ∉ O, Φ.toEquiv x = x) ∧ Φ.toEquiv p = y}
  have hnbhd : ∀ y ∈ O, ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ U ⊆ O ∧
      (∀ z ∈ U, ∃ Ψ : SmoothDiffeo (n := n) M, (∀ x ∉ O, Ψ.toEquiv x = x) ∧ Ψ.toEquiv y = z) := by
    intro y hy
    let ψ := smoothChartAt (n := n) y
    have hy_src : y ∈ ψ.toOPH.source := mem_chart_source (E n) y
    have hO_img : IsOpen (ψ.toOPH.target ∩ ψ.toOPH.symm ⁻¹' O) :=
      ψ.toOPH.continuousOn_invFun.isOpen_inter_preimage ψ.toOPH.open_target hO
    have hy_img : ψ.toOPH y ∈ ψ.toOPH.target ∩ ψ.toOPH.symm ⁻¹' O :=
      ⟨ψ.toOPH.map_source hy_src, by simpa [ψ.toOPH.left_inv hy_src] using hy⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO_img (ψ.toOPH y) hy_img
    let R : ℝ := r / 2
    have hR : 0 < R := half_pos hr
    have hcl_sub : closedBall (ψ.toOPH y) R ⊆ ψ.toOPH.target ∩ ψ.toOPH.symm ⁻¹' O :=
      (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
    have hcl_t : closedBall (ψ.toOPH y) R ⊆ ψ.toOPH.target := hcl_sub.trans inter_subset_left
    have hcl_O : ψ.toOPH.symm '' ball (ψ.toOPH y) R ⊆ O := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hcl_sub (ball_subset_closedBall hx)).2
    let U : Set M := ψ.toOPH.symm '' ball (ψ.toOPH y) R
    have hU_open : IsOpen U := by
      have hsub_t : ball (ψ.toOPH y) R ⊆ ψ.toOPH.target := ball_subset_closedBall.trans hcl_t
      have heq : U = ψ.toOPH.source ∩ ψ.toOPH ⁻¹' ball (ψ.toOPH y) R := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨ψ.toOPH.map_target (hsub_t hx),
            by rw [mem_preimage, ψ.toOPH.right_inv (hsub_t hx)]; exact hx⟩
        · rintro ⟨hzs, hzb⟩
          exact ⟨ψ.toOPH z, hzb, ψ.toOPH.left_inv hzs⟩
      rw [heq]
      exact ψ.toOPH.continuousOn_toFun.isOpen_inter_preimage ψ.toOPH.open_source isOpen_ball
    have hyU : y ∈ U := ⟨ψ.toOPH y, mem_ball_self hR, ψ.toOPH.left_inv hy_src⟩
    refine ⟨U, hU_open, hyU, hcl_O, fun z hz =>
      exists_manifold_translate hd ψ hR hcl_t hcl_O hyU hz⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨hyO, Φ, hΦfix, hΦp⟩
    obtain ⟨U, hUopen, hyU, hUO, hUmove⟩ := hnbhd y hyO
    refine ⟨U, fun z hz => ?_, hUopen, hyU⟩
    obtain ⟨Ψ, hΨfix, hΨy⟩ := hUmove z hz
    refine ⟨hUO hz, Φ.trans Ψ, fun x hx => ?_, ?_⟩
    · change Ψ.toEquiv (Φ.toEquiv x) = x
      rw [hΦfix x hx, hΨfix x hx]
    · change Ψ.toEquiv (Φ.toEquiv p) = z
      rw [hΦp, hΨy]
  have hOS_open : IsOpen (O \ S) := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨hyO, hyS⟩
    obtain ⟨U, hUopen, hyU, hUO, hUmove⟩ := hnbhd y hyO
    refine ⟨U, fun z hz => ⟨hUO hz, fun hzS => hyS ?_⟩, hUopen, hyU⟩
    rcases hzS with ⟨_, Φ, hΦfix, hΦp⟩
    obtain ⟨Ψ, hΨfix, hΨy⟩ := hUmove z hz
    refine ⟨hyO, Φ.trans Ψ.symm, fun x hx => ?_, ?_⟩
    · change Ψ.toEquiv.symm (Φ.toEquiv x) = x
      rw [hΦfix x hx]
      apply Ψ.toEquiv.injective
      rw [Ψ.toEquiv.apply_symm_apply, hΨfix x hx]
    · change Ψ.toEquiv.symm (Φ.toEquiv p) = y
      rw [hΦp, ← hΨy, Ψ.toEquiv.symm_apply_apply]
  have hpS : p ∈ S := ⟨hpO, SmoothDiffeo.refl, fun _ _ => rfl, rfl⟩
  have hconn : IsPreconnected (connectedComponentIn O p) := isPreconnected_connectedComponentIn
  have hsubO : connectedComponentIn O p ⊆ O := connectedComponentIn_subset O p
  have hdisj : Disjoint S (O \ S) := disjoint_sdiff_self_right
  have hcov : connectedComponentIn O p ⊆ S ∪ (O \ S) := fun x hx => by
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr ⟨hsubO hx, hxS⟩
  have hneS : (connectedComponentIn O p ∩ S).Nonempty :=
    ⟨p, mem_connectedComponentIn hpO, hpS⟩
  have hsubS : connectedComponentIn O p ⊆ S := by
    by_contra hnot
    rcases not_subset.mp hnot with ⟨w, hwC, hwS⟩
    have hneOS : (connectedComponentIn O p ∩ (O \ S)).Nonempty :=
      ⟨w, hwC, hsubO hwC, hwS⟩
    obtain ⟨z, _, hzS, hzOS⟩ := hconn S (O \ S) hS_open hOS_open hcov hneS hneOS
    exact hzOS.2 hzS
  exact (hsubS hq).2

/-! ### Part 4: Component meets annulus & punctured-ball connectedness for `n ≥ 2` -/

lemma isOpen_connectedComponentIn_manifold {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] {O : Set M} (hO : IsOpen O) (p : M) :
    IsOpen (connectedComponentIn O p) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E n) M
  exact hO.connectedComponentIn

lemma exists_mem_annulus_connectedComponentIn {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (φ : SmoothBall (n := n) M) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {q : M} (hq : q ∈ (φ.toOPH '' closedBall (0 : E n) r)ᶜ) :
    ∃ a ∈ φ.toOPH '' (ball (0 : E n) 1 \ closedBall (0 : E n) r),
      a ∈ connectedComponentIn (φ.toOPH '' closedBall (0 : E n) r)ᶜ q := by
  let K : Set M := φ.toOPH '' closedBall (0 : E n) r
  let O : Set M := Kᶜ
  let A : Set M := φ.toOPH '' (ball (0 : E n) 1 \ closedBall (0 : E n) r)
  have hK_closed : IsClosed K := by
    have hsub : closedBall (0 : E n) r ⊆ φ.toOPH.source := by
      rw [φ.source_eq]; exact closedBall_subset_ball hr1
    exact ((isCompact_closedBall (0 : E n) r).image_of_continuousOn
      (φ.toOPH.continuousOn_toFun.mono hsub)).isClosed
  have hO_open : IsOpen O := hK_closed.isOpen_compl
  let C : Set M := connectedComponentIn O q
  have hC_open : IsOpen C := isOpen_connectedComponentIn_manifold (n := n) hO_open q
  by_contra hno
  push Not at hno
  have hC_closed : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxO : x ∈ O
    · refine ⟨connectedComponentIn O x, ?_, isOpen_connectedComponentIn_manifold (n := n) hO_open x,
        mem_connectedComponentIn hxO⟩
      intro y hy hyC
      have heq : connectedComponentIn O x = connectedComponentIn O q :=
        (connectedComponentIn_eq hy).trans (connectedComponentIn_eq (show y ∈ connectedComponentIn O q from hyC)).symm
      exact hx (show x ∈ connectedComponentIn O q from heq ▸ mem_connectedComponentIn hxO)
    · have hxK : x ∈ K := by simpa [O] using hxO
      have hU_open : IsOpen φ.toOPH.target := φ.toOPH.open_target
      have hxU : x ∈ φ.toOPH.target := by
        rcases hxK with ⟨u, hu, rfl⟩
        exact φ.toOPH.map_source (by rw [φ.source_eq]; exact closedBall_subset_ball hr1 hu)
      refine ⟨φ.toOPH.target, ?_, hU_open, hxU⟩
      intro y hyU hyC
      have hy_img : y ∈ φ.toOPH '' ball (0 : E n) 1 := by
        rw [← φ.source_eq, φ.toOPH.image_source_eq_target]; exact hyU
      rcases hy_img with ⟨u, hu, rfl⟩
      have hu_not_cl : u ∉ closedBall (0 : E n) r := by
        intro hcl
        exact (connectedComponentIn_subset O q hyC) ⟨u, hcl, rfl⟩
      exact hno (φ.toOPH u) ⟨u, ⟨hu, hu_not_cl⟩, rfl⟩ hyC
  have hC_ne : C.Nonempty := ⟨q, mem_connectedComponentIn hq⟩
  have hC_univ : C = univ := (isClopen_iff.mp ⟨hC_closed, hC_open⟩).resolve_left hC_ne.ne_empty
  have h0K : φ.toOPH 0 ∈ K := ⟨0, mem_closedBall_self hr0.le, rfl⟩
  have h0C : φ.toOPH 0 ∈ C := by rw [hC_univ]; trivial
  exact (connectedComponentIn_subset O q h0C) h0K

/-- In `E n` with `n ≥ 2`, an open annulus `ball c R2 \ closedBall c R1` (`0 < R1 < R2`)
is preconnected. -/
lemma isPreconnected_annulus {n : ℕ} (hn : 2 ≤ n) (c : E n) {R1 R2 : ℝ}
    (hR1 : 0 < R1) (hR12 : R1 < R2) :
    IsPreconnected (ball c R2 \ closedBall c R1) := by
  let A : Set (E n) := ball c R2 \ closedBall c R1
  let r0 : ℝ := (R1 + R2) / 2
  have hr0_1 : R1 < r0 := by dsimp only [r0]; linarith
  have hr0_2 : r0 < R2 := by dsimp only [r0]; linarith
  have hr0_pos : 0 < r0 := hR1.trans hr0_1
  let e0 : E n := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e1 : E n := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hbase : c + r0 • e0 ∈ A := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he0_norm,
        Real.norm_of_nonneg hr0_pos.le, mul_one]; exact hr0_2
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he0_norm,
        Real.norm_of_nonneg hr0_pos.le, mul_one]; linarith
  -- First show any two points x, y ∈ A with same radius r0 that are not antipodal are joined in A
  have hjoin_seg : ∀ u v : E n, ‖u‖ = r0 → ‖v‖ = r0 → u + v ≠ 0 →
      JoinedIn A (c + u) (c + v) := by
    intro u v hu hv huv
    let γ : Icc (0 : ℝ) 1 → E n := fun t =>
      c + (r0 / ‖(1 - (t : ℝ)) • u + (t : ℝ) • v‖) • ((1 - (t : ℝ)) • u + (t : ℝ) • v)
    have hnz : ∀ t : Icc (0 : ℝ) 1, (1 - (t : ℝ)) • u + (t : ℝ) • v ≠ 0 := by
      intro t h0
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hnorm_eq : (1 - (t : ℝ)) * r0 = (t : ℝ) * r0 := by
        have h1 : (1 - (t : ℝ)) • u = -((t : ℝ) • v) := eq_neg_of_add_eq_zero_left h0
        have h2 := congrArg norm h1
        rw [norm_neg, norm_smul, norm_smul, hu, hv, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg ht0] at h2
        exact h2
      have ht_half : (t : ℝ) = 1 / 2 := by nlinarith
      rw [ht_half] at h0
      have hhalf : ((1 / 2 : ℝ) • (u + v)) = 0 := by
        rw [smul_add]; convert h0 using 1; norm_num
      exact huv ((smul_eq_zero.mp hhalf).resolve_left (by norm_num))
    have hcont : Continuous γ := by
      have hlin : Continuous (fun t : Icc (0 : ℝ) 1 => (1 - (t : ℝ)) • u + (t : ℝ) • v) :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      have hsc : Continuous (fun t : Icc (0 : ℝ) 1 => r0 / ‖(1 - (t : ℝ)) • u + (t : ℝ) • v‖) :=
        continuous_const.div hlin.norm (fun t => norm_ne_zero_iff.mpr (hnz t))
      exact continuous_const.add (hsc.smul hlin)
    refine ⟨{ toFun := γ, continuous_toFun := hcont, source' := ?_, target' := ?_ }, ?_⟩
    · dsimp [γ]; simp [hu, div_self hr0_pos.ne']
    · dsimp [γ]; simp [hv, div_self hr0_pos.ne']
    · intro t
      have hnt : 0 < ‖(1 - (t : ℝ)) • u + (t : ℝ) • v‖ := norm_pos_iff.mpr (hnz t)
      have hnormγ : ‖γ t - c‖ = r0 := by
        dsimp [γ]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hr0_pos hnt).le,
          div_mul_cancel₀ _ hnt.ne']
      refine ⟨?_, ?_⟩
      · change γ t ∈ ball c R2
        rw [Metric.mem_ball, dist_eq_norm, hnormγ]; exact hr0_2
      · change γ t ∉ closedBall c R1
        rw [mem_closedBall, dist_eq_norm, hnormγ]; linarith
  -- Any point x ∈ A is joined radially to c + (r0 / ‖x - c‖) • (x - c)
  have hjoin_rad : ∀ x ∈ A, JoinedIn A x (c + (r0 / ‖x - c‖) • (x - c)) := by
    intro x hx
    have hx1 : R1 < ‖x - c‖ := by simpa [mem_closedBall, dist_eq_norm] using hx.2
    have hx2 : ‖x - c‖ < R2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx.1
    have hnx : 0 < ‖x - c‖ := hR1.trans hx1
    let γ : Icc (0 : ℝ) 1 → E n := fun t =>
      c + ((1 - (t : ℝ)) + (t : ℝ) * (r0 / ‖x - c‖)) • (x - c)
    have hcont : Continuous γ :=
      continuous_const.add (((continuous_const.sub continuous_subtype_val).add
        (continuous_subtype_val.mul continuous_const)).smul continuous_const)
    refine ⟨{ toFun := γ, continuous_toFun := hcont, source' := ?_, target' := ?_ }, ?_⟩
    · dsimp [γ]; simp
    · dsimp [γ]; simp
    · intro t
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hsc_pos : 0 < (1 - (t : ℝ)) + (t : ℝ) * (r0 / ‖x - c‖) := by
        have h1 : 0 ≤ 1 - (t : ℝ) := by linarith
        have h2 : 0 < r0 / ‖x - c‖ := div_pos hr0_pos hnx
        by_cases ht : (t : ℝ) = 0
        · rw [ht]; norm_num
        · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          nlinarith
      have hnormγ : ‖γ t - c‖ = (1 - (t : ℝ)) * ‖x - c‖ + (t : ℝ) * r0 := by
        dsimp [γ]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsc_pos.le, add_mul, mul_assoc,
          div_mul_cancel₀ _ hnx.ne']
      refine ⟨?_, ?_⟩
      · change γ t ∈ ball c R2
        rw [Metric.mem_ball, dist_eq_norm, hnormγ]
        have h1 : (1 - (t : ℝ)) * ‖x - c‖ + (t : ℝ) * r0 ≤ (1 - (t : ℝ)) * max ‖x - c‖ r0 + (t : ℝ) * max ‖x - c‖ r0 := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        have h2 : max ‖x - c‖ r0 < R2 := max_lt hx2 hr0_2
        linarith
      · change γ t ∉ closedBall c R1
        rw [mem_closedBall, dist_eq_norm, hnormγ]
        have h1 : (1 - (t : ℝ)) * min ‖x - c‖ r0 + (t : ℝ) * min ‖x - c‖ r0 ≤ (1 - (t : ℝ)) * ‖x - c‖ + (t : ℝ) * r0 := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
        have h2 : R1 < min ‖x - c‖ r0 := lt_min hx1 hr0_1
        linarith
  -- Show A is path-connected (hence preconnected) using basepoint c + r0 • e0
  have hpath : IsPathConnected A := by
    refine ⟨c + r0 • e0, hbase, ?_⟩
    intro x hx
    have hx1 : R1 < ‖x - c‖ := by simpa [mem_closedBall, dist_eq_norm] using hx.2
    have hnx : 0 < ‖x - c‖ := hR1.trans hx1
    let u : E n := (r0 / ‖x - c‖) • (x - c)
    have hu : ‖u‖ = r0 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (div_pos hr0_pos hnx).le,
        div_mul_cancel₀ _ hnx.ne']
    have hv0 : ‖r0 • e0‖ = r0 := by
      rw [norm_smul, he0_norm, Real.norm_of_nonneg hr0_pos.le, mul_one]
    have hv1 : ‖r0 • e1‖ = r0 := by
      rw [norm_smul, he1_norm, Real.norm_of_nonneg hr0_pos.le, mul_one]
    have hjoin_u : JoinedIn A (c + r0 • e0) (c + u) := by
      by_cases hanti : r0 • e0 + u = 0
      · -- Go through c + r0 • e1!
        have hne1 : r0 • e0 + r0 • e1 ≠ 0 := by
          intro h0
          have hcoord := congrArg (fun z : E n => z ⟨0, by omega⟩) h0
          simp [e0, e1] at hcoord
          linarith
        have hne2 : r0 • e1 + u ≠ 0 := by
          intro h0
          have hu_eq : u = -(r0 • e0) := eq_neg_of_add_eq_zero_right hanti
          rw [hu_eq] at h0
          have hcoord := congrArg (fun z : E n => z ⟨1, by omega⟩) h0
          simp [e0, e1] at hcoord
          linarith
        exact (hjoin_seg _ _ hv0 hv1 hne1).trans (hjoin_seg _ _ hv1 hu hne2)
      · exact hjoin_seg _ _ hv0 hu hanti
    exact hjoin_u.trans (hjoin_rad x hx).symm
  exact hpath.isConnected.isPreconnected

/-- For `n ≥ 2`, removing a closed coordinate ball surrounded by an open coordinate ball
inside `O` does not split connected components of `O`. -/
lemma connectedComponentIn_diff_closedBall {n : ℕ} (hn : 2 ≤ n) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {O : Set M} (hO : IsOpen O) (ψ : SmoothChart (n := n) M)
    {c : E n} {R1 R2 : ℝ} (hR1 : 0 < R1) (hR12 : R1 < R2)
    (hball : closedBall c R2 ⊆ ψ.toOPH.target) (hballO : ψ.toOPH.symm '' ball c R2 ⊆ O)
    {p q : M} (hp : p ∈ O \ ψ.toOPH.symm '' closedBall c R1)
    (hq : q ∈ O \ ψ.toOPH.symm '' closedBall c R1)
    (hconn : q ∈ connectedComponentIn O p) :
    q ∈ connectedComponentIn (O \ ψ.toOPH.symm '' closedBall c R1) p := by
  let B1 : Set M := ψ.toOPH.symm '' closedBall c R1
  let B2 : Set M := ψ.toOPH.symm '' ball c R2
  let Shell : Set M := ψ.toOPH.symm '' (ball c R2 \ closedBall c R1)
  let O' : Set M := O \ B1
  have hB1_closed : IsClosed B1 :=
    ((isCompact_closedBall c R1).image_of_continuousOn
      (ψ.toOPH.continuousOn_invFun.mono ((closedBall_subset_closedBall hR12.le).trans hball))).isClosed
  have hO'_open : IsOpen O' := hO.sdiff hB1_closed
  have hB2_open : IsOpen B2 := by
    have hsub : ball c R2 ⊆ ψ.toOPH.target := ball_subset_closedBall.trans hball
    have heq : B2 = ψ.toOPH.source ∩ ψ.toOPH ⁻¹' ball c R2 := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨ψ.toOPH.map_target (hsub hx),
          by rw [mem_preimage, ψ.toOPH.right_inv (hsub hx)]; exact hx⟩
      · rintro ⟨hzs, hzb⟩
        exact ⟨ψ.toOPH z, hzb, ψ.toOPH.left_inv hzs⟩
    rw [heq]
    exact ψ.toOPH.continuousOn_toFun.isOpen_inter_preimage ψ.toOPH.open_source isOpen_ball
  have hShell_sub : Shell ⊆ O' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hballO ⟨x, hx.1, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have hx_t : x ∈ ψ.toOPH.target := hball (ball_subset_closedBall hx.1)
    have hy_t : y ∈ ψ.toOPH.target := hball (closedBall_subset_closedBall hR12.le hy)
    have hxy : y = x := by
      have := congrArg ψ.toOPH hyx
      rwa [ψ.toOPH.right_inv hy_t, ψ.toOPH.right_inv hx_t] at this
    exact hx.2 (hxy ▸ hy)
  have hShell_conn : IsPreconnected Shell :=
    (isPreconnected_annulus hn c hR1 hR12).image _
      (ψ.toOPH.continuousOn_invFun.mono (sdiff_subset.trans (ball_subset_closedBall.trans hball)))
  have hB2_eq : B2 = B1 ∪ Shell := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hx1 : x ∈ closedBall c R1
      · exact Or.inl ⟨x, hx1, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, hx1⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, closedBall_subset_ball hR12 hx, rfl⟩
      · exact ⟨x, hx.1, rfl⟩
  let C' : Set M := connectedComponentIn O' p
  have hC'_open : IsOpen C' := isOpen_connectedComponentIn_manifold (n := n) hO'_open p
  have hC'_sub_O' : C' ⊆ O' := connectedComponentIn_subset O' p
  classical
  let W : Set M := if Disjoint C' Shell then C' else C' ∪ B1
  have hW_sub_O : W ⊆ O := by
    dsimp only [W]
    split_ifs
    · exact hC'_sub_O'.trans sdiff_subset
    · exact union_subset (hC'_sub_O'.trans sdiff_subset)
        ((image_mono (closedBall_subset_ball hR12)).trans hballO)
  have hW_open : IsOpen W := by
    dsimp only [W]
    split_ifs with hdisj
    · exact hC'_open
    · rw [Set.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨s, hsC', hsSh⟩
      have hSh_sub : Shell ⊆ C' := by
        have h1 : Shell ⊆ connectedComponentIn O' s :=
          hShell_conn.subset_connectedComponentIn hsSh hShell_sub
        have h2 : connectedComponentIn O' s = C' :=
          (connectedComponentIn_eq (show s ∈ connectedComponentIn O' p from hsC')).symm
        exact h2 ▸ h1
      have heq : C' ∪ B1 = C' ∪ B2 := by
        rw [hB2_eq]
        ext z
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (hSh_sub h)
      rw [heq]
      exact hC'_open.union hB2_open
  have hOW_open : IsOpen (O \ W) := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxO, hxW⟩
    by_cases hxB1 : x ∈ B1
    · have hdisj : Disjoint C' Shell := by
        by_contra hnd
        exact hxW (by simp only [W, if_neg hnd]; exact Or.inr hxB1)
      refine ⟨B2, ?_, hB2_open, hB2_eq ▸ Or.inl hxB1⟩
      intro y hyB2
      refine ⟨hballO hyB2, ?_⟩
      simp only [W, if_pos hdisj]
      intro hyC'
      rcases (hB2_eq ▸ hyB2) with hy1 | hySh
      · exact (hC'_sub_O' hyC').2 hy1
      · exact Set.disjoint_left.mp hdisj hyC' hySh
    · have hxO' : x ∈ O' := ⟨hxO, hxB1⟩
      have hxC' : x ∉ C' := fun h => hxW (by dsimp only [W]; split_ifs <;> simp [h])
      refine ⟨connectedComponentIn O' x, ?_, isOpen_connectedComponentIn_manifold (n := n) hO'_open x,
        mem_connectedComponentIn hxO'⟩
      intro y hy
      refine ⟨(connectedComponentIn_subset O' x hy).1, ?_⟩
      intro hyW
      have hyC' : y ∈ C' := by
        dsimp only [W] at hyW
        split_ifs at hyW
        · exact hyW
        · exact hyW.resolve_right (connectedComponentIn_subset O' x hy).2
      have heq : connectedComponentIn O' x = C' :=
        (connectedComponentIn_eq hy).trans (connectedComponentIn_eq (show y ∈ connectedComponentIn O' p from hyC')).symm
      exact hxC' (heq ▸ mem_connectedComponentIn hxO')
  have hpW : p ∈ W := by
    have hpC' : p ∈ C' := mem_connectedComponentIn hp
    dsimp only [W]; split_ifs <;> simp [hpC']
  have hsubW : connectedComponentIn O p ⊆ W := by
    by_contra hnot
    rcases not_subset.mp hnot with ⟨w, hwC, hwW⟩
    have hcov : connectedComponentIn O p ⊆ W ∪ (O \ W) := fun z hz => by
      by_cases hzW : z ∈ W
      · exact Or.inl hzW
      · exact Or.inr ⟨connectedComponentIn_subset O p hz, hzW⟩
    obtain ⟨z, _, hzW, hzOW⟩ := isPreconnected_connectedComponentIn W (O \ W) hW_open hOW_open
      hcov ⟨p, mem_connectedComponentIn hp.1, hpW⟩ ⟨w, hwC, connectedComponentIn_subset O p hwC, hwW⟩
    exact hzOW.2 hzW
  have hqW : q ∈ W := hsubW hconn
  dsimp only [W] at hqW
  split_ifs at hqW
  · exact hqW
  · exact hqW.resolve_right hq.2

/-- Removing a finite pairwise disjoint family of closed coordinate balls from `O` preserves
connected components when `n ≥ 2`. -/
lemma connectedComponentIn_diff_finset_closedBalls {n : ℕ} (hn : 2 ≤ n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {O : Set M} (hO : IsOpen O) (ψ : SmoothChart (n := n) M)
    {R1 R2 : ℝ} (hR1 : 0 < R1) (hR12 : R1 < R2) (L : List (E n))
    (hnd : L.Nodup)
    (hball : ∀ c ∈ L, closedBall c R2 ⊆ ψ.toOPH.target)
    (hballO : ∀ c ∈ L, ψ.toOPH.symm '' ball c R2 ⊆ O)
    (hdisj : ∀ c1 ∈ L, ∀ c2 ∈ L, c1 ≠ c2 → Disjoint (closedBall c1 R2) (closedBall c2 R2))
    {p q : M}
    (hp : p ∈ O \ ⋃ c ∈ L, ψ.toOPH.symm '' closedBall c R1)
    (hq : q ∈ O \ ⋃ c ∈ L, ψ.toOPH.symm '' closedBall c R1)
    (hconn : q ∈ connectedComponentIn O p) :
    q ∈ connectedComponentIn (O \ ⋃ c ∈ L, ψ.toOPH.symm '' closedBall c R1) p := by
  induction L generalizing O with
  | nil =>
    simpa using hconn
  | cons c0 cs ih =>
    rw [List.nodup_cons] at hnd
    have hc0_ball : closedBall c0 R2 ⊆ ψ.toOPH.target := hball c0 (by simp)
    have hc0_O : ψ.toOPH.symm '' ball c0 R2 ⊆ O := hballO c0 (by simp)
    have hO1_open : IsOpen (O \ ψ.toOPH.symm '' closedBall c0 R1) := by
      refine hO.sdiff ?_
      exact ((isCompact_closedBall c0 R1).image_of_continuousOn
        (ψ.toOPH.continuousOn_invFun.mono
          ((closedBall_subset_closedBall hR12.le).trans hc0_ball))).isClosed
    have hp1 : p ∈ O \ ψ.toOPH.symm '' closedBall c0 R1 :=
      ⟨hp.1, fun h => hp.2 (mem_iUnion₂.mpr ⟨c0, by simp, h⟩)⟩
    have hq1 : q ∈ O \ ψ.toOPH.symm '' closedBall c0 R1 :=
      ⟨hq.1, fun h => hq.2 (mem_iUnion₂.mpr ⟨c0, by simp, h⟩)⟩
    have hconn1 : q ∈ connectedComponentIn (O \ ψ.toOPH.symm '' closedBall c0 R1) p :=
      connectedComponentIn_diff_closedBall hn hO ψ hR1 hR12 hc0_ball hc0_O hp1 hq1 hconn
    have hballO' : ∀ c ∈ cs, ψ.toOPH.symm '' ball c R2 ⊆ O \ ψ.toOPH.symm '' closedBall c0 R1 := by
      intro c hc
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hballO c (by simp [hc]) ⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      have hne : c ≠ c0 := fun h => hnd.1 (h ▸ hc)
      have hx_t : x ∈ ψ.toOPH.target := hball c (by simp [hc]) (ball_subset_closedBall hx)
      have hy_t : y ∈ ψ.toOPH.target := hc0_ball (closedBall_subset_closedBall hR12.le hy)
      have hxy : y = x := by
        have := congrArg ψ.toOPH hyx
        rwa [ψ.toOPH.right_inv hy_t, ψ.toOPH.right_inv hx_t] at this
      exact Set.disjoint_left.mp (hdisj c (by simp [hc]) c0 (by simp) hne)
        (ball_subset_closedBall hx) (hxy ▸ closedBall_subset_closedBall hR12.le hy)
    have hset_eq : (O \ ψ.toOPH.symm '' closedBall c0 R1) \ ⋃ c ∈ cs, ψ.toOPH.symm '' closedBall c R1 =
        O \ ⋃ c ∈ (c0 :: cs), ψ.toOPH.symm '' closedBall c R1 := by
      ext x; simp [and_assoc]
    rw [← hset_eq]
    refine ih hO1_open hnd.2 (fun c hc => hball c (by simp [hc])) hballO'
      (fun c1 hc1 c2 hc2 => hdisj c1 (by simp [hc1]) c2 (by simp [hc2])) ?_ ?_ hconn1
    · rw [hset_eq]; exact hp
    · rw [hset_eq]; exact hq

/-! ### Part 5: Compact exhaustion inside `ball 0 1` & sequential ball swallowing -/

lemma exists_radius_of_compact_subset_ball {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (φ : SmoothBall (n := n) M) {K : Set M} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ φ.toOPH '' ball (0 : E n) 1) {r0 : ℝ} (hr0 : r0 < 1) :
    ∃ r : ℝ, r0 < r ∧ r < 1 ∧ K ⊆ φ.toOPH '' ball (0 : E n) r := by
  have hsub_t : K ⊆ φ.toOPH.target := by
    rw [← φ.toOPH.image_source_eq_target, φ.source_eq]; exact hK_sub
  have hpre_comp : IsCompact (φ.toOPH.symm '' K) :=
    hK_comp.image_of_continuousOn (φ.toOPH.continuousOn_invFun.mono hsub_t)
  have hpre_sub : φ.toOPH.symm '' K ⊆ ball (0 : E n) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← φ.source_eq]
    exact φ.toOPH.map_target (hsub_t hy)
  by_cases hKne : K.Nonempty
  · obtain ⟨u, hu, hmax⟩ := hpre_comp.exists_isMaxOn (hKne.image _) continuous_norm.continuousOn
    have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hpre_sub hu
    let r : ℝ := (max r0 ‖u‖ + 1) / 2
    have hr1 : r0 < r := by dsimp only [r]; have : max r0 ‖u‖ < 1 := max_lt hr0 hu1; linarith [le_max_left r0 ‖u‖]
    have hr2 : r < 1 := by dsimp only [r]; have : max r0 ‖u‖ < 1 := max_lt hr0 hu1; linarith
    refine ⟨r, hr1, hr2, ?_⟩
    intro y hy
    refine ⟨φ.toOPH.symm y, ?_, φ.toOPH.right_inv (hsub_t hy)⟩
    rw [mem_ball_zero_iff]
    have hle : ‖φ.toOPH.symm y‖ ≤ ‖u‖ := hmax ⟨y, hy, rfl⟩
    have hle2 : ‖u‖ ≤ max r0 ‖u‖ := le_max_right r0 ‖u‖
    have hlt3 : max r0 ‖u‖ < r := by dsimp only [r]; have : max r0 ‖u‖ < 1 := max_lt hr0 hu1; linarith
    linarith
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨(r0 + 1) / 2, by linarith, by linarith, empty_subset _⟩

/-- Shrink a `SmoothBall` away from a closed set disjoint from `φ '' closedBall 0 r`. -/
lemma exists_shrink_disjoint {n : ℕ} (hd : EuclidDiffeos n) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (φ : SmoothBall (n := n) M) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {K : Set M} (hK_closed : IsClosed K)
    (hdisj : Disjoint K (φ.toOPH '' closedBall (0 : E n) r)) :
    ∃ φ0 : SmoothBall (n := n) M,
      (∀ x ∈ closedBall (0 : E n) r, φ0.toOPH x = φ.toOPH x) ∧
      Disjoint K (φ0.toOPH '' ball (0 : E n) 1) := by
  let U : Set (E n) := φ.toOPH.source ∩ φ.toOPH ⁻¹' Kᶜ
  have hU_open : IsOpen U :=
    φ.toOPH.continuousOn_toFun.isOpen_inter_preimage φ.toOPH.open_source hK_closed.isOpen_compl
  have hcl_sub : closedBall (0 : E n) r ⊆ U := by
    intro x hx
    refine ⟨by rw [φ.source_eq]; exact closedBall_subset_ball hr1 hx, ?_⟩
    intro hxK
    exact Set.disjoint_left.mp hdisj hxK ⟨x, hx, rfl⟩
  -- Compact closedBall 0 r ⊆ open U ⇒ some closedBall 0 r' ⊆ U with r < r' < 1
  have hrad : ∃ r' : ℝ, r < r' ∧ r' < 1 ∧ ball (0 : E n) r' ⊆ U := by
    by_contra hno
    push Not at hno
    -- For every m, pick x_m ∈ ball 0 (min ((r+1)/2) (r + 1/(m+1))) \ U
    have hex : ∀ m : ℕ, ∃ x : E n, ‖x‖ < min ((r + 1) / 2) (r + 1 / ((m : ℝ) + 1)) ∧ x ∉ U := by
      intro m
      let r' := min ((r + 1) / 2) (r + 1 / ((m : ℝ) + 1))
      have h1 : r < r' := lt_min (by linarith) (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      have h2 : r' < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨x, hx1, hx2⟩ := not_subset.mp (hno r' h1 h2)
      have hx1' : ‖x‖ < r' := by simpa [Metric.mem_ball] using hx1
      exact ⟨x, hx1', hx2⟩
    choose seq hseq_norm hseq_notU using hex
    have hmem_comp : ∀ m, seq m ∈ closedBall (0 : E n) ((r + 1) / 2) := fun m => by
      rw [mem_closedBall_zero_iff]
      exact (hseq_norm m).le.trans (min_le_left _ _)
    obtain ⟨x0, _, φsub, hφmono, hlim⟩ :=
      (isCompact_closedBall (0 : E n) ((r + 1) / 2)).tendsto_subseq hmem_comp
    have hx0_norm : ‖x0‖ ≤ r := by
      have htend_norm : Tendsto (fun k => ‖seq (φsub k)‖) atTop (𝓝 ‖x0‖) := hlim.norm
      have hbound : ∀ k, ‖seq (φsub k)‖ ≤ r + 1 / ((k : ℝ) + 1) := fun k => by
        have h1 : ‖seq (φsub k)‖ ≤ r + 1 / ((φsub k : ℝ) + 1) :=
          (hseq_norm (φsub k)).le.trans (min_le_right _ _)
        have h2 : (k : ℝ) ≤ (φsub k : ℝ) := by exact_mod_cast hφmono.id_le k
        have h3 : 1 / ((φsub k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have htend_rhs : Tendsto (fun k : ℕ => r + 1 / ((k : ℝ) + 1)) atTop (𝓝 r) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact le_of_tendsto_of_tendsto htend_norm htend_rhs (Eventually.of_forall hbound)
    have hx0U : x0 ∈ U := hcl_sub (mem_closedBall_zero_iff.mpr hx0_norm)
    obtain ⟨k, hk⟩ := (hlim.eventually (hU_open.mem_nhds hx0U)).exists
    exact hseq_notU (φsub k) hk
  obtain ⟨r', hrr', hr'1, hballU⟩ := hrad
  obtain ⟨S, hS, hSinv, hSfix, hSball, hSle⟩ := hd.shrink hr0 hrr' hr'1
  have hSsub : S '' ball (0 : E n) 1 ⊆ ball (0 : E n) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    exact ((hSball x).mpr hx).trans hr'1
  let φ0 : SmoothBall (n := n) M := φ.preComp S hS hSinv hSsub
  refine ⟨φ0, ?_, ?_⟩
  · intro x hx
    change φ.toOPH (S x) = φ.toOPH x
    rw [hSfix x (mem_closedBall_zero_iff.mp hx)]
  · rw [Set.disjoint_left]
    rintro _ hyK ⟨x, hx, rfl⟩
    have hSx : S x ∈ ball (0 : E n) r' := by
      rw [mem_ball_zero_iff] at hx ⊢
      exact (hSball x).mpr hx
    exact (hballU hSx).2 hyK

/-- Swallow a finite pairwise disjoint family of balls in a chart (for `n ≥ 2`), keeping `φ`
fixed on `closedBall 0 r`. -/
lemma swallow_disjoint_balls {n : ℕ} (hn : 2 ≤ n) (hd : EuclidDiffeos n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (φ : SmoothBall (n := n) M) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ψ : SmoothChart (n := n) M) (C : Finset (E n)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ c ∈ C, closedBall c (4 * ρ) ⊆ ψ.toOPH.target)
    (hdisj_r : ∀ c ∈ C, Disjoint (ψ.toOPH.symm '' closedBall c (4 * ρ)) (φ.toOPH '' closedBall (0 : E n) r))
    (hdisj_C : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → Disjoint (closedBall c1 (4 * ρ)) (closedBall c2 (4 * ρ)))
    {r_min : ℝ} (hr_min : r_min < 1) :
    ∃ (φ' : SmoothBall (n := n) M) (r' : ℝ),
      max r r_min < r' ∧ r' < 1 ∧
      (∀ x ∈ closedBall (0 : E n) r, φ'.toOPH x = φ.toOPH x) ∧
      (∀ c ∈ C, ψ.toOPH.symm '' closedBall c ρ ⊆ φ'.toOPH '' ball (0 : E n) r') := by
  let K_all : Set M := ⋃ c ∈ C, ψ.toOPH.symm '' closedBall c (4 * ρ)
  have hK_all_closed : IsClosed K_all :=
    isClosed_biUnion_finset fun c hc =>
      ((isCompact_closedBall c (4 * ρ)).image_of_continuousOn
        (ψ.toOPH.continuousOn_invFun.mono (hball c hc))).isClosed
  have hK_all_disj : Disjoint K_all (φ.toOPH '' closedBall (0 : E n) r) := by
    rw [Set.disjoint_iUnion_left]
    intro c
    rw [Set.disjoint_iUnion_left]
    intro hc
    exact hdisj_r c hc
  obtain ⟨φ0, hφ0_fix, hφ0_disj⟩ := exists_shrink_disjoint hd φ hr0 hr1 hK_all_closed hK_all_disj
  -- Induct on the list of centers `L := C.toList` with strictly shrinking guard radius `R > 2 * ρ`
  have hind : ∀ (L : List (E n)), L.Nodup → (∀ c ∈ L, c ∈ C) →
      ∀ (φcur : SmoothBall (n := n) M) (prev : Set M) (R : ℝ),
        2 * ρ < R → R ≤ 4 * ρ →
        IsCompact prev → prev ⊆ φcur.toOPH '' ball (0 : E n) 1 →
        (∀ x ∈ closedBall (0 : E n) r, φcur.toOPH x = φ.toOPH x) →
        (∀ c ∈ L, Disjoint (ψ.toOPH.symm '' closedBall c R) (φcur.toOPH '' ball (0 : E n) 1)) →
        ∃ φend : SmoothBall (n := n) M,
          (∀ x ∈ closedBall (0 : E n) r, φend.toOPH x = φ.toOPH x) ∧
          prev ⊆ φend.toOPH '' ball (0 : E n) 1 ∧
          (∀ c ∈ L, ψ.toOPH.symm '' closedBall c ρ ⊆ φend.toOPH '' ball (0 : E n) 1) := by
    intro L
    induction L with
    | nil =>
      intro _ _ φcur prev _ _ _ _ hprev hfix _
      exact ⟨φcur, hfix, hprev, by simp⟩
    | cons c0 cs ih =>
      intro hnd hsubC φcur prev R hR_gt hR_le hprev_comp hprev_sub hcur_fix hcur_disj
      rw [List.nodup_cons] at hnd
      have hc0C : c0 ∈ C := hsubC c0 (by simp)
      let R' : ℝ := (2 * ρ + R) / 2
      have hR'_gt : 2 * ρ < R' := by dsimp only [R']; linarith
      have hR'_lt : R' < R := by dsimp only [R']; linarith
      have hR'_le : R' ≤ 4 * ρ := hR'_lt.le.trans hR_le
      have hR'_pos : 0 < R' := by linarith
      -- Pick rj ∈ (r, 1) so that φcur '' ball 0 rj contains prev
      obtain ⟨rj, hrj_gt, hrj_lt, hprev_rj⟩ :=
        exists_radius_of_compact_subset_ball φcur hprev_comp hprev_sub hr1
      have hrj_pos : 0 < rj := hr0.trans hrj_gt
      let K_rj : Set M := φcur.toOPH '' closedBall (0 : E n) rj
      let O : Set M := K_rjᶜ
      have hKrj_closed : IsClosed K_rj :=
        ((isCompact_closedBall (0 : E n) rj).image_of_continuousOn
          (φcur.toOPH.continuousOn_toFun.mono
            (by rw [φcur.source_eq]; exact closedBall_subset_ball hrj_lt))).isClosed
      have hO_open : IsOpen O := hKrj_closed.isOpen_compl
      have hc0_O : ψ.toOPH.symm c0 ∈ O := by
        intro hmem
        rcases hmem with ⟨u, hu, hu_eq⟩
        exact Set.disjoint_left.mp (hcur_disj c0 (by simp))
          ⟨c0, mem_closedBall_self (by linarith), rfl⟩
          ⟨u, closedBall_subset_ball hrj_lt hu, hu_eq⟩
      obtain ⟨a, ha_ann, ha_conn⟩ := exists_mem_annulus_connectedComponentIn φcur hrj_pos hrj_lt hc0_O
      -- Remove the remaining balls cs with radius R' inside R
      let Rem : Set M := ⋃ c ∈ cs, ψ.toOPH.symm '' closedBall c R'
      let O' : Set M := O \ Rem
      have hRem_closed : IsClosed Rem := by
        have heq : Rem = ⋃ c ∈ cs.toFinset, ψ.toOPH.symm '' closedBall c R' := by
          ext x; simp [Rem]
        rw [heq]
        exact isClosed_biUnion_finset fun c hc =>
          ((isCompact_closedBall c R').image_of_continuousOn
            (ψ.toOPH.continuousOn_invFun.mono
              ((closedBall_subset_closedBall hR'_le).trans
                (hball c (hsubC c (by simp [List.mem_toFinset.mp hc])))))).isClosed
      have hO'_open : IsOpen O' := hO_open.sdiff hRem_closed
      have hballO_cs : ∀ c ∈ cs, ψ.toOPH.symm '' ball c R ⊆ O := by
        intro c hc
        rintro _ ⟨x, hx, rfl⟩ hmem
        rcases hmem with ⟨u, hu, hu_eq⟩
        exact Set.disjoint_left.mp (hcur_disj c (by simp [hc]))
          ⟨x, ball_subset_closedBall hx, rfl⟩ ⟨u, closedBall_subset_ball hrj_lt hu, hu_eq⟩
      have hc0_O' : ψ.toOPH.symm c0 ∈ O' := by
        refine ⟨hc0_O, ?_⟩
        intro hrem
        rcases mem_iUnion₂.mp hrem with ⟨c, hc, x, hx, hx_eq⟩
        have hne : c0 ≠ c := fun h => hnd.1 (h ▸ hc)
        have hc0_t : c0 ∈ ψ.toOPH.target := hball c0 hc0C (mem_closedBall_self (by positivity))
        have hx_t : x ∈ ψ.toOPH.target := hball c (hsubC c (by simp [hc]))
          (closedBall_subset_closedBall hR'_le hx)
        have heq : x = c0 := by
          have := congrArg ψ.toOPH hx_eq
          rwa [ψ.toOPH.right_inv hx_t, ψ.toOPH.right_inv hc0_t] at this
        exact Set.disjoint_left.mp (hdisj_C c0 hc0C c (hsubC c (by simp [hc])) hne)
          (mem_closedBall_self (by positivity))
          (heq ▸ closedBall_subset_closedBall hR'_le hx)
      have ha_O' : a ∈ O' := by
        rcases ha_ann with ⟨u, hu, rfl⟩
        refine ⟨fun hmem => ?_, fun hrem => ?_⟩
        · rcases hmem with ⟨v, hv, hv_eq⟩
          have huv : v = u := φcur.toOPH.injOn
            (by rw [φcur.source_eq]; exact closedBall_subset_ball hrj_lt hv)
            (by rw [φcur.source_eq]; exact hu.1) hv_eq
          exact hu.2 (huv ▸ hv)
        · rcases mem_iUnion₂.mp hrem with ⟨c, hc, x, hx, hx_eq⟩
          exact Set.disjoint_left.mp (hcur_disj c (by simp [hc]))
            ⟨x, closedBall_subset_closedBall hR'_lt.le hx, rfl⟩
            ⟨u, hu.1, hx_eq.symm⟩
      have ha_conn' : a ∈ connectedComponentIn O' (ψ.toOPH.symm c0) :=
        connectedComponentIn_diff_finset_closedBalls hn hO_open ψ hR'_pos hR'_lt cs
          hnd.2 (fun c hc => (closedBall_subset_closedBall hR_le).trans (hball c (hsubC c (by simp [hc]))))
          hballO_cs
          (fun c1 hc1 c2 hc2 hne =>
            (hdisj_C c1 (hsubC c1 (by simp [hc1])) c2 (hsubC c2 (by simp [hc2])) hne).mono
              (closedBall_subset_closedBall hR_le) (closedBall_subset_closedBall hR_le))
          hc0_O' ha_O' ha_conn
      -- Move `a` to `ψ.symm c0` inside O'
      obtain ⟨Φ1, hΦ1_fix, hΦ1_move⟩ :=
        exists_diffeo_move_point hd hO'_open ((connectedComponentIn_eq ha_conn').symm ▸ mem_connectedComponentIn hc0_O')
      let φ1 : SmoothBall (n := n) M := φcur.postComp Φ1
      have hc0_in_φ1 : ψ.toOPH.symm c0 ∈ φ1.toOPH '' ball (0 : E n) 1 := by
        rcases ha_ann with ⟨u, hu, rfl⟩
        exact ⟨u, hu.1, hΦ1_move⟩
      -- Find ε ∈ (0, ρ) with ψ.symm '' ball c0 ε ⊆ φ1 '' ball 0 1
      have hφ1_img_open : IsOpen (φ1.toOPH '' ball (0 : E n) 1) := by
        rw [← φ1.source_eq, φ1.toOPH.image_source_eq_target]; exact φ1.toOPH.open_target
      have hc0_pre : c0 ∈ ψ.toOPH.target ∩ ψ.toOPH.symm ⁻¹' (φ1.toOPH '' ball (0 : E n) 1) :=
        ⟨hball c0 hc0C (mem_closedBall_self (by positivity)), hc0_in_φ1⟩
      have hpre_open : IsOpen (ψ.toOPH.target ∩ ψ.toOPH.symm ⁻¹' (φ1.toOPH '' ball (0 : E n) 1)) :=
        ψ.toOPH.continuousOn_invFun.isOpen_inter_preimage ψ.toOPH.open_target hφ1_img_open
      obtain ⟨ε0, hε0, hε0_ball⟩ := Metric.isOpen_iff.mp hpre_open c0 hc0_pre
      let ε : ℝ := min (ρ / 2) (ε0 / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hρ) (half_pos hε0)
      have hε_lt_ρ : ε < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hball_ε_sub : ψ.toOPH.symm '' ball c0 ε ⊆ φ1.toOPH '' ball (0 : E n) 1 := by
        rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ ball c0 ε0 := ball_subset_ball ((min_le_right _ _).trans (by linarith)) hx
        exact (hε0_ball hx').2
      -- Expand inside ψ.symm '' ball c0 R' (since ρ < 2 * ρ < R' ≤ 4 * ρ)
      have hball_R'_t : closedBall c0 R' ⊆ ψ.toOPH.target :=
        (closedBall_subset_closedBall hR'_le).trans (hball c0 hc0C)
      obtain ⟨Φ2, hΦ2_fix, hΦ2_exp⟩ := exists_manifold_expand hd ψ hε_pos hε_lt_ρ
        (by linarith : ρ < R') hball_R'_t (Subset.refl _)
      let φ2 : SmoothBall (n := n) M := φ1.postComp Φ2
      have hφ2_fix_rj : ∀ x ∈ closedBall (0 : E n) rj, φ2.toOPH x = φcur.toOPH x := by
        intro x hx
        change Φ2.toEquiv (Φ1.toEquiv (φcur.toOPH x)) = φcur.toOPH x
        have hnotO' : φcur.toOPH x ∉ O' := fun h => h.1 ⟨x, hx, rfl⟩
        rw [hΦ1_fix _ hnotO']
        apply hΦ2_fix
        intro hmem
        rcases hmem with ⟨z, hz, hz_eq⟩
        exact Set.disjoint_left.mp (hcur_disj c0 (by simp))
          ⟨z, ball_subset_closedBall (ball_subset_ball hR'_lt.le hz), rfl⟩
          ⟨x, closedBall_subset_ball hrj_lt hx, hz_eq.symm⟩
      have hφ2_fix_r : ∀ x ∈ closedBall (0 : E n) r, φ2.toOPH x = φ.toOPH x := fun x hx => by
        rw [hφ2_fix_rj x (closedBall_subset_closedBall hrj_gt.le hx), hcur_fix x hx]
      have hprev_in_φ2 : prev ⊆ φ2.toOPH '' ball (0 : E n) 1 := by
        intro y hy
        rcases hprev_rj hy with ⟨x, hx, rfl⟩
        refine ⟨x, ball_subset_ball hrj_lt.le hx, ?_⟩
        exact hφ2_fix_rj x (ball_subset_closedBall hx)
      have hc0_in_φ2 : ψ.toOPH.symm '' closedBall c0 ρ ⊆ φ2.toOPH '' ball (0 : E n) 1 := by
        intro y hy
        rcases hΦ2_exp hy with ⟨z, hz, rfl⟩
        rcases hball_ε_sub hz with ⟨x, hx, hzx⟩
        exact ⟨x, hx, by change Φ2.toEquiv (φ1.toOPH x) = Φ2.toEquiv z; rw [hzx]⟩
      have hφ2_disj : ∀ c ∈ cs,
          Disjoint (ψ.toOPH.symm '' closedBall c R') (φ2.toOPH '' ball (0 : E n) 1) := by
        intro c hc
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hxeq⟩
        -- Since Φ1 fixes Rem and Φ2 fixes outside ball c0 R' (which is disjoint from closedBall c R'),
        -- Φ2 (Φ1 (ψ.symm z)) = ψ.symm z!
        have hz_Rem : ψ.toOPH.symm z ∈ Rem := mem_biUnion hc ⟨z, hz, rfl⟩
        have hΦ1_z : Φ1.toEquiv (ψ.toOPH.symm z) = ψ.toOPH.symm z :=
          hΦ1_fix _ (fun h => h.2 hz_Rem)
        have hΦ2_z : Φ2.toEquiv (ψ.toOPH.symm z) = ψ.toOPH.symm z := by
          apply hΦ2_fix
          rintro ⟨w, hw, hwz⟩
          have hne : c0 ≠ c := fun h => hnd.1 (h ▸ hc)
          have hw_t : w ∈ ψ.toOPH.target := hball c0 hc0C (closedBall_subset_closedBall hR'_le (ball_subset_closedBall hw))
          have hz_t : z ∈ ψ.toOPH.target := hball c (hsubC c (by simp [hc])) (closedBall_subset_closedBall hR'_le hz)
          have heq : w = z := by
            have := congrArg ψ.toOPH hwz
            rwa [ψ.toOPH.right_inv hw_t, ψ.toOPH.right_inv hz_t] at this
          exact Set.disjoint_left.mp (hdisj_C c0 hc0C c (hsubC c (by simp [hc])) hne)
            (closedBall_subset_closedBall hR'_le (ball_subset_closedBall hw))
            (heq ▸ closedBall_subset_closedBall hR'_le hz)
        have hcur_eq : φcur.toOPH x = ψ.toOPH.symm z := by
          apply Φ1.toEquiv.injective
          apply Φ2.toEquiv.injective
          rw [hΦ1_z, hΦ2_z]
          exact hxeq
        exact Set.disjoint_left.mp (hcur_disj c (by simp [hc]))
          ⟨z, closedBall_subset_closedBall hR'_lt.le hz, rfl⟩
          ⟨x, hx, hcur_eq⟩
      have hprev2_comp : IsCompact (prev ∪ ψ.toOPH.symm '' closedBall c0 ρ) :=
        hprev_comp.union ((isCompact_closedBall c0 ρ).image_of_continuousOn
          (ψ.toOPH.continuousOn_invFun.mono ((closedBall_subset_closedBall (by linarith)).trans (hball c0 hc0C))))
      obtain ⟨φend, hφend_fix, hφend_prev2, hφend_cs⟩ :=
        ih hnd.2 (fun c hc => hsubC c (by simp [hc])) φ2 (prev ∪ ψ.toOPH.symm '' closedBall c0 ρ) R'
          hR'_gt hR'_le hprev2_comp (union_subset hprev_in_φ2 hc0_in_φ2) hφ2_fix_r hφ2_disj
      refine ⟨φend, hφend_fix, subset_union_left.trans hφend_prev2, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcs
      · exact subset_union_right.trans hφend_prev2
      · exact hφend_cs c hcs
  -- Apply `hind` to `C.toList`
  have hφ0_disj_list : ∀ c ∈ C.toList,
      Disjoint (ψ.toOPH.symm '' closedBall c (4 * ρ)) (φ0.toOPH '' ball (0 : E n) 1) := by
    intro c hc
    have hcC : c ∈ C := Finset.mem_toList.mp hc
    exact hφ0_disj.mono_left (subset_biUnion_of_mem (u := fun c => ψ.toOPH.symm '' closedBall c (4 * ρ)) hcC)
  obtain ⟨φend, hφend_fix, _, hφend_C⟩ := hind C.toList C.nodup_toList
    (fun c hc => Finset.mem_toList.mp hc) φ0 ∅ (4 * ρ) (by linarith) le_rfl
    isCompact_empty (empty_subset _) hφ0_fix hφ0_disj_list
  let K_sw : Set M := ⋃ c ∈ C, ψ.toOPH.symm '' closedBall c ρ
  have hK_sw_comp : IsCompact K_sw :=
    C.isCompact_biUnion fun c hc =>
      (isCompact_closedBall c ρ).image_of_continuousOn
        (ψ.toOPH.continuousOn_invFun.mono ((closedBall_subset_closedBall (by linarith)).trans (hball c hc)))
  have hK_sw_sub : K_sw ⊆ φend.toOPH '' ball (0 : E n) 1 :=
    iUnion₂_subset fun c hc => hφend_C c (Finset.mem_toList.mpr hc)
  obtain ⟨r', hr'_gt, hr'_lt, hK_sw_r'⟩ :=
    exists_radius_of_compact_subset_ball φend hK_sw_comp hK_sw_sub (max_lt hr1 hr_min)
  refine ⟨φend, r', hr'_gt, hr'_lt, hφend_fix, fun c hc => ?_⟩
  exact (subset_biUnion_of_mem hc).trans hK_sw_r'



lemma volume_ball_half_pos (n : ℕ) : 0 < volume (ball (0 : E n) (1 / 2)) :=
  Metric.measure_ball_pos volume 0 (by norm_num)

lemma volume_ball_half_ne_top (n : ℕ) : volume (ball (0 : E n) (1 / 2)) ≠ ⊤ :=
  measure_ball_lt_top.ne

lemma volume_ball_scaled (n : ℕ) (c : E n) {h : ℝ} (hh : 0 < h) :
    volume (ball c (h / 2)) = ENNReal.ofReal (h ^ n) * volume (ball (0 : E n) (1 / 2)) := by
  rw [Measure.addHaar_ball_center volume c (h / 2)]
  have hsmul : ball (0 : E n) (h / 2) = h • ball (0 : E n) (1 / 2) := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, mem_smul_set]
    constructor
    · intro hx
      refine ⟨h⁻¹ • x, ?_, smul_inv_smul₀ hh.ne' x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_lt_iff₀ hh]
      linarith
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      have : h * ‖y‖ < h * (1 / 2) := mul_lt_mul_of_pos_left hy hh
      linarith
  rw [hsmul, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hh n)]

lemma norm_le_card_mul {n : ℕ} {v : E n} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i : Fin n, |v i| ≤ M) :
    ‖v‖ ≤ (n : ℝ) * M := by
  by_cases hn : n = 0
  · subst hn
    have hv : v = 0 := by ext i; exact Fin.elim0 i
    simp [hv]
  · rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ((n : ℝ) * M) ^ 2 := by
      calc ∑ i : Fin n, ‖v i‖ ^ 2
          ≤ ∑ _i : Fin n, M ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (v i), h i]) (h i)
        _ = (n : ℝ) * M ^ 2 := by simp
        _ ≤ (n : ℝ) ^ 2 * M ^ 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
            have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right hn2 (sq_nonneg M)
        _ = ((n : ℝ) * M) ^ 2 := by ring
    calc √(∑ i : Fin n, ‖v i‖ ^ 2)
        ≤ √(((n : ℝ) * M) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = (n : ℝ) * M := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg n) hM)

/-- Half-open dyadic cube of side `h` indexed by `z : Fin n → ℤ`. -/
def dyadicCube {n : ℕ} (h : ℝ) (z : Fin n → ℤ) : Set (E n) :=
  {x : E n | ∀ i : Fin n, (z i : ℝ) * h ≤ x i ∧ x i < ((z i : ℝ) + 1) * h}

/-- Center of the dyadic cube `dyadicCube h z`. -/
noncomputable def dyadicCenter {n : ℕ} (h : ℝ) (z : Fin n → ℤ) : E n :=
  WithLp.equiv 2 (Fin n → ℝ) |>.symm fun i => ((z i : ℝ) + 1 / 2) * h

lemma dyadicCenter_apply {n : ℕ} (h : ℝ) (z : Fin n → ℤ) (i : Fin n) :
    dyadicCenter h z i = ((z i : ℝ) + 1 / 2) * h := rfl

lemma ball_subset_dyadicCube {n : ℕ} {h : ℝ} (z : Fin n → ℤ) :
    ball (dyadicCenter h z) (h / 2) ⊆ dyadicCube h z := by
  intro x hx i
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hcoord : |x i - dyadicCenter h z i| ≤ ‖x - dyadicCenter h z‖ := by
    have := PiLp.norm_apply_le (x - dyadicCenter h z) i
    simpa [Real.norm_eq_abs] using this
  have hlt : |x i - ((z i : ℝ) + 1 / 2) * h| < h / 2 := lt_of_le_of_lt hcoord hx
  rw [abs_lt] at hlt
  constructor <;> linarith

lemma dist_le_of_mem_dyadicCube {n : ℕ} {h : ℝ} (hh : 0 < h) {z : Fin n → ℤ} {x : E n}
    (hx : x ∈ dyadicCube h z) :
    dist x (dyadicCenter h z) ≤ (n : ℝ) * h := by
  rw [dist_eq_norm]
  apply norm_le_card_mul hh.le
  intro i
  have hi := hx i
  change |x i - ((z i : ℝ) + 1 / 2) * h| ≤ h
  rw [abs_le]
  constructor <;> linarith

lemma dyadicCube_pairwiseDisjoint {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Pairwise fun z1 z2 : Fin n → ℤ => Disjoint (dyadicCube h z1) (dyadicCube h z2) := by
  intro z1 z2 hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  apply hne
  ext i
  have h1 := hx1 i
  have h2 := hx2 i
  have hlt1 : (z1 i : ℝ) < (z2 i : ℝ) + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt h1.1 h2.2) hh.le
  have hlt2 : (z2 i : ℝ) < (z1 i : ℝ) + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt h2.1 h1.2) hh.le
  have hz1 : z1 i < z2 i + 1 := by exact_mod_cast hlt1
  have hz2 : z2 i < z1 i + 1 := by exact_mod_cast hlt2
  omega

lemma measurableSet_dyadicCube {n : ℕ} (h : ℝ) (z : Fin n → ℤ) :
    MeasurableSet (dyadicCube h z) := by
  have heq : dyadicCube h z =
      ⋂ i : Fin n, {x : E n | (z i : ℝ) * h ≤ x i} ∩ {x : E n | x i < ((z i : ℝ) + 1) * h} := by
    ext x; simp [dyadicCube]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable
  · exact measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const

lemma volume_unit_dyadicCube_pos (n : ℕ) :
    0 < volume (dyadicCube (n := n) 1 0) :=
  lt_of_lt_of_le (Metric.measure_ball_pos volume (dyadicCenter 1 0) (by norm_num))
    (measure_mono (ball_subset_dyadicCube 0))

lemma volume_unit_dyadicCube_ne_top (n : ℕ) :
    volume (dyadicCube (n := n) 1 0) ≠ ⊤ := by
  have hsub : dyadicCube (n := n) 1 0 ⊆ closedBall (dyadicCenter 1 0) n := by
    intro x hx
    rw [mem_closedBall]
    simpa using dist_le_of_mem_dyadicCube one_pos hx
  exact (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top).ne

lemma volume_dyadicCube {n : ℕ} {h : ℝ} (hh : 0 < h) (z : Fin n → ℤ) :
    volume (dyadicCube h z) = ENNReal.ofReal (h ^ n) * volume (dyadicCube (n := n) 1 0) := by
  let shift : E n := WithLp.equiv 2 (Fin n → ℝ) |>.symm fun i => (z i : ℝ) * h
  have htrans : dyadicCube h z = (fun x => shift + x) '' dyadicCube h 0 := by
    ext x
    constructor
    · intro hx
      refine ⟨x - shift, ?_, add_sub_cancel shift x⟩
      intro i
      have hi := hx i
      have hsi : shift i = (z i : ℝ) * h := rfl
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul, PiLp.sub_apply]
      rw [hsi]
      constructor <;> linarith
    · rintro ⟨y, hy, rfl⟩ i
      have hi := hy i
      have hsi : shift i = (z i : ℝ) * h := rfl
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul] at hi
      simp only [PiLp.add_apply]
      rw [hsi]
      constructor <;> linarith
  have hvol_trans : volume (dyadicCube h z) = volume (dyadicCube (n := n) h 0) := by
    rw [htrans]
    have himg : (fun x => shift + x) '' dyadicCube h 0 = (fun x => -shift + x) ⁻¹' dyadicCube h 0 := by
      ext x
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨-shift + x, hx, by simp⟩
    rw [himg, measure_preimage_add]
  rw [hvol_trans]
  have hsmul : dyadicCube h 0 = h • dyadicCube (n := n) 1 0 := by
    ext x
    simp only [mem_smul_set]
    constructor
    · intro hx
      refine ⟨h⁻¹ • x, ?_, smul_inv_smul₀ hh.ne' x⟩
      intro i
      have hi := hx i
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul] at hi
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul, PiLp.smul_apply, smul_eq_mul]
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hh.le) hi.1
      · rw [inv_mul_lt_iff₀ hh]; linarith
    · rintro ⟨y, hy, rfl⟩ i
      have hi := hy i
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul] at hi
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul, PiLp.smul_apply, smul_eq_mul]
      constructor
      · exact mul_nonneg hh.le hi.1
      · nlinarith
  rw [hsmul, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hh n)]

lemma mem_dyadicCube_floor {n : ℕ} {h : ℝ} (hh : 0 < h) (x : E n) :
    x ∈ dyadicCube h (fun i => ⌊x i / h⌋) := by
  intro i
  have h1 : (⌊x i / h⌋ : ℝ) ≤ x i / h := Int.floor_le (x i / h)
  have h2 : x i / h < (⌊x i / h⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i / h)
  exact ⟨(le_div_iff₀ hh).mp h1, (div_lt_iff₀ hh).mp h2⟩

/-- Dyadic grid `8^n`-coloring packing lemma: for every open `Ω ⊆ ball (0 : E n) 1`,
there exist finitely many centers `C : Finset (E n)` and a radius `ρ > 0` such that
the closed balls `closedBall c (4 * ρ)` are pairwise disjoint subsets of `Ω` and the
inner balls `ball c ρ` capture at least `δ_n * volume Ω`. -/
lemma exists_disjoint_balls_pack (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ Ω : Set (E n), IsOpen Ω → Ω ⊆ ball (0 : E n) 1 →
        ∃ (C : Finset (E n)) (ρ : ℝ), 0 < ρ ∧
          (∀ c ∈ C, closedBall c (4 * ρ) ⊆ Ω) ∧
          (∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 →
            Disjoint (closedBall c1 (4 * ρ)) (closedBall c2 (4 * ρ))) ∧
          ENNReal.ofReal δ * volume Ω ≤ volume (⋃ c ∈ C, ball c ρ) := by
  let vball : ℝ := (volume (ball (0 : E n) (1 / 2))).toReal
  let vcube : ℝ := (volume (dyadicCube (n := n) 1 0)).toReal
  have hvball_pos : 0 < vball :=
    ENNReal.toReal_pos (volume_ball_half_pos n).ne' (volume_ball_half_ne_top n)
  have hvcube_pos : 0 < vcube :=
    ENNReal.toReal_pos (volume_unit_dyadicCube_pos n).ne' (volume_unit_dyadicCube_ne_top n)
  let δ : ℝ := vball / (2 * (8 : ℝ) ^ n * vcube)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro Ω hΩ_open hΩ_sub
  by_cases hvol0 : volume Ω = 0
  · refine ⟨∅, 1, one_pos, ?_, ?_, ?_⟩ <;> simp [hvol0]
  have hvol_pos : 0 < volume Ω := pos_iff_ne_zero.mpr hvol0
  have hvol_lt_top : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono hΩ_sub) measure_ball_lt_top
  let h : ℕ → ℝ := fun m => (2 : ℝ)⁻¹ ^ m
  have hh_pos : ∀ m, 0 < h m := fun m => by positivity
  let R : ℝ := (n : ℝ) + 4
  let good : ℕ → Set (Fin n → ℤ) :=
    fun m => {z | closedBall (dyadicCenter (h m) z) (R * h m) ⊆ Ω}
  let U : ℕ → Set (E n) := fun m => ⋃ z ∈ good m, dyadicCube (h m) z
  have hU_mono : Monotone U := by
    apply monotone_nat_of_le_succ
    intro m x hx
    rcases mem_iUnion₂.mp hx with ⟨z, hz, hxz⟩
    let z' : Fin n → ℤ := fun i => ⌊x i / h (m + 1)⌋
    have hxz' : x ∈ dyadicCube (h (m + 1)) z' := mem_dyadicCube_floor (hh_pos (m + 1)) x
    refine mem_iUnion₂.mpr ⟨z', ?_, hxz'⟩
    intro y hy
    apply hz
    rw [mem_closedBall] at hy ⊢
    have hhm : h (m + 1) = h m / 2 := by dsimp [h]; rw [pow_succ]; ring
    have hdist_c : dist (dyadicCenter (h (m + 1)) z') (dyadicCenter (h m) z) ≤ (n : ℝ) * (h m / 4) := by
      rw [dist_eq_norm]
      apply norm_le_card_mul (by linarith [hh_pos m])
      intro i
      have hx1 := hxz i
      have hx2 := hxz' i
      have hlt1 : (z' i : ℝ) * (h m / 2) < ((z i : ℝ) + 1) * h m := by
        rw [← hhm]; exact lt_of_le_of_lt hx2.1 hx1.2
      have hlt2 : (z i : ℝ) * h m < ((z' i : ℝ) + 1) * (h m / 2) := by
        rw [← hhm]; exact lt_of_le_of_lt hx1.1 hx2.2
      have hz_lt1 : (z' i : ℝ) < 2 * (z i : ℝ) + 2 :=
        lt_of_mul_lt_mul_right (by linarith : (z' i : ℝ) * (h m / 2) < (2 * (z i : ℝ) + 2) * (h m / 2))
          (by linarith [hh_pos m])
      have hz_lt2 : 2 * (z i : ℝ) < (z' i : ℝ) + 1 :=
        lt_of_mul_lt_mul_right (by linarith : (2 * (z i : ℝ)) * (h m / 2) < ((z' i : ℝ) + 1) * (h m / 2))
          (by linarith [hh_pos m])
      have hi1 : z' i ≤ 2 * z i + 1 := by
        have : z' i < 2 * z i + 2 := by exact_mod_cast hz_lt1
        omega
      have hi2 : 2 * z i ≤ z' i := by
        have : 2 * z i < z' i + 1 := by exact_mod_cast hz_lt2
        omega
      have hr1 : (z' i : ℝ) ≤ 2 * (z i : ℝ) + 1 := by exact_mod_cast hi1
      have hr2 : 2 * (z i : ℝ) ≤ (z' i : ℝ) := by exact_mod_cast hi2
      change |dyadicCenter (h (m + 1)) z' i - dyadicCenter (h m) z i| ≤ h m / 4
      rw [dyadicCenter_apply, dyadicCenter_apply, hhm, abs_le]
      constructor <;> nlinarith [hh_pos m]
    calc dist y (dyadicCenter (h m) z)
        ≤ dist y (dyadicCenter (h (m + 1)) z') +
          dist (dyadicCenter (h (m + 1)) z') (dyadicCenter (h m) z) := dist_triangle _ _ _
      _ ≤ R * h (m + 1) + (n : ℝ) * (h m / 4) := add_le_add hy hdist_c
      _ = ((n : ℝ) + 4) * (h m / 2) + (n : ℝ) * (h m / 4) := by rw [hhm]
      _ ≤ ((n : ℝ) + 4) * h m := by nlinarith [hh_pos m]
  have hU_union : ⋃ m, U m = Ω := by
    apply Subset.antisymm
    · refine iUnion_subset fun m => iUnion₂_subset fun z hz => ?_
      intro x hx
      apply hz
      rw [mem_closedBall]
      have h1 := dist_le_of_mem_dyadicCube (hh_pos m) hx
      have h2 : (n : ℝ) * h m ≤ R * h m := by dsimp [R]; nlinarith [hh_pos m]
      exact h1.trans h2
    · intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hx
      have htend : Tendsto (fun m => (2 * (n : ℝ) + 4) * h m) atTop (𝓝 0) := by
        have h0 : Tendsto h atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        simpa using h0.const_mul (2 * (n : ℝ) + 4)
      obtain ⟨m, hm⟩ := (tendsto_order.mp htend).2 ε hε |> Filter.eventually_atTop.mp
      let z : Fin n → ℤ := fun i => ⌊x i / h m⌋
      refine mem_iUnion.mpr ⟨m, mem_iUnion₂.mpr ⟨z, ?_, mem_dyadicCube_floor (hh_pos m) x⟩⟩
      intro y hy
      apply hball
      rw [Metric.mem_ball]
      rw [mem_closedBall] at hy
      have hdist_x : dist (dyadicCenter (h m) z) x ≤ (n : ℝ) * h m := by
        rw [dist_comm]
        exact dist_le_of_mem_dyadicCube (hh_pos m) (mem_dyadicCube_floor (hh_pos m) x)
      calc dist y x
          ≤ dist y (dyadicCenter (h m) z) + dist (dyadicCenter (h m) z) x := dist_triangle _ _ _
        _ ≤ R * h m + (n : ℝ) * h m := add_le_add hy hdist_x
        _ = (2 * (n : ℝ) + 4) * h m := by dsimp [R]; ring
        _ < ε := hm m le_rfl
  have htend_vol : Tendsto (fun m => volume (U m)) atTop (𝓝 (volume Ω)) := by
    rw [← hU_union]
    exact tendsto_measure_iUnion_atTop hU_mono
  have hhalf_lt : (1 / 2 : ℝ≥0∞) * volume Ω < volume Ω := by
    have h12 : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
    have := ENNReal.mul_lt_mul_right hvol_pos.ne' hvol_lt_top.ne h12
    rw [mul_comm, mul_comm (volume Ω) 1, one_mul] at this
    exact this
  obtain ⟨m, hm_vol⟩ := ((tendsto_order.mp htend_vol).1 _ hhalf_lt).exists
  have hgood_fin : (good m).Finite := by
    obtain ⟨B, hB⟩ := exists_nat_gt (1 / h m + 2)
    have hsub : good m ⊆ Set.univ.pi fun _ : Fin n => (Finset.Icc (-(B : ℤ)) (B : ℤ) : Set ℤ) := by
      intro z hz i _
      have hcΩ : dyadicCenter (h m) z ∈ Ω := hz (mem_closedBall_self (by positivity))
      have hc_norm : ‖dyadicCenter (h m) z‖ < 1 := by
        simpa [Metric.mem_ball] using hΩ_sub hcΩ
      have hcoord : |dyadicCenter (h m) z i| < 1 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (dyadicCenter (h m) z) i)
          hc_norm
      rw [dyadicCenter_apply, abs_mul, abs_of_pos (hh_pos m)] at hcoord
      have hdiv : |(z i : ℝ) + 1 / 2| < 1 / h m := (lt_div_iff₀ (hh_pos m)).mpr hcoord
      rw [abs_lt] at hdiv
      simp only [Finset.mem_coe, Finset.mem_Icc]
      have hle1 : (z i : ℝ) < (B : ℝ) := by linarith
      have hle2 : -(B : ℝ) < (z i : ℝ) := by linarith
      exact ⟨le_of_lt (by exact_mod_cast hle2), le_of_lt (by exact_mod_cast hle1)⟩
    exact (Set.Finite.pi fun _ => (Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet).subset hsub
  let G : Finset (Fin n → ℤ) := hgood_fin.toFinset
  have hU_eq : U m = ⋃ z ∈ G, dyadicCube (h m) z := by
    ext x; simp [U, G]
  have hvol_U : volume (U m) =
      (G.card : ℝ≥0∞) * (ENNReal.ofReal ((h m) ^ n) * volume (dyadicCube (n := n) 1 0)) := by
    rw [hU_eq, measure_biUnion_finset]
    · simp only [volume_dyadicCube (hh_pos m), Finset.sum_const, nsmul_eq_mul]
    · intro z1 _ z2 _ hne
      exact dyadicCube_pairwiseDisjoint (hh_pos m) hne
    · intro z _
      exact measurableSet_dyadicCube (h m) z
  let color : (Fin n → ℤ) → (Fin n → ZMod 8) := fun z i => (z i : ZMod 8)
  have hsum_card : ∑ col : Fin n → ZMod 8, (G.filter fun z => color z = col).card = G.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext z; simp
    · intro c1 _ c2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter] at hz1 hz2
      exact hne (hz1.2.symm.trans hz2.2)
  have hex_col : ∃ col : Fin n → ZMod 8,
      G.card ≤ (8 ^ n) * (G.filter fun z => color z = col).card := by
    by_contra hno
    push Not at hno
    have hcard_col : Fintype.card (Fin n → ZMod 8) = 8 ^ n := by simp [ZMod.card]
    have hsum_lt : (8 ^ n) * (∑ col : Fin n → ZMod 8, (G.filter fun z => color z = col).card) <
        ∑ _col : Fin n → ZMod 8, G.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro col _
      exact hno col
    rw [hsum_card, Finset.sum_const, Finset.card_univ, hcard_col, smul_eq_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨col, hcol⟩ := hex_col
  let F : Finset (Fin n → ℤ) := G.filter fun z => color z = col
  have hcenter_inj : Function.Injective (dyadicCenter (n := n) (h m)) := by
    intro z1 z2 heq
    ext i
    have hi : dyadicCenter (h m) z1 i = dyadicCenter (h m) z2 i := congrArg (fun x => x i) heq
    rw [dyadicCenter_apply, dyadicCenter_apply] at hi
    have h1 : (z1 i : ℝ) + 1 / 2 = (z2 i : ℝ) + 1 / 2 := mul_right_cancel₀ (hh_pos m).ne' hi
    have h2 : (z1 i : ℝ) = (z2 i : ℝ) := by linarith
    exact_mod_cast h2
  let C : Finset (E n) := F.image (dyadicCenter (h m))
  let ρ : ℝ := h m / 2
  have hρ_pos : 0 < ρ := half_pos (hh_pos m)
  refine ⟨C, ρ, hρ_pos, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, hzF, rfl⟩
    have hzG : z ∈ good m := hgood_fin.mem_toFinset.mp (Finset.mem_filter.mp hzF).1
    refine Subset.trans ?_ hzG
    apply closedBall_subset_closedBall
    dsimp [ρ, R]; nlinarith [hh_pos m]
  · intro c1 hc1 c2 hc2 hne
    rcases Finset.mem_image.mp hc1 with ⟨z1, hz1F, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨z2, hz2F, rfl⟩
    have hz_ne : z1 ≠ z2 := fun h => hne (congrArg _ h)
    have hcol1 : color z1 = col := (Finset.mem_filter.mp hz1F).2
    have hcol2 : color z2 = col := (Finset.mem_filter.mp hz2F).2
    have hex_i : ∃ i : Fin n, z1 i ≠ z2 i := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    obtain ⟨i, hi_ne⟩ := hex_i
    have hmod : (z1 i : ZMod 8) = (z2 i : ZMod 8) := congrFun (hcol1.trans hcol2.symm) i
    have hdvd : ((8 : ℕ) : ℤ) ∣ z1 i - z2 i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hmod]
    obtain ⟨k, hk⟩ := hdvd
    have hk_ne : k ≠ 0 := by
      intro hk0; rw [hk0, mul_zero] at hk; exact hi_ne (sub_eq_zero.mp hk)
    have habs_z : (8 : ℝ) ≤ |(z1 i : ℝ) - (z2 i : ℝ)| := by
      have h1 : (8 : ℤ) ≤ |z1 i - z2 i| := by
        rw [hk, abs_mul]
        have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
        norm_num; omega
      exact_mod_cast h1
    have hdist : 8 * h m ≤ dist (dyadicCenter (h m) z1) (dyadicCenter (h m) z2) := by
      rw [dist_eq_norm]
      have hcoord : |dyadicCenter (h m) z1 i - dyadicCenter (h m) z2 i| ≤
          ‖dyadicCenter (h m) z1 - dyadicCenter (h m) z2‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (dyadicCenter (h m) z1 - dyadicCenter (h m) z2) i
      have heq : dyadicCenter (h m) z1 i - dyadicCenter (h m) z2 i =
          ((z1 i : ℝ) - (z2 i : ℝ)) * h m := by
        rw [dyadicCenter_apply, dyadicCenter_apply]; ring
      rw [heq, abs_mul, abs_of_pos (hh_pos m)] at hcoord
      calc 8 * h m ≤ |(z1 i : ℝ) - (z2 i : ℝ)| * h m :=
            mul_le_mul_of_nonneg_right habs_z (hh_pos m).le
        _ ≤ ‖dyadicCenter (h m) z1 - dyadicCenter (h m) z2‖ := hcoord
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_closedBall] at hx1 hx2
    have htri : dist (dyadicCenter (h m) z1) (dyadicCenter (h m) z2) ≤ 4 * ρ + 4 * ρ := by
      calc dist (dyadicCenter (h m) z1) (dyadicCenter (h m) z2)
          ≤ dist (dyadicCenter (h m) z1) x + dist x (dyadicCenter (h m) z2) := dist_triangle _ _ _
        _ = dist x (dyadicCenter (h m) z1) + dist x (dyadicCenter (h m) z2) := by rw [dist_comm]
        _ ≤ 4 * ρ + 4 * ρ := add_le_add hx1 hx2
    dsimp [ρ] at htri
    linarith [hh_pos m]
  · have hdisj_balls : (C : Set (E n)).PairwiseDisjoint (fun c => ball c ρ) := by
      intro c1 hc1 c2 hc2 hne
      rcases Finset.mem_image.mp hc1 with ⟨z1, _, rfl⟩
      rcases Finset.mem_image.mp hc2 with ⟨z2, _, rfl⟩
      have hz_ne : z1 ≠ z2 := fun h => hne (congrArg _ h)
      exact (dyadicCube_pairwiseDisjoint (hh_pos m) hz_ne).mono
        (ball_subset_dyadicCube z1) (ball_subset_dyadicCube z2)
    rw [measure_biUnion_finset hdisj_balls (fun _ _ => measurableSet_ball)]
    have hsum_balls : ∑ c ∈ C, volume (ball c ρ) =
        (C.card : ℝ≥0∞) * (ENNReal.ofReal ((h m) ^ n) * volume (ball (0 : E n) (1 / 2))) := by
      simp only [ρ, volume_ball_scaled n _ (hh_pos m), Finset.sum_const, nsmul_eq_mul]
    rw [hsum_balls, Finset.card_image_of_injective F hcenter_inj]
    -- Compare via toReal (everything is finite!)
    have hvol_rhs_lt : ((F.card : ℝ≥0∞) * (ENNReal.ofReal ((h m) ^ n) * volume (ball (0 : E n) (1 / 2)))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_ball_half_ne_top n))
    have hvol_lhs_lt : ENNReal.ofReal δ * volume Ω ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt_top.ne
    rw [← ENNReal.toReal_le_toReal hvol_lhs_lt hvol_rhs_lt]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    have hU_lt : volume (U m) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (hU_union ▸ subset_iUnion U m)) hvol_lt_top).ne
    have hvol_U_real : (volume (U m)).toReal = (G.card : ℝ) * ((h m) ^ n * vcube) := by
      rw [hvol_U, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    have hm_real : (1 / 2 : ℝ) * (volume Ω).toReal ≤ (volume (U m)).toReal := by
      have hle := (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top (by norm_num) hvol_lt_top.ne) hU_lt).mpr hm_vol.le
      rw [ENNReal.toReal_mul] at hle
      simpa using hle
    have hcol_real : (G.card : ℝ) ≤ (8 : ℝ) ^ n * (F.card : ℝ) := by exact_mod_cast hcol
    have hden_pos : 0 < 2 * (8 : ℝ) ^ n * vcube := by positivity
    change (vball / (2 * (8 : ℝ) ^ n * vcube)) * (volume Ω).toReal ≤
      (F.card : ℝ) * ((h m) ^ n * vball)
    have hstep1 : (1 / 2 : ℝ) * (volume Ω).toReal ≤ (8 : ℝ) ^ n * (F.card : ℝ) * ((h m) ^ n * vcube) := by
      calc (1 / 2 : ℝ) * (volume Ω).toReal
          ≤ (volume (U m)).toReal := hm_real
        _ = (G.card : ℝ) * ((h m) ^ n * vcube) := hvol_U_real
        _ ≤ ((8 : ℝ) ^ n * (F.card : ℝ)) * ((h m) ^ n * vcube) :=
            mul_le_mul_of_nonneg_right hcol_real (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith [hvball_pos]

structure B23Ops (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] where
  move_point : ∀ {O : Set M}, IsOpen O → ∀ {p q : M}, q ∈ connectedComponentIn O p →
    ∃ Φ : SmoothDiffeo (n := n) M, (∀ x ∉ O, Φ.toEquiv x = x) ∧ Φ.toEquiv p = q
  annulus_hit : ∀ (φ : SmoothBall (n := n) M) {r : ℝ}, 0 < r → r < 1 →
    ∀ {q : M}, q ∈ (φ.toOPH '' closedBall (0 : E n) r)ᶜ →
    ∃ a ∈ φ.toOPH '' (ball (0 : E n) 1 \ closedBall (0 : E n) r),
      a ∈ connectedComponentIn (φ.toOPH '' closedBall (0 : E n) r)ᶜ q
  radius_compact : ∀ (φ : SmoothBall (n := n) M) {K : Set M}, IsCompact K →
    K ⊆ φ.toOPH '' ball (0 : E n) 1 → ∀ {r0 : ℝ}, r0 < 1 →
    ∃ r : ℝ, r0 < r ∧ r < 1 ∧ K ⊆ φ.toOPH '' ball (0 : E n) r
  postComp : SmoothDiffeo (n := n) M → SmoothBall (n := n) M → SmoothBall (n := n) M
  postComp_apply : ∀ Φ φ x, (postComp Φ φ).toOPH x = Φ.toEquiv (φ.toOPH x)
  swallow : 2 ≤ n → ∀ (φ : SmoothBall (n := n) M) {r : ℝ}, 0 < r → r < 1 →
    ∀ (ψ : SmoothChart (n := n) M) (C : Finset (E n)) {ρ : ℝ}, 0 < ρ →
    (∀ c ∈ C, closedBall c (4 * ρ) ⊆ ψ.toOPH.target) →
    (∀ c ∈ C, Disjoint (ψ.toOPH.symm '' closedBall c (4 * ρ)) (φ.toOPH '' closedBall (0 : E n) r)) →
    (∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → Disjoint (closedBall c1 (4 * ρ)) (closedBall c2 (4 * ρ))) →
    ∀ {r_min : ℝ}, r_min < 1 →
    ∃ (φ' : SmoothBall (n := n) M) (r' : ℝ),
      max r r_min < r' ∧ r' < 1 ∧
      (∀ x ∈ closedBall (0 : E n) r, φ'.toOPH x = φ.toOPH x) ∧
      (∀ c ∈ C, ψ.toOPH.symm '' closedBall c ρ ⊆ φ'.toOPH '' ball (0 : E n) r')
  pack : ∃ δ : ℝ, 0 < δ ∧
    ∀ Ω : Set (E n), IsOpen Ω → Ω ⊆ ball (0 : E n) 1 →
      ∃ (C : Finset (E n)) (ρ : ℝ), 0 < ρ ∧
        (∀ c ∈ C, closedBall c (4 * ρ) ⊆ Ω) ∧
        (∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 →
          Disjoint (closedBall c1 (4 * ρ)) (closedBall c2 (4 * ρ))) ∧
        ENNReal.ofReal δ * volume Ω ≤ volume (⋃ c ∈ C, ball c ρ)

/-! ### Part 1: Rescaling a chart around a point so `closedBall 0 2 ⊆ target` -/

lemma exists_rescaled_chart_at {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (p : M) :
    ∃ ψ : SmoothChart (n := n) M,
      closedBall (0 : E n) 2 ⊆ ψ.toOPH.target ∧
      p ∈ ψ.toOPH.symm '' ball (0 : E n) 1 := by
  let χ : OpenPartialHomeomorph M (E n) := chartAt (E n) p
  have hp_src : p ∈ χ.source := mem_chart_source (E n) p
  let c : E n := χ p
  have hc_t : c ∈ χ.target := χ.map_source hp_src
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp χ.open_target c hc_t
  let s : ℝ := r / 4
  have hs : 0 < s := by dsimp only [s]; linarith
  -- Affine homeomorphism A : x ↦ s⁻¹ • (x - c), A⁻¹ : y ↦ c + s • y
  let A_eq : E n ≃ E n :=
    { toFun := fun x => s⁻¹ • (x - c)
      invFun := fun y => c + s • y
      left_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hs.ne']
      right_inv := fun y => by simp [smul_smul, inv_mul_cancel₀ hs.ne'] }
  have hA_cd : ContDiff ℝ ∞ (A_eq : E n → E n) :=
    contDiff_const.smul (contDiff_id.sub contDiff_const)
  have hAinv_cd : ContDiff ℝ ∞ (A_eq.symm : E n → E n) :=
    contDiff_const.add (contDiff_id.const_smul s)
  let A_homeo : E n ≃ₜ E n := ⟨A_eq, hA_cd.continuous, hAinv_cd.continuous⟩
  let e : OpenPartialHomeomorph M (E n) := χ.transHomeomorph A_homeo
  have he_cd : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e e.source := by
    intro q hq
    have h1 : ContMDiffWithinAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ χ χ.source q := contMDiffOn_chart q hq
    exact hA_cd.contMDiff.contMDiffAt.comp_contMDiffWithinAt q h1
  have he_inv_cd : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e.symm e.target := by
    intro y hy
    have hy' : A_homeo.symm y ∈ χ.target := by simpa [e] using hy
    exact (contMDiffOn_chart_symm _ hy').comp y hAinv_cd.contMDiff.contMDiffAt.contMDiffWithinAt
      (fun z hz => by simpa [e] using hz)
  refine ⟨⟨e, he_cd, he_inv_cd⟩, ?_, ?_⟩
  · intro y hy
    rw [mem_closedBall_zero_iff] at hy
    change A_homeo.symm y ∈ χ.target
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖(c + s • y) - c‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    dsimp only [s]; nlinarith
  · refine ⟨0, mem_ball_self one_pos, ?_⟩
    change χ.symm (c + s • (0 : E n)) = p
    rw [smul_zero, add_zero]
    exact χ.left_inv hp_src

noncomputable def smoothBall_of_chart {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (ψ : SmoothChart (n := n) M)
    (hball : closedBall (0 : E n) 2 ⊆ ψ.toOPH.target) :
    SmoothBall (n := n) M := by
  let e : OpenPartialHomeomorph (E n) M := ψ.toOPH.symm.restrOpen (ball (0 : E n) 1) isOpen_ball
  have hsub : ball (0 : E n) 1 ⊆ ψ.toOPH.target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans hball
  have hsrc : e.source = ball (0 : E n) 1 := by
    ext x
    simp only [e, OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff]
    exact ⟨fun h => h.2, fun hx => ⟨hsub hx, hx⟩⟩
  refine ⟨e, hsrc, ?_, ?_⟩
  · intro x hx
    rw [hsrc] at hx
    exact (ψ.contMDiffOn_invFun x (hsub hx)).mono (hsrc ▸ hsub)
  · intro p hp
    have hp_src : p ∈ ψ.toOPH.source := by
      have : p ∈ e.target := hp
      simpa [e] using this.1
    have hsub_s : e.target ⊆ ψ.toOPH.source := fun q hq => by simpa [e] using hq.1
    exact (ψ.contMDiffOn_toFun p hp_src).mono hsub_s

/-- Finite atlas of smooth charts on compact connected `M` covering `M` by unit balls,
each defined on `closedBall 0 2`. -/
lemma exists_finite_unit_atlas {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] :
    ∃ (N : ℕ) (_ : 0 < N) (ψ : Fin N → SmoothChart (n := n) M),
      (∀ i, closedBall (0 : E n) 2 ⊆ (ψ i).toOPH.target) ∧
      (⋃ i : Fin N, (ψ i).toOPH.symm '' ball (0 : E n) 1) = univ := by
  choose ch hch_ball hch_mem using fun p : M => exists_rescaled_chart_at (n := n) p
  have hopen : ∀ p : M, IsOpen ((ch p).toOPH.symm '' ball (0 : E n) 1) := by
    intro p
    have hsub : ball (0 : E n) 1 ⊆ (ch p).toOPH.target :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans (hch_ball p)
    have heq : (ch p).toOPH.symm '' ball (0 : E n) 1 =
        (ch p).toOPH.source ∩ (ch p).toOPH ⁻¹' ball (0 : E n) 1 := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(ch p).toOPH.map_target (hsub hx),
          by rw [mem_preimage, (ch p).toOPH.right_inv (hsub hx)]; exact hx⟩
      · rintro ⟨hzs, hzb⟩
        exact ⟨(ch p).toOPH z, hzb, (ch p).toOPH.left_inv hzs⟩
    rw [heq]
    exact (ch p).toOPH.continuousOn_toFun.isOpen_inter_preimage (ch p).toOPH.open_source isOpen_ball
  have hcov : (univ : Set M) ⊆ ⋃ p : M, (ch p).toOPH.symm '' ball (0 : E n) 1 := fun p _ =>
    mem_iUnion.mpr ⟨p, hch_mem p⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M => (ch p).toOPH.symm '' ball (0 : E n) 1) hopen hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨p0⟩ := (inferInstance : Nonempty M)
    have := hs (mem_univ p0)
    rcases mem_iUnion₂.mp this with ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  let eFin : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, hs_ne.card_pos, fun i => ch (eFin i).1, fun i => hch_ball (eFin i).1, ?_⟩
  apply Subset.antisymm (subset_univ _)
  intro p _
  rcases mem_iUnion₂.mp (hs (mem_univ p)) with ⟨q, hqs, hpq⟩
  refine mem_iUnion.mpr ⟨eFin.symm ⟨q, hqs⟩, ?_⟩
  simpa using hpq

/-! ### Part 2: Locally stationary limit chart `OpenPartialHomeomorph M (E n)` -/

lemma limit_chart_of_nested_balls {n : ℕ} {M : Type*} [TopologicalSpace M] [Nonempty M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (φ : ℕ → SmoothBall (n := n) M) (r : ℕ → ℝ)
    (_hr_pos : ∀ k, 0 < r k) (hr_lt : ∀ k, r k < 1) (hr_mono : ∀ k, r k < r (k + 1))
    (hr_tend : Tendsto r atTop (𝓝 1))
    (hstat : ∀ k, ∀ x ∈ closedBall (0 : E n) (r k), (φ (k + 1)).toOPH x = (φ k).toOPH x) :
    ∃ e : OpenPartialHomeomorph M (E n),
      e.source = (⋃ k : ℕ, (φ k).toOPH '' ball (0 : E n) (r k)) ∧
      e.target = ball (0 : E n) 1 ∧
      IsConnected e.target ∧
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e.symm e.target := by
  have hr_strict : StrictMono r := strictMono_nat_of_lt_succ hr_mono
  have hstat_le : ∀ {k l : ℕ}, k ≤ l → ∀ x ∈ closedBall (0 : E n) (r k),
      (φ l).toOPH x = (φ k).toOPH x := by
    intro k l hkl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    clear hkl
    induction d with
    | zero => intro x _; rfl
    | succ d ih =>
      intro x hx
      have hx' : x ∈ closedBall (0 : E n) (r (k + d)) :=
        closedBall_subset_closedBall (hr_strict.monotone (Nat.le_add_right k d)) hx
      rw [← add_assoc, hstat (k + d) x hx', ih x hx]
  let W : Set M := ⋃ k : ℕ, (φ k).toOPH '' ball (0 : E n) (r k)
  have hUk_open : ∀ k, IsOpen ((φ k).toOPH '' ball (0 : E n) (r k)) := by
    intro k
    have hsub : ball (0 : E n) (r k) ⊆ (φ k).toOPH.source := by
      rw [(φ k).source_eq]; exact ball_subset_ball (hr_lt k).le
    have heq : (φ k).toOPH '' ball (0 : E n) (r k) =
        (φ k).toOPH.target ∩ (φ k).toOPH.symm ⁻¹' ball (0 : E n) (r k) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(φ k).toOPH.map_source (hsub hx),
          by rw [mem_preimage, (φ k).toOPH.left_inv (hsub hx)]; exact hx⟩
      · rintro ⟨hpt, hpb⟩
        exact ⟨(φ k).toOPH.symm p, hpb, (φ k).toOPH.right_inv hpt⟩
    rw [heq]
    exact (φ k).toOPH.continuousOn_invFun.isOpen_inter_preimage (φ k).toOPH.open_target isOpen_ball
  have hW_open : IsOpen W := isOpen_iUnion hUk_open
  classical
  have hex_k : ∀ x ∈ ball (0 : E n) 1, ∃ k : ℕ, x ∈ ball (0 : E n) (r k) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hr_tend).1 ‖x‖ hx).exists
    exact ⟨k, mem_ball_zero_iff.mpr hk⟩
  let p0 : M := Classical.arbitrary M
  let bwd : E n → M := fun x =>
    if hx : x ∈ ball (0 : E n) 1 then (φ (hex_k x hx).choose).toOPH x else p0
  have hbwd_eq : ∀ k, ∀ x ∈ ball (0 : E n) (r k), bwd x = (φ k).toOPH x := by
    intro k x hx
    have hx1 : x ∈ ball (0 : E n) 1 := ball_subset_ball (hr_lt k).le hx
    dsimp only [bwd]
    rw [dif_pos hx1]
    let k' := (hex_k x hx1).choose
    have hxk' : x ∈ ball (0 : E n) (r k') := (hex_k x hx1).choose_spec
    let m := max k k'
    have h1 := hstat_le (le_max_right k k') x (ball_subset_closedBall hxk')
    have h2 := hstat_le (le_max_left k k') x (ball_subset_closedBall hx)
    exact h1.symm.trans h2
  let fwd : M → E n := fun p =>
    if hp : p ∈ W then (φ (mem_iUnion.mp hp).choose).toOPH.symm p else 0
  have hfwd_eq : ∀ k, ∀ p ∈ (φ k).toOPH '' ball (0 : E n) (r k), fwd p = (φ k).toOPH.symm p := by
    intro k p hp
    have hpW : p ∈ W := mem_iUnion.mpr ⟨k, hp⟩
    dsimp only [fwd]
    rw [dif_pos hpW]
    let k' := (mem_iUnion.mp hpW).choose
    have hpk' : p ∈ (φ k').toOPH '' ball (0 : E n) (r k') := (mem_iUnion.mp hpW).choose_spec
    rcases hp with ⟨x, hx, rfl⟩
    rcases hpk' with ⟨y, hy, hyx⟩
    let m := max k k'
    have hxm : (φ m).toOPH x = (φ k).toOPH x :=
      hstat_le (le_max_left k k') x (ball_subset_closedBall hx)
    have hym : (φ m).toOPH y = (φ k').toOPH y :=
      hstat_le (le_max_right k k') y (ball_subset_closedBall hy)
    have hxy : y = x := (φ m).toOPH.injOn
      (by rw [(φ m).source_eq]; exact ball_subset_ball (hr_lt k').le hy)
      (by rw [(φ m).source_eq]; exact ball_subset_ball (hr_lt k).le hx)
      (hym.trans (hyx.trans hxm.symm))
    have h1 : (φ k').toOPH.symm ((φ k).toOPH x) = y := by
      rw [← hyx, (φ k').toOPH.left_inv (by rw [(φ k').source_eq]; exact ball_subset_ball (hr_lt k').le hy)]
    have h2 : (φ k).toOPH.symm ((φ k).toOPH x) = x :=
      (φ k).toOPH.left_inv (by rw [(φ k).source_eq]; exact ball_subset_ball (hr_lt k).le hx)
    rw [h1, h2, hxy]
  have hmap_src : MapsTo fwd W (ball (0 : E n) 1) := by
    intro p hp
    rcases mem_iUnion.mp hp with ⟨k, x, hx, rfl⟩
    rw [hfwd_eq k _ ⟨x, hx, rfl⟩,
      (φ k).toOPH.left_inv (by rw [(φ k).source_eq]; exact ball_subset_ball (hr_lt k).le hx)]
    exact ball_subset_ball (hr_lt k).le hx
  have hmap_tgt : MapsTo bwd (ball (0 : E n) 1) W := by
    intro x hx
    obtain ⟨k, hxk⟩ := hex_k x hx
    rw [hbwd_eq k x hxk]
    exact mem_iUnion.mpr ⟨k, x, hxk, rfl⟩
  have hleft : LeftInvOn bwd fwd W := by
    intro p hp
    rcases mem_iUnion.mp hp with ⟨k, x, hx, rfl⟩
    rw [hfwd_eq k _ ⟨x, hx, rfl⟩,
      (φ k).toOPH.left_inv (by rw [(φ k).source_eq]; exact ball_subset_ball (hr_lt k).le hx),
      hbwd_eq k x hx]
  have hright : RightInvOn bwd fwd (ball (0 : E n) 1) := by
    intro x hx
    obtain ⟨k, hxk⟩ := hex_k x hx
    rw [hbwd_eq k x hxk, hfwd_eq k _ ⟨x, hxk, rfl⟩,
      (φ k).toOPH.left_inv (by rw [(φ k).source_eq]; exact ball_subset_ball (hr_lt k).le hxk)]
  have hfwd_cd : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ fwd W := by
    intro p hp
    rcases mem_iUnion.mp hp with ⟨k, hpk⟩
    have hev : fwd =ᶠ[𝓝 p] (φ k).toOPH.symm := by
      filter_upwards [(hUk_open k).mem_nhds hpk] with q hq
      exact hfwd_eq k q hq
    have hp_t : p ∈ (φ k).toOPH.target := by
      rcases hpk with ⟨x, hx, rfl⟩
      exact (φ k).toOPH.map_source (by rw [(φ k).source_eq]; exact ball_subset_ball (hr_lt k).le hx)
    have hcd_at : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (φ k).toOPH.symm p :=
      ((φ k).contMDiffOn_invFun p hp_t).contMDiffAt ((φ k).toOPH.open_target.mem_nhds hp_t)
    exact (hcd_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hbwd_cd : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ bwd (ball (0 : E n) 1) := by
    intro x hx
    obtain ⟨k, hxk⟩ := hex_k x hx
    have hev : bwd =ᶠ[𝓝 x] (φ k).toOPH := by
      filter_upwards [isOpen_ball.mem_nhds hxk] with y hy
      exact hbwd_eq k y hy
    have hx_s : x ∈ (φ k).toOPH.source := by
      rw [(φ k).source_eq]; exact ball_subset_ball (hr_lt k).le hxk
    have hcd_at : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (φ k).toOPH x :=
      ((φ k).contMDiffOn_toFun x hx_s).contMDiffAt ((φ k).toOPH.open_source.mem_nhds hx_s)
    exact (hcd_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  let e : OpenPartialHomeomorph M (E n) :=
    { toFun := fwd
      invFun := bwd
      source := W
      target := ball (0 : E n) 1
      map_source' := hmap_src
      map_target' := hmap_tgt
      left_inv' := hleft
      right_inv' := hright
      open_source := hW_open
      open_target := isOpen_ball
      continuousOn_toFun := hfwd_cd.continuousOn
      continuousOn_invFun := hbwd_cd.continuousOn }
  have hconn : IsConnected (ball (0 : E n) 1) :=
    ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball (0 : E n) 1).isPreconnected⟩
  exact ⟨e, rfl, rfl, hconn, hfwd_cd, hbwd_cd⟩

/-! ### Part 3: Hausdorff measure zero reduction via finite atlas & immersion smoothness -/

lemma hausdorffMeasure_eq_zero_of_volume_eq_zero {n : ℕ} {A : Set (E n)} (hA : volume A = 0) :
    Measure.hausdorffMeasure (n : ℝ) A = 0 := by
  let e : (Fin n → ℝ) ≃L[ℝ] E n := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hpre_vol : volume (e ⁻¹' A) = 0 := by
    have hmeas : NullMeasurableSet A volume := NullMeasurableSet.of_null hA
    rw [hmp.measure_preimage hmeas, hA]
  have hpre_haus : Measure.hausdorffMeasure (n : ℝ) (e ⁻¹' A) = 0 := by
    have hpi : (Measure.hausdorffMeasure ((Fintype.card (Fin n) : ℕ) : ℝ) : Measure (Fin n → ℝ)) = volume :=
      hausdorffMeasure_pi_real
    rw [Fintype.card_fin] at hpi
    rw [hpi, hpre_vol]
  have himg : e '' (e ⁻¹' A) = A := e.surjective.image_preimage A
  have hlip := e.lipschitz
  have hle : Measure.hausdorffMeasure (n : ℝ) (e '' (e ⁻¹' A)) ≤
      (‖(e : (Fin n → ℝ) →L[ℝ] E n)‖₊ : ℝ≥0∞) ^ (n : ℝ) *
        Measure.hausdorffMeasure (n : ℝ) (e ⁻¹' A) :=
    (hlip.lipschitzOnWith (s := e ⁻¹' A)).hausdorffMeasure_image_le (Nat.cast_nonneg n)
  rw [himg, hpre_haus, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

lemma hausdorffMeasure_eq_zero_of_chart_volume_zero {n m : ℕ} {M : Set (E m)}
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (himm : Manifold.IsImmersion 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (Subtype.val : M → E m))
    {N : ℕ} (ψ : Fin N → SmoothChart (n := n) M)
    (hball : ∀ i, closedBall (0 : E n) 2 ⊆ (ψ i).toOPH.target)
    (hcov : (⋃ i : Fin N, (ψ i).toOPH.symm '' ball (0 : E n) 1) = univ)
    {S : Set M}
    (hzero : ∀ i : Fin N, volume ((ψ i).toOPH.symm ⁻¹' S ∩ ball (0 : E n) 1) = 0) :
    Measure.hausdorffMeasure (n : ℝ) ((Subtype.val : M → E m) '' S) = 0 := by
  have hval_cd : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (Subtype.val : M → E m) := himm.contMDiff
  have hS_sub : (Subtype.val : M → E m) '' S ⊆
      ⋃ i : Fin N, ((Subtype.val : M → E m) ∘ (ψ i).toOPH.symm) ''
        ((ψ i).toOPH.symm ⁻¹' S ∩ ball (0 : E n) 1) := by
    rintro _ ⟨p, hpS, rfl⟩
    have hp_cov : p ∈ ⋃ i : Fin N, (ψ i).toOPH.symm '' ball (0 : E n) 1 := by
      rw [hcov]; trivial
    rcases mem_iUnion.mp hp_cov with ⟨i, x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨i, x, ⟨hpS, hx⟩, rfl⟩
  refine measure_mono_null hS_sub (measure_iUnion_null fun i => ?_)
  let f : E n → E m := Subtype.val ∘ (ψ i).toOPH.symm
  have hf_cd : ContDiffOn ℝ ∞ f (ball (0 : E n) 2) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hsub : ball (0 : E n) 2 ⊆ (ψ i).toOPH.target := ball_subset_closedBall.trans (hball i)
    exact hval_cd.comp_contMDiffOn ((ψ i).contMDiffOn_invFun.mono hsub)
  have hf_diff : ∀ x ∈ closedBall (0 : E n) 1, DifferentiableAt ℝ f x := fun x hx =>
    (hf_cd x (closedBall_subset_ball (by norm_num) hx)).differentiableWithinAt (by simp) |>.differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hx))
  have hf_fderiv_cont : ContinuousOn (fderiv ℝ f) (closedBall (0 : E n) 1) := by
    have h1 : ContinuousOn (fderivWithin ℝ f (ball (0 : E n) 2)) (ball (0 : E n) 2) :=
      hf_cd.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by simp)
    refine (h1.mono (closedBall_subset_ball (by norm_num))).congr fun x hx => ?_
    exact (fderivWithin_of_isOpen isOpen_ball (closedBall_subset_ball (by norm_num) hx)).symm
  obtain ⟨K0, hK0⟩ := (isCompact_closedBall (0 : E n) 1).exists_bound_of_continuousOn hf_fderiv_cont
  let K : NNReal := Real.toNNReal (max K0 0)
  have hlip : LipschitzOnWith K f (closedBall (0 : E n) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (convex_closedBall (0 : E n) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hf_diff z hz).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => (hK0 z hz).trans (le_max_left _ _)) hy hx
  let A : Set (E n) := (ψ i).toOPH.symm ⁻¹' S ∩ ball (0 : E n) 1
  have hA_sub : A ⊆ closedBall (0 : E n) 1 := inter_subset_right.trans ball_subset_closedBall
  have hlip_A : LipschitzOnWith K f A := hlip.mono hA_sub
  have hle := hlip_A.hausdorffMeasure_image_le (Nat.cast_nonneg n)
  rw [hausdorffMeasure_eq_zero_of_volume_eq_zero (hzero i), mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-! ### Part 4: Dimension cases `n = 0`, `n = 1`, `n ≥ 2` -/

lemma solve_dim_zero {m : ℕ} (M : Set (E m)) [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E 0) M] [IsManifold 𝓘(ℝ, E 0) ∞ M] :
    ∃ e : OpenPartialHomeomorph M (E 0),
      IsConnected e.target ∧
      ContMDiffOn 𝓘(ℝ, E 0) 𝓘(ℝ, E 0) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E 0) 𝓘(ℝ, E 0) ∞ e.symm e.target ∧
      Measure.hausdorffMeasure ((0 : ℕ) : ℝ) ((Subtype.val : M → E m) '' e.sourceᶜ) = 0 := by
  obtain ⟨p0⟩ := (inferInstance : Nonempty M)
  have hsing_open : ∀ p : M, IsOpen ({p} : Set M) := by
    intro p
    let χ := chartAt (E 0) p
    have hp_s : p ∈ χ.source := mem_chart_source (E 0) p
    have heq : ({p} : Set M) = χ.source := by
      ext q
      constructor
      · rintro rfl; exact hp_s
      · intro hq
        have h0 : χ q = χ p := Subsingleton.elim _ _
        exact χ.injOn hq hp_s h0
    rw [heq]; exact χ.open_source
  have hsing_closed : IsClosed ({p0} : Set M) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro q hq
    exact ⟨{q}, fun z hz hzp => hq (hz ▸ hzp), hsing_open q, rfl⟩
  have huniv : ({p0} : Set M) = univ :=
    (isClopen_iff.mp ⟨hsing_closed, hsing_open p0⟩).resolve_left (singleton_nonempty p0).ne_empty
  let e : OpenPartialHomeomorph M (E 0) := chartAt (E 0) p0
  have he_src : e.source = univ := by
    apply Subset.antisymm (subset_univ _)
    rw [← huniv, singleton_subset_iff]
    exact mem_chart_source (E 0) p0
  have he_tgt : e.target = {e p0} := by
    ext y
    constructor
    · intro _; exact Subsingleton.elim _ _
    · rintro rfl; exact e.map_source (mem_chart_source (E 0) p0)
  refine ⟨e, ?_, contMDiffOn_chart, contMDiffOn_chart_symm, ?_⟩
  · rw [he_tgt]; exact isConnected_singleton
  · rw [he_src, compl_univ, image_empty, measure_empty]

lemma solve_dim_one {m : ℕ} (M : Set (E m)) [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E 1) M] [IsManifold 𝓘(ℝ, E 1) ∞ M]
    (himm : Manifold.IsImmersion 𝓘(ℝ, E 1) 𝓘(ℝ, E m) ∞ (Subtype.val : M → E m))
    (ops : B23Ops 1 M) :
    ∃ e : OpenPartialHomeomorph M (E 1),
      IsConnected e.target ∧
      ContMDiffOn 𝓘(ℝ, E 1) 𝓘(ℝ, E 1) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E 1) 𝓘(ℝ, E 1) ∞ e.symm e.target ∧
      Measure.hausdorffMeasure ((1 : ℕ) : ℝ) ((Subtype.val : M → E m) '' e.sourceᶜ) = 0 := by
  obtain ⟨N, hN, ψ, hψ_ball, hψ_cov⟩ := exists_finite_unit_atlas (n := 1) (M := M)
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq M
  let φ0 : SmoothBall (n := 1) M := smoothBall_of_chart (ψ ⟨0, hN⟩) (hψ_ball ⟨0, hN⟩)
  -- One step: swallow d k into φ_{k+1} '' ball 0 r_{k+1} while fixing closedBall 0 r_k
  have hstep : ∀ (k : ℕ) (φ : SmoothBall (n := 1) M) (r : ℝ), 0 < r → r < 1 →
      ∃ (φ' : SmoothBall (n := 1) M) (r' : ℝ),
        max r (1 - 1 / ((k : ℝ) + 3)) < r' ∧ r' < 1 ∧
        (∀ x ∈ closedBall (0 : E 1) r, φ'.toOPH x = φ.toOPH x) ∧
        d k ∈ φ'.toOPH '' ball (0 : E 1) r' := by
    intro k φ r hr0 hr1
    let rmin : ℝ := max r (1 - 1 / ((k : ℝ) + 3))
    have hrmin_lt : rmin < 1 := max_lt hr1 (by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
      linarith)
    by_cases hmem : d k ∈ φ.toOPH '' closedBall (0 : E 1) r
    · let r' : ℝ := (rmin + 1) / 2
      have hr'_gt : rmin < r' := by dsimp only [r']; linarith
      have hr'_lt : r' < 1 := by dsimp only [r']; linarith
      refine ⟨φ, r', hr'_gt, hr'_lt, fun _ _ => rfl, ?_⟩
      rcases hmem with ⟨x, hx, hxeq⟩
      refine ⟨x, ?_, hxeq⟩
      exact closedBall_subset_ball (lt_of_le_of_lt (le_max_left _ _) hr'_gt) hx
    · have hdkO : d k ∈ (φ.toOPH '' closedBall (0 : E 1) r)ᶜ := hmem
      obtain ⟨a, ha_ann, ha_conn⟩ := ops.annulus_hit φ hr0 hr1 hdkO
      have hK_closed : IsClosed (φ.toOPH '' closedBall (0 : E 1) r) :=
        ((isCompact_closedBall (0 : E 1) r).image_of_continuousOn
          (φ.toOPH.continuousOn_toFun.mono
            (by rw [φ.source_eq]; exact closedBall_subset_ball hr1))).isClosed
      obtain ⟨Φ, hΦ_fix, hΦ_move⟩ := ops.move_point hK_closed.isOpen_compl
        ((connectedComponentIn_eq ha_conn).symm ▸ mem_connectedComponentIn hdkO)
      let φ' : SmoothBall (n := 1) M := ops.postComp Φ φ
      have hdk_in : ({d k} : Set M) ⊆ φ'.toOPH '' ball (0 : E 1) 1 := by
        rw [singleton_subset_iff]
        rcases ha_ann with ⟨u, hu, rfl⟩
        exact ⟨u, hu.1, by rw [ops.postComp_apply, hΦ_move]⟩
      obtain ⟨r', hr'_gt, hr'_lt, hr'_sub⟩ :=
        ops.radius_compact φ' isCompact_singleton hdk_in hrmin_lt
      refine ⟨φ', r', hr'_gt, hr'_lt, fun x hx => ?_, hr'_sub rfl⟩
      rw [ops.postComp_apply]
      exact hΦ_fix _ (fun h => h ⟨x, hx, rfl⟩)
  -- Build recursive sequence (φ_k, r_k)
  let State := { p : SmoothBall (n := 1) M × ℝ // 0 < p.2 ∧ p.2 < 1 }
  let stepFn : ℕ → State → State := fun k st =>
    let h := hstep k st.1.1 st.1.2 st.2.1 st.2.2
    ⟨(h.choose, h.choose_spec.choose),
      lt_trans st.2.1 (lt_of_le_of_lt (le_max_left _ _) h.choose_spec.choose_spec.1),
      h.choose_spec.choose_spec.2.1⟩
  let seq : ℕ → State := Nat.rec ⟨(φ0, 1 / 2), by norm_num, by norm_num⟩ stepFn
  let φseq : ℕ → SmoothBall (n := 1) M := fun k => (seq k).1.1
  let rseq : ℕ → ℝ := fun k => (seq k).1.2
  have hr_pos : ∀ k, 0 < rseq k := fun k => (seq k).2.1
  have hr_lt : ∀ k, rseq k < 1 := fun k => (seq k).2.2
  have hstep_spec : ∀ k,
      max (rseq k) (1 - 1 / ((k : ℝ) + 3)) < rseq (k + 1) ∧
      (∀ x ∈ closedBall (0 : E 1) (rseq k), (φseq (k + 1)).toOPH x = (φseq k).toOPH x) ∧
      d k ∈ (φseq (k + 1)).toOPH '' ball (0 : E 1) (rseq (k + 1)) := by
    intro k
    have hs := (hstep k (φseq k) (rseq k) (hr_pos k) (hr_lt k)).choose_spec.choose_spec
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  have hr_mono : ∀ k, rseq k < rseq (k + 1) := fun k =>
    lt_of_le_of_lt (le_max_left _ _) (hstep_spec k).1
  have hr_tend : Tendsto rseq atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ => 1 - 1 / ((k : ℝ) + 2))
      (h := fun _ => (1 : ℝ))
    · have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have heq : (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
            (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
          ext k; push_cast; ring
        rw [heq]
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub h0
    · exact tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
      have h1 : 1 - 1 / ((j : ℝ) + 3) < rseq (j + 1) :=
        lt_of_le_of_lt (le_max_right _ _) (hstep_spec j).1
      have h2 : ((j + 1 : ℕ) : ℝ) + 2 = (j : ℝ) + 3 := by push_cast; ring
      rw [h2]; exact h1.le
    · exact Eventually.of_forall fun k => (hr_lt k).le
  obtain ⟨e, he_src, he_tgt, he_conn, he_cd, he_inv_cd⟩ :=
    limit_chart_of_nested_balls φseq rseq hr_pos hr_lt hr_mono hr_tend (fun k => (hstep_spec k).2.1)
  have hW_dense : Dense e.source := by
    rw [dense_iff_closure_eq]
    have hd_sub : range d ⊆ e.source := by
      rintro _ ⟨k, rfl⟩
      rw [he_src]
      exact mem_iUnion.mpr ⟨k + 1, (hstep_spec k).2.2⟩
    exact Subset.antisymm (subset_univ _) (hd_dense.closure_eq ▸ closure_mono hd_sub)
  have hW_conn : IsConnected e.source := by
    have himg : e.symm '' e.target = e.source := e.symm.image_source_eq_target
    rw [← himg]
    exact he_conn.image e.symm e.continuousOn_invFun
  -- In every chart ψ i, the complement e.sourceᶜ has at most 1 point in (ψ i).symm '' ball 0 1!
  have hcard_le_one : ∀ i : Fin N, ((ψ i).toOPH.symm ⁻¹' e.sourceᶜ ∩ ball (0 : E 1) 1).Subsingleton := by
    intro i x1 hx1 x2 hx2
    by_contra hne
    -- Compare coordinates x1 0 and x2 0
    have hcoord_ne : x1 0 ≠ x2 0 := by
      intro h0; apply hne; ext j; fin_cases j; exact h0
    -- WLOG t1 < t2 via helper
    have hcontra : ∀ a b : E 1,
        a ∈ (ψ i).toOPH.symm ⁻¹' e.sourceᶜ ∩ ball (0 : E 1) 1 →
        b ∈ (ψ i).toOPH.symm ⁻¹' e.sourceᶜ ∩ ball (0 : E 1) 1 →
        a 0 < b 0 → False := by
      intro a b ha hb hab
      let t1 : ℝ := a 0
      let t2 : ℝ := b 0
      let I_e : Set (E 1) := {x : E 1 | t1 < x 0 ∧ x 0 < t2}
      let J_e : Set (E 1) := {x : E 1 | t1 ≤ x 0 ∧ x 0 ≤ t2}
      have ha1 : |t1| < 1 := by
        have h := mem_ball_zero_iff.mp ha.2
        have hc := PiLp.norm_apply_le a 0
        simpa [Real.norm_eq_abs, t1] using lt_of_le_of_lt hc h
      have hb1 : |t2| < 1 := by
        have h := mem_ball_zero_iff.mp hb.2
        have hc := PiLp.norm_apply_le b 0
        simpa [Real.norm_eq_abs, t2] using lt_of_le_of_lt hc h
      have hJ_sub : J_e ⊆ ball (0 : E 1) 1 := by
        intro x hx
        rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
        rw [abs_lt] at ha1 hb1 ⊢
        constructor <;> linarith [hx.1, hx.2]
      have hJ_tgt : J_e ⊆ (ψ i).toOPH.target :=
        hJ_sub.trans ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans (hψ_ball i))
      have hI_open_e : IsOpen I_e :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
      have hJ_comp : IsCompact J_e := by
        have heq : J_e = (WithLp.equiv 2 (Fin 1 → ℝ)).symm ''
            (Set.univ.pi fun _ : Fin 1 => Icc t1 t2) := by
          ext x
          constructor
          · intro hx
            refine ⟨fun _ => x 0, fun j _ => by fin_cases j; exact hx, ?_⟩
            ext j; fin_cases j; rfl
          · rintro ⟨v, hv, rfl⟩
            exact hv 0 (mem_univ 0)
        rw [heq]
        exact (isCompact_univ_pi fun _ => isCompact_Icc).image
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
      let I_M : Set M := (ψ i).toOPH.symm '' I_e
      let J_M : Set M := (ψ i).toOPH.symm '' J_e
      have hI_sub_J : I_e ⊆ J_e := fun x hx => ⟨hx.1.le, hx.2.le⟩
      have hI_open_M : IsOpen I_M := by
        have heq : I_M = (ψ i).toOPH.source ∩ (ψ i).toOPH ⁻¹' I_e := by
          ext p
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨(ψ i).toOPH.map_target (hJ_tgt (hI_sub_J hx)),
              by rw [mem_preimage, (ψ i).toOPH.right_inv (hJ_tgt (hI_sub_J hx))]; exact hx⟩
          · rintro ⟨hps, hpi⟩
            exact ⟨(ψ i).toOPH p, hpi, (ψ i).toOPH.left_inv hps⟩
        rw [heq]
        exact (ψ i).toOPH.continuousOn_toFun.isOpen_inter_preimage (ψ i).toOPH.open_source hI_open_e
      have hJ_closed_M : IsClosed J_M :=
        (hJ_comp.image_of_continuousOn ((ψ i).toOPH.continuousOn_invFun.mono hJ_tgt)).isClosed
      -- Show e.source ⊆ I_M ∪ J_Mᶜ (since J_M \ I_M = {ψ.symm a, ψ.symm b} ⊆ e.sourceᶜ!)
      have hW_cov : e.source ⊆ I_M ∪ J_Mᶜ := by
        intro p hp
        by_cases hpJ : p ∈ J_M
        · rcases hpJ with ⟨x, hxJ, rfl⟩
          by_cases hxI : x ∈ I_e
          · exact Or.inl ⟨x, hxI, rfl⟩
          · exfalso
            have hxab : x = a ∨ x = b := by
              have h1 : x 0 = t1 ∨ x 0 = t2 := by
                have := hxJ.1; have := hxJ.2
                by_contra hne'
                push Not at hne'
                exact hxI ⟨lt_of_le_of_ne hxJ.1 (Ne.symm hne'.1), lt_of_le_of_ne hxJ.2 hne'.2⟩
              rcases h1 with h1 | h1
              · left; ext j; fin_cases j; exact h1
              · right; ext j; fin_cases j; exact h1
            rcases hxab with rfl | rfl
            · exact ha.1 hp
            · exact hb.1 hp
        · exact Or.inr hpJ
      -- I_M is nonempty open ⇒ meets dense e.source!
      have hI_ne : I_M.Nonempty := by
        let mid : E 1 := WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => (t1 + t2) / 2)
        refine ⟨(ψ i).toOPH.symm mid, mid, ?_, rfl⟩
        change t1 < (t1 + t2) / 2 ∧ (t1 + t2) / 2 < t2
        constructor <;> linarith
      have hW_I_ne : (e.source ∩ I_M).Nonempty :=
        inter_comm I_M e.source ▸ hW_dense.inter_open_nonempty I_M hI_open_M hI_ne
      -- J_Mᶜ is nonempty open (contains ψ.symm (t1 - ε)) ⇒ meets dense e.source!
      have hJc_ne : J_Mᶜ.Nonempty := by
        let out_e : E 1 := WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => (t1 - 1) / 2)
        have hout_ball : out_e ∈ ball (0 : E 1) 1 := by
          rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
            Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
          change |(t1 - 1) / 2| < 1
          rw [abs_lt] at ha1 ⊢
          constructor <;> linarith
        have hout_tgt : out_e ∈ (ψ i).toOPH.target :=
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans (hψ_ball i) hout_ball
        refine ⟨(ψ i).toOPH.symm out_e, ?_⟩
        rintro ⟨x, hxJ, hx_eq⟩
        have heq : x = out_e := by
          have := congrArg (ψ i).toOPH hx_eq
          rwa [(ψ i).toOPH.right_inv (hJ_tgt hxJ), (ψ i).toOPH.right_inv hout_tgt] at this
        have hcoord : x 0 = (t1 - 1) / 2 := congrArg (fun z : E 1 => z 0) heq
        rw [abs_lt] at ha1
        linarith [hxJ.1]
      have hW_Jc_ne : (e.source ∩ J_Mᶜ).Nonempty :=
        inter_comm J_Mᶜ e.source ▸ hW_dense.inter_open_nonempty J_Mᶜ hJ_closed_M.isOpen_compl hJc_ne
      obtain ⟨z, _, hzI, hzJc⟩ := hW_conn.isPreconnected I_M J_Mᶜ hI_open_M
        hJ_closed_M.isOpen_compl hW_cov hW_I_ne hW_Jc_ne
      exact hzJc (image_mono hI_sub_J hzI)
    rcases lt_or_gt_of_ne hcoord_ne with hlt | hgt
    · exact hcontra x1 x2 hx1 hx2 hlt
    · exact hcontra x2 x1 hx2 hx1 hgt
  refine ⟨e, he_conn, he_cd, he_inv_cd, ?_⟩
  apply hausdorffMeasure_eq_zero_of_chart_volume_zero himm ψ hψ_ball hψ_cov
  intro i
  exact (hcard_le_one i).finite.measure_zero volume

lemma solve_dim_ge_two {n m : ℕ} (hn : 2 ≤ n) (M : Set (E m)) [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (himm : Manifold.IsImmersion 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (Subtype.val : M → E m))
    (ops : B23Ops n M) :
    ∃ e : OpenPartialHomeomorph M (E n),
      IsConnected e.target ∧
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e.symm e.target ∧
      Measure.hausdorffMeasure (n : ℝ) ((Subtype.val : M → E m) '' e.sourceᶜ) = 0 := by
  obtain ⟨N, hN, ψ, hψ_ball, hψ_cov⟩ := exists_finite_unit_atlas (n := n) (M := M)
  obtain ⟨δ0, hδ0_pos, hpack⟩ := ops.pack
  let δ : ℝ := min δ0 (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ0_pos (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_δ0 : δ ≤ δ0 := min_le_left _ _
  let φ0 : SmoothBall (n := n) M := smoothBall_of_chart (ψ ⟨0, hN⟩) (hψ_ball ⟨0, hN⟩)
  -- Remaining open set in chart i
  let Ωof : SmoothBall (n := n) M → ℝ → Fin N → Set (E n) := fun φ r i =>
    (ψ i).toOPH.symm ⁻¹' (φ.toOPH '' closedBall (0 : E n) r)ᶜ ∩ ball (0 : E n) 1
  let RemVol : SmoothBall (n := n) M → ℝ → ℝ := fun φ r =>
    ∑ i : Fin N, (volume (Ωof φ r i)).toReal
  have hΩ_open : ∀ (φ : SmoothBall (n := n) M) (r : ℝ), 0 < r → r < 1 →
      ∀ i : Fin N, IsOpen (Ωof φ r i) := by
    intro φ r _ hr1 i
    have hK_closed : IsClosed (φ.toOPH '' closedBall (0 : E n) r) :=
      ((isCompact_closedBall (0 : E n) r).image_of_continuousOn
        (φ.toOPH.continuousOn_toFun.mono
          (by rw [φ.source_eq]; exact closedBall_subset_ball hr1))).isClosed
    have hsub : ball (0 : E n) 1 ⊆ (ψ i).toOPH.target :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans (hψ_ball i)
    have hopen_t : IsOpen ((ψ i).toOPH.target ∩ (ψ i).toOPH.symm ⁻¹' (φ.toOPH '' closedBall (0 : E n) r)ᶜ) :=
      (ψ i).toOPH.continuousOn_invFun.isOpen_inter_preimage (ψ i).toOPH.open_target hK_closed.isOpen_compl
    have heq : Ωof φ r i =
        ((ψ i).toOPH.target ∩ (ψ i).toOPH.symm ⁻¹' (φ.toOPH '' closedBall (0 : E n) r)ᶜ) ∩
          ball (0 : E n) 1 := by
      ext x
      simp only [Ωof, mem_inter_iff]
      exact ⟨fun h => ⟨⟨hsub h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    rw [heq]
    exact hopen_t.inter isOpen_ball
  have hΩ_lt_top : ∀ φ r i, volume (Ωof φ r i) ≠ ⊤ := fun φ r i =>
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  -- One decay step
  have hstep : ∀ (k : ℕ) (φ : SmoothBall (n := n) M) (r : ℝ), 0 < r → r < 1 →
      ∃ (φ' : SmoothBall (n := n) M) (r' : ℝ),
        max r (1 - 1 / ((k : ℝ) + 3)) < r' ∧ r' < 1 ∧
        (∀ x ∈ closedBall (0 : E n) r, φ'.toOPH x = φ.toOPH x) ∧
        RemVol φ' r' ≤ (1 - δ / (N : ℝ)) * RemVol φ r := by
    intro k φ r hr0 hr1
    have hFin_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin N => (volume (Ωof φ r i)).toReal) hFin_ne
    have hi0_ge : RemVol φ r / (N : ℝ) ≤ (volume (Ωof φ r i0)).toReal := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
      calc RemVol φ r
          = ∑ i : Fin N, (volume (Ωof φ r i)).toReal := rfl
        _ ≤ ∑ _i : Fin N, (volume (Ωof φ r i0)).toReal :=
            Finset.sum_le_sum fun i _ => hi0_max i (Finset.mem_univ i)
        _ = (N : ℝ) * (volume (Ωof φ r i0)).toReal := by simp
        _ = (volume (Ωof φ r i0)).toReal * (N : ℝ) := by ring
    obtain ⟨C, ρ, hρ_pos, hC_sub, hC_disj, hC_vol⟩ :=
      hpack (Ωof φ r i0) (hΩ_open φ r hr0 hr1 i0) inter_subset_right
    have hC_tgt : ∀ c ∈ C, closedBall c (4 * ρ) ⊆ (ψ i0).toOPH.target := fun c hc =>
      (hC_sub c hc).trans (inter_subset_right.trans
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans (hψ_ball i0)))
    have hC_disj_r : ∀ c ∈ C,
        Disjoint ((ψ i0).toOPH.symm '' closedBall c (4 * ρ)) (φ.toOPH '' closedBall (0 : E n) r) := by
      intro c hc
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hmem
      exact (hC_sub c hc hx).1 hmem
    let rmin : ℝ := 1 - 1 / ((k : ℝ) + 3)
    have hrmin_lt : rmin < 1 := by
      dsimp only [rmin]
      have : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
      linarith
    obtain ⟨φ', r', hr'_gt, hr'_lt, hφ'_fix, hφ'_sw⟩ :=
      ops.swallow hn φ hr0 hr1 (ψ i0) C hρ_pos hC_tgt hC_disj_r hC_disj hrmin_lt
    have hr_lt_r' : r < r' := lt_of_le_of_lt (le_max_left _ _) hr'_gt
    -- Monotonicity: Ωof φ' r' i ⊆ Ωof φ r i for all i
    have hΩ_mono : ∀ i : Fin N, Ωof φ' r' i ⊆ Ωof φ r i := by
      intro i x hx
      refine ⟨fun hmem => hx.1 ?_, hx.2⟩
      rcases hmem with ⟨u, hu, hu_eq⟩
      refine ⟨u, closedBall_subset_closedBall hr_lt_r'.le hu, ?_⟩
      rw [hφ'_fix u hu, hu_eq]
    -- In chart i0, all balls `⋃ c ∈ C, ball c ρ` are swallowed, hence disjoint from Ωof φ' r' i0!
    let B_sw : Set (E n) := ⋃ c ∈ C, ball c ρ
    have hB_sub_Ω : B_sw ⊆ Ωof φ r i0 :=
      iUnion₂_subset fun c hc =>
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans (hC_sub c hc)
    have hB_disj_Ω' : Disjoint B_sw (Ωof φ' r' i0) := by
      rw [Set.disjoint_left]
      intro x hxB hxΩ'
      rcases mem_iUnion₂.mp hxB with ⟨c, hc, hxc⟩
      have hsw : (ψ i0).toOPH.symm x ∈ φ'.toOPH '' ball (0 : E n) r' :=
        hφ'_sw c hc ⟨x, ball_subset_closedBall hxc, rfl⟩
      exact hxΩ'.1 (image_mono ball_subset_closedBall hsw)
    have hB_meas : MeasurableSet B_sw :=
      Finset.measurableSet_biUnion C fun _ _ => measurableSet_ball
    have hΩ'_i0_sub : Ωof φ' r' i0 ⊆ Ωof φ r i0 \ B_sw :=
      subset_sdiff.mpr ⟨hΩ_mono i0, hB_disj_Ω'.symm⟩
    have hvol_i0_le : volume (Ωof φ' r' i0) + volume B_sw ≤ volume (Ωof φ r i0) := by
      calc volume (Ωof φ' r' i0) + volume B_sw
          ≤ volume (Ωof φ r i0 \ B_sw) + volume B_sw := by gcongr
        _ = volume ((Ωof φ r i0 \ B_sw) ∪ B_sw) := (measure_union disjoint_sdiff_left hB_meas).symm
        _ = volume (Ωof φ r i0) := by rw [sdiff_union_of_subset hB_sub_Ω]
    have hB_lt_top : volume B_sw ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hB_sub_Ω) (lt_top_iff_ne_top.mpr (hΩ_lt_top φ r i0))).ne
    have hvol_i0_real : (volume (Ωof φ' r' i0)).toReal + (volume B_sw).toReal ≤
        (volume (Ωof φ r i0)).toReal := by
      rw [← ENNReal.toReal_add (hΩ_lt_top φ' r' i0) hB_lt_top]
      exact (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hΩ_lt_top φ' r' i0, hB_lt_top⟩)
        (hΩ_lt_top φ r i0)).mpr hvol_i0_le
    have hB_real_ge : δ * (volume (Ωof φ r i0)).toReal ≤ (volume B_sw).toReal := by
      have h1 : ENNReal.ofReal δ * volume (Ωof φ r i0) ≤ volume B_sw :=
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hδ_le_δ0) zero_le).trans hC_vol
      have h2 := (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hΩ_lt_top φ r i0)) hB_lt_top).mpr h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le] at h2
    have hsum_drop : RemVol φ' r' + (volume B_sw).toReal ≤ RemVol φ r := by
      have hother : ∀ i ∈ Finset.univ.erase i0,
          (volume (Ωof φ' r' i)).toReal ≤ (volume (Ωof φ r i)).toReal := fun i _ =>
        (ENNReal.toReal_le_toReal (hΩ_lt_top φ' r' i) (hΩ_lt_top φ r i)).mpr
          (measure_mono (hΩ_mono i))
      have hs1 : RemVol φ' r' = (volume (Ωof φ' r' i0)).toReal +
          ∑ i ∈ Finset.univ.erase i0, (volume (Ωof φ' r' i)).toReal :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)).symm
      have hs2 : RemVol φ r = (volume (Ωof φ r i0)).toReal +
          ∑ i ∈ Finset.univ.erase i0, (volume (Ωof φ r i)).toReal :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)).symm
      have hsum_er := Finset.sum_le_sum hother
      linarith
    have hRem_decay : RemVol φ' r' ≤ (1 - δ / (N : ℝ)) * RemVol φ r := by
      have h1 : δ * (RemVol φ r / (N : ℝ)) ≤ (volume B_sw).toReal :=
        (mul_le_mul_of_nonneg_left hi0_ge hδ_pos.le).trans hB_real_ge
      have h2 : δ * (RemVol φ r / (N : ℝ)) = (δ / (N : ℝ)) * RemVol φ r := by ring
      linarith
    exact ⟨φ', r', hr'_gt, hr'_lt, hφ'_fix, hRem_decay⟩
  -- Build recursive sequence
  let State := { p : SmoothBall (n := n) M × ℝ // 0 < p.2 ∧ p.2 < 1 }
  let stepFn : ℕ → State → State := fun k st =>
    let h := hstep k st.1.1 st.1.2 st.2.1 st.2.2
    ⟨(h.choose, h.choose_spec.choose),
      lt_trans st.2.1 (lt_of_le_of_lt (le_max_left _ _) h.choose_spec.choose_spec.1),
      h.choose_spec.choose_spec.2.1⟩
  let seq : ℕ → State := Nat.rec ⟨(φ0, 1 / 2), by norm_num, by norm_num⟩ stepFn
  let φseq : ℕ → SmoothBall (n := n) M := fun k => (seq k).1.1
  let rseq : ℕ → ℝ := fun k => (seq k).1.2
  have hr_pos : ∀ k, 0 < rseq k := fun k => (seq k).2.1
  have hr_lt : ∀ k, rseq k < 1 := fun k => (seq k).2.2
  have hstep_spec : ∀ k,
      max (rseq k) (1 - 1 / ((k : ℝ) + 3)) < rseq (k + 1) ∧
      (∀ x ∈ closedBall (0 : E n) (rseq k), (φseq (k + 1)).toOPH x = (φseq k).toOPH x) ∧
      RemVol (φseq (k + 1)) (rseq (k + 1)) ≤ (1 - δ / (N : ℝ)) * RemVol (φseq k) (rseq k) := by
    intro k
    have hs := (hstep k (φseq k) (rseq k) (hr_pos k) (hr_lt k)).choose_spec.choose_spec
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  have hr_mono : ∀ k, rseq k < rseq (k + 1) := fun k =>
    lt_of_le_of_lt (le_max_left _ _) (hstep_spec k).1
  have hr_tend : Tendsto rseq atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ => 1 - 1 / ((k : ℝ) + 2))
      (h := fun _ => (1 : ℝ))
    · have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have heq : (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
            (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
          ext k; push_cast; ring
        rw [heq]
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub h0
    · exact tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
      have h1 : 1 - 1 / ((j : ℝ) + 3) < rseq (j + 1) :=
        lt_of_le_of_lt (le_max_right _ _) (hstep_spec j).1
      have h2 : ((j + 1 : ℕ) : ℝ) + 2 = (j : ℝ) + 3 := by push_cast; ring
      rw [h2]; exact h1.le
    · exact Eventually.of_forall fun k => (hr_lt k).le
  obtain ⟨e, he_src, he_tgt, he_conn, he_cd, he_inv_cd⟩ :=
    limit_chart_of_nested_balls φseq rseq hr_pos hr_lt hr_mono hr_tend (fun k => (hstep_spec k).2.1)
  have hdecay_pow : ∀ k : ℕ, RemVol (φseq k) (rseq k) ≤ (1 - δ / (N : ℝ)) ^ k * RemVol (φseq 0) (rseq 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hq_nn : 0 ≤ 1 - δ / (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have : δ / (N : ℝ) ≤ 1 / 2 := (div_le_self hδ_pos.le hN1).trans hδ_le_half
        linarith
      calc RemVol (φseq (k + 1)) (rseq (k + 1))
          ≤ (1 - δ / (N : ℝ)) * RemVol (φseq k) (rseq k) := (hstep_spec k).2.2
        _ ≤ (1 - δ / (N : ℝ)) * ((1 - δ / (N : ℝ)) ^ k * RemVol (φseq 0) (rseq 0)) :=
            mul_le_mul_of_nonneg_left ih hq_nn
        _ = (1 - δ / (N : ℝ)) ^ (k + 1) * RemVol (φseq 0) (rseq 0) := by rw [pow_succ']; ring
  have hRem_tend : Tendsto (fun k => RemVol (φseq k) (rseq k)) atTop (𝓝 0) := by
    have hq_nn : 0 ≤ 1 - δ / (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : δ / (N : ℝ) ≤ 1 / 2 := (div_le_self hδ_pos.le hN1).trans hδ_le_half
      linarith
    have hq_lt1 : 1 - δ / (N : ℝ) < 1 := by
      have : 0 < δ / (N : ℝ) := div_pos hδ_pos (Nat.cast_pos.mpr hN)
      linarith
    have hpow_zero : Tendsto (fun k : ℕ => (1 - δ / (N : ℝ)) ^ k * RemVol (φseq 0) (rseq 0))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).mul_const (RemVol (φseq 0) (rseq 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_zero ?_ hdecay_pow
    intro k
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ⟨e, he_conn, he_cd, he_inv_cd, ?_⟩
  apply hausdorffMeasure_eq_zero_of_chart_volume_zero himm ψ hψ_ball hψ_cov
  intro i
  let A : Set (E n) := (ψ i).toOPH.symm ⁻¹' e.sourceᶜ ∩ ball (0 : E n) 1
  have hA_lt_top : volume A ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  have hA_sub : ∀ k : ℕ, A ⊆ Ωof (φseq k) (rseq k) i := by
    intro k x hx
    refine ⟨fun hmem => hx.1 ?_, hx.2⟩
    rcases hmem with ⟨u, hu, hu_eq⟩
    rw [he_src]
    refine mem_iUnion.mpr ⟨k + 1, u, closedBall_subset_ball (hr_mono k) hu, ?_⟩
    rw [(hstep_spec k).2.1 u hu, hu_eq]
  have hA_real_le : ∀ k : ℕ, (volume A).toReal ≤ RemVol (φseq k) (rseq k) := by
    intro k
    calc (volume A).toReal
        ≤ (volume (Ωof (φseq k) (rseq k) i)).toReal :=
          (ENNReal.toReal_le_toReal hA_lt_top (hΩ_lt_top _ _ i)).mpr (measure_mono (hA_sub k))
      _ ≤ RemVol (φseq k) (rseq k) :=
          Finset.single_le_sum (f := fun j : Fin N => (volume (Ωof (φseq k) (rseq k) j)).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  have hA_real_zero : (volume A).toReal = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hRem_tend (Eventually.of_forall hA_real_le))
      ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (volume A)).mp hA_real_zero |>.resolve_right hA_lt_top


lemma mk_euclidDiffeos (n : ℕ) : EuclidDiffeos n where
  shrink := fun hr hrr' hr' => exists_shrinkBallDiffeo hr hrr' hr'
  expand := fun hε hεs hsR => exists_expandDiffeo hε hεs hsR
  translate := fun {_} hR {_ _} ha hb => exists_translateDiffeo hR ha hb

noncomputable def mk_b23Ops (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] : B23Ops n M where
  move_point := fun {_} hO {_ _} hq => exists_diffeo_move_point (mk_euclidDiffeos n) hO hq
  annulus_hit := fun φ {_} hr0 hr1 {_} hq => exists_mem_annulus_connectedComponentIn φ hr0 hr1 hq
  radius_compact := fun φ {_} hK hsub {_} hr0 => exists_radius_of_compact_subset_ball φ hK hsub hr0
  postComp := fun Φ φ => φ.postComp Φ
  postComp_apply := fun _ _ _ => rfl
  swallow := fun hn φ {_} hr0 hr1 ψ C {_} hρ hball hdisj_r hdisj_C {_} hr_min =>
    swallow_disjoint_balls hn (mk_euclidDiffeos n) φ hr0 hr1 ψ C hρ hball hdisj_r hdisj_C hr_min
  pack := exists_disjoint_balls_pack n

theorem final :
    ∀ (n m : ℕ) (M : Set (E m)) [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
      Manifold.IsImmersion 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (Subtype.val : M → E m) →
      ∃ e : OpenPartialHomeomorph M (E n),
        IsConnected e.target ∧
        ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ e.symm e.target ∧
        Measure.hausdorffMeasure (n : ℝ) ((Subtype.val : M → E m) '' e.sourceᶜ) = 0 := by
  intro n
  rcases n with _ | _ | k
  · intro m M _ _ _ _ _
    exact solve_dim_zero M
  · intro m M _ _ _ _ himm
    exact solve_dim_one M himm (mk_b23Ops 1 M)
  · intro m M _ _ _ _ himm
    exact solve_dim_ge_two (by omega) M himm (mk_b23Ops (k + 2) M)


end MO252932

theorem OMA.solution : type_of% @OMA.S_mo_252932.main := MO252932.final
