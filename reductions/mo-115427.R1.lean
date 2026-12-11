import OMAStatements.S_mo_115427
import Mathlib

-- Reduction mo-115427.R1 of PDE with the Jacobian Determinant
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_115427_R1

open OMA.S_mo_115427 MeasureTheory Set
open scoped ContDiff Interval

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22f32e907373962865810dd1fdb4dea63e0c0a10/proofs/mo-168261.lean#L13-L58 (via LTS Wiki)
private lemma exists_Ioo_subset_of_tsupport_subset
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (hJ_ne : J.Nonempty)
    {φ : ℝ → ℝ} (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ J) :
    ∃ a b : ℝ, a ∈ J ∧ b ∈ J ∧ a < b ∧ Icc a b ⊆ J ∧ tsupport φ ⊆ Ioo a b := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨m, hm_mem, hm_min⟩ := hφ_supp.exists_isMinOn hne continuousOn_id
    obtain ⟨M, hM_mem, hM_max⟩ := hφ_supp.exists_isMaxOn hne continuousOn_id
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hJ_open m (hφ_sub hm_mem)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hJ_open M (hφ_sub hM_mem)
    refine ⟨m - δ₁ / 2, M + δ₂ / 2, ?_, ?_, ?_, ?_, ?_⟩
    · apply hball₁
      rw [Metric.mem_ball, Real.dist_eq]
      have : |m - δ₁ / 2 - m| = δ₁ / 2 := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      linarith
    · apply hball₂
      rw [Metric.mem_ball, Real.dist_eq]
      have : |M + δ₂ / 2 - M| = δ₂ / 2 := by
        rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    · have hmM : m ≤ M := hm_min hM_mem
      linarith
    · refine hJ_ord.out ?_ ?_
      · apply hball₁
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (by positivity)]
        linarith
      · apply hball₂
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith
    · intro t ht
      have h1 : m ≤ t := hm_min ht
      have h2 : t ≤ M := hM_max ht
      exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨t₀, ht₀⟩ := hJ_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀
    have ha : t₀ - δ / 2 ∈ J := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    have hb : t₀ + δ / 2 ∈ J := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    exact ⟨t₀ - δ / 2, t₀ + δ / 2, ha, hb, by linarith, hJ_ord.out ha hb, by simp [hne]⟩

private theorem compactly_supported_primitive {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsConnected J) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : HasCompactSupport f) (hsub : tsupport f ⊆ J) (hmean : ∫ x, f x = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ J ∧
      ∀ x, HasDerivAt g (f x) x := by
  obtain ⟨a, b, _, _, _, hIcc, hsupport⟩ :=
    exists_Ioo_subset_of_tsupport_subset hJo hJc.isPreconnected.ordConnected hJc.nonempty hfs hsub
  let g : ℝ → ℝ := fun x => ∫ t in a..x, f t
  have hderiv : ∀ x, HasDerivAt g (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hs : tsupport g ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hxIcc
    have hxzero : g x = 0 := by
      rcases lt_or_ge x a with hxa | hax
      · change (∫ t in a..x, f t) = 0
        calc
          (∫ t in a..x, f t) = ∫ t in a..x, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_ge hxa.le] at ht
            by_contra hft
            exact (not_lt_of_ge ht.2) ((hsupport (subset_tsupport f hft)).1)
          _ = 0 := intervalIntegral.integral_zero
      · have hbx : b < x := lt_of_not_ge fun hxb => hxIcc ⟨hax, hxb⟩
        change (∫ t in a..x, f t) = 0
        rw [intervalIntegral.integral_eq_integral_of_support_subset, hmean]
        intro t ht
        have htIoo := hsupport (subset_tsupport f ht)
        exact ⟨htIoo.1, htIoo.2.le.trans hbx.le⟩
    exact hx hxzero
  refine ⟨g, contDiff_infty_iff_deriv.mpr ⟨fun x => (hderiv x).differentiableAt, ?_⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) hs, hs.trans hIcc, hderiv⟩
  simpa only [show deriv g = f from funext fun x => (hderiv x).deriv] using hf

private theorem jacobian_one (U : Set (Space 1)) (hUo : IsOpen U) (hUc : IsConnected U)
    (f : Space 1 → ℝ) (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
    (hsub : tsupport f ⊆ U) (hmean : ∫ x in U, f x = 0) :
    ∃ u : Space 1 → Space 1, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      ∀ x ∈ U, LinearMap.det (fderiv ℝ u x).toLinearMap = f x := by
  let c : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let e : Space 1 ≃ₗᵢ[ℝ] ℝ :=
    { c.toLinearEquiv with
      norm_map' := by
        intro x
        change ‖x 0‖ = ‖x‖
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] }
  let V : Set ℝ := e.symm ⁻¹' U
  let F : ℝ → ℝ := f ∘ e.symm
  have hV : IsConnected V := e.symm.toHomeomorph.isConnected_preimage.mpr hUc
  have hF : ContDiff ℝ ∞ F := hf.comp c.symm.contDiff
  have hFsupport : tsupport F = e.symm ⁻¹' tsupport f :=
    (e.symm.toHomeomorph.preimage_closure (Function.support f)).symm
  have hFcompact : HasCompactSupport F := by
    rw [HasCompactSupport, hFsupport]
    exact e.symm.toHomeomorph.isCompact_preimage.mpr hfs
  have hFsub : tsupport F ⊆ V := hFsupport ▸ preimage_mono hsub
  have hFmean : ∫ x, F x = 0 := by
    change (∫ x, f (e.symm x)) = 0
    rw [e.symm.measurePreserving.integral_comp
      e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding f]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport fun hs => hx (hsub hs))]
    exact hmean
  obtain ⟨g, hg, hgcompact, hgsub, hgderiv⟩ :=
    compactly_supported_primitive (hUo.preimage e.symm.continuous) hV hF hFcompact hFsub hFmean
  let u : Space 1 → Space 1 := fun x => e.symm (g (e x))
  have husupport : tsupport u = e ⁻¹' tsupport g := by
    change closure (Function.support u) = e.toHomeomorph ⁻¹' closure (Function.support g)
    rw [e.toHomeomorph.preimage_closure]
    congr 1
    ext x
    simp [u, Function.mem_support]
  refine ⟨u, c.symm.contDiff.comp (hg.comp c.contDiff), ?_, ?_, ?_⟩
  · rw [HasCompactSupport, husupport]
    exact e.toHomeomorph.isCompact_preimage.mpr hgcompact
  · rw [husupport]
    intro x hx
    simpa [V] using hgsub hx
  · intro x _
    have hd := c.symm.toContinuousLinearMap.hasFDerivAt.comp x
      ((hgderiv (e x)).hasFDerivAt.comp x c.toContinuousLinearMap.hasFDerivAt)
    change HasFDerivAt u _ x at hd
    have hlinear : (fderiv ℝ u x).toLinearMap = f x • (LinearMap.id : Space 1 →ₗ[ℝ] Space 1) := by
      rw [hd.fderiv]
      apply LinearMap.ext
      intro y
      change e.symm (e y • F (e x)) = f x • y
      have hFx : F (e x) = f x := by simp [F, Function.comp_def]
      rw [hFx]
      calc
        e.symm (e y • f x) = e.symm (f x • e y) := by rw [smul_eq_mul, smul_eq_mul, mul_comm]
        _ = f x • y := by simp only [map_smul, LinearIsometryEquiv.symm_apply_apply]
    rw [hlinear, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    simp

/-- The compact-support prescribed Jacobian problem in the plane. -/
def H1 : Prop :=
  ∀ U : Set (Space 2), IsOpen U → IsConnected U →
    ∀ f : Space 2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → (∫ x in U, f x) = 0 →
      ∃ u : Space 2 → Space 2, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        tsupport u ⊆ U ∧
        ∀ x ∈ U, LinearMap.det (fderiv ℝ u x).toLinearMap = f x

/-- The compact-support prescribed Jacobian problem in dimensions at least three. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ U : Set (Space n), IsOpen U → IsConnected U →
    ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → (∫ x in U, f x) = 0 →
      ∃ u : Space n → Space n, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        tsupport u ⊆ U ∧
        ∀ x ∈ U, LinearMap.det (fderiv ℝ u x).toLinearMap = f x

theorem main : H1 → H2 → type_of% @OMA.S_mo_115427.main := by
  intro hPlane hHigher n hn U hUo hUc f hf hfs hsub hmean
  by_cases h : n = 1
  · subst n
    exact jacobian_one U hUo hUc f hf hfs hsub hmean
  by_cases h' : n = 2
  · subst n
    exact hPlane U hUo hUc f hf hfs hsub hmean
  exact hHigher n (by omega) U hUo hUc f hf hfs hsub hmean

end OMA.R_mo_115427_R1
