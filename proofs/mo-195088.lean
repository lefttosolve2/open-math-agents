import OMAStatements.S_mo_195088
import Mathlib

namespace MO195088

open MeasureTheory Metric Set Filter Topology OMA.S_mo_195088
open scoped ContDiff

private abbrev E := EuclideanSpace ℝ (Fin 2)

private lemma one_le_ofReal3 : (1 : ENNReal) ≤ ENNReal.ofReal 3 := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)

private lemma ofReal3_ne_zero : ENNReal.ofReal 3 ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

private lemma ofReal3_ne_top : ENNReal.ofReal 3 ≠ ⊤ := ENNReal.ofReal_ne_top

private noncomputable def pt (a b : ℝ) : E := WithLp.toLp 2 ![a, b]

private lemma hasDerivAt_pt_fst (t s : ℝ) :
    HasDerivAt (fun r : ℝ => pt r s) (EuclideanSpace.single 0 1) t := by
  have hp : HasDerivAt (fun r : ℝ => (![r, s] : Fin 2 → ℝ)) (Pi.single 0 1) t := by
    rw [hasDerivAt_pi]; intro j; fin_cases j
    · exact hasDerivAt_id' t
    · exact hasDerivAt_const t s
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hp).congr_deriv
    (by ext j; fin_cases j <;> simp)

private lemma hasDerivAt_pt_snd (s t : ℝ) :
    HasDerivAt (fun r : ℝ => pt s r) (EuclideanSpace.single 1 1) t := by
  have hp : HasDerivAt (fun r : ℝ => (![s, r] : Fin 2 → ℝ)) (Pi.single 1 1) t := by
    rw [hasDerivAt_pi]; intro j; fin_cases j
    · exact hasDerivAt_const t s
    · exact hasDerivAt_id' t
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hp).congr_deriv
    (by ext j; fin_cases j <;> simp)

private lemma pt_norm_sq (a b : ℝ) : ‖pt a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [pt, Fin.sum_univ_two]

private lemma norm_sq_contDiff : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := by
  have heq : (fun x : E => ‖x‖ ^ 2) = fun x : E => (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

private lemma hasFDerivAt_norm_sq (x : E) :
    HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  simpa [two_smul] using (hasFDerivAt_id x).norm_sq

private def bigBall : Set E := ball (0 : E) 3

private def annulus : Set E := {x : E | 1 < ‖x‖ ∧ ‖x‖ < 2}

private lemma isOpen_annulus : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma annulus_subset_ball2 : annulus ⊆ ball (0 : E) 2 := fun _ hx => by
  simpa [mem_ball, dist_zero_right] using hx.2

private lemma ball2_subset_bigBall : ball (0 : E) 2 ⊆ bigBall :=
  ball_subset_ball (by norm_num)

private lemma closure_annulus_eq : closure annulus = {x : E | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  · intro x ⟨h1, h2⟩
    rw [mem_closure_iff_seq_limit]
    have hnpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one h1
    let r : ℕ → ℝ := fun k => ‖x‖ + (3 / 2 - ‖x‖) / (k + 2 : ℝ)
    refine ⟨fun k => (r k / ‖x‖) • x, fun k => ?_, ?_⟩
    · have hk : (2 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
      have hkpos : (0 : ℝ) < (k + 2 : ℝ) := by linarith
      have hr1 : 1 < r k := by
        have hid : (r k - 1) * (k + 2 : ℝ) = (‖x‖ - 1) * (k + 1 : ℝ) + 1 / 2 := by
          dsimp [r]; field_simp; ring
        have hpos : 0 < (r k - 1) * (k + 2 : ℝ) := by rw [hid]; nlinarith
        nlinarith
      have hr2 : r k < 2 := by
        have hid : (2 - r k) * (k + 2 : ℝ) = (2 - ‖x‖) * (k + 1 : ℝ) + 1 / 2 := by
          dsimp [r]; field_simp; ring
        have hpos : 0 < (2 - r k) * (k + 2 : ℝ) := by rw [hid]; nlinarith
        nlinarith
      have hn : ‖(r k / ‖x‖) • x‖ = r k := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hnpos.le),
          div_mul_cancel₀ _ hnpos.ne']
      exact ⟨by linarith, by linarith⟩
    · have h0 : Tendsto (fun k : ℕ => (3 / 2 - ‖x‖) / (k + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht : Tendsto (fun k : ℕ => r k / ‖x‖) atTop (𝓝 1) := by
        simpa [r, div_self hnpos.ne'] using ((tendsto_const_nhds (x := ‖x‖)).add h0).div_const ‖x‖
      simpa [one_smul] using ht.smul (tendsto_const_nhds (x := x))

private lemma isBoundedSmoothDomain_bigBall : IsBoundedSmoothDomain bigBall := by
  refine ⟨isOpen_ball, ⟨0, by simp [bigBall]⟩,
    (convex_ball (0 : E) 3).isConnected ⟨0, by simp⟩, isBounded_ball, ?_⟩
  intro x _
  refine ⟨univ, fun y => ‖y‖ ^ 2 - 9, isOpen_univ, mem_univ x,
    norm_sq_contDiff.sub contDiff_const, ?_, ?_, ?_⟩
  · ext y
    simp only [bigBall, inter_univ, mem_ball, dist_zero_right, mem_ofPred_eq, mem_univ, true_and]
    constructor <;> intro h <;> nlinarith [norm_nonneg y]
  · rw [bigBall, frontier_ball (0 : E) (by norm_num : (3 : ℝ) ≠ 0)]
    ext y
    simp only [inter_univ, mem_sphere, dist_zero_right, mem_ofPred_eq, mem_univ, true_and]
    constructor <;> intro h <;> nlinarith [norm_nonneg y]
  · rw [bigBall, frontier_ball (0 : E) (by norm_num : (3 : ℝ) ≠ 0)]
    intro y hy hf
    have hy3 : ‖y‖ = 3 := by simpa [mem_sphere, dist_zero_right] using hy.1
    have hd : fderiv ℝ (fun z : E => ‖z‖ ^ 2 - 9) y = (2 : ℝ) • innerSL ℝ y :=
      ((hasFDerivAt_norm_sq y).sub (hasFDerivAt_const (9 : ℝ) y)).fderiv.trans (by simp)
    have h0 : ((2 : ℝ) • innerSL ℝ y) y = 0 := by rw [← hd, hf]; simp
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul, hy3] at h0
    norm_num at h0

private lemma isBoundedSmoothDomain_annulus : IsBoundedSmoothDomain annulus := by
  have hx0 : pt (3 / 2) 0 ∈ annulus := by
    have hns : ‖pt (3 / 2) 0‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by rw [pt_norm_sq]; ring
    have hn : ‖pt (3 / 2) 0‖ = 3 / 2 := by nlinarith [norm_nonneg (pt (3 / 2) 0)]
    exact ⟨by linarith, by linarith⟩
  have hpc : IsPathConnected annulus := by
    refine ⟨pt (3 / 2) 0, hx0, fun y hy => ?_⟩
    set θ : ℝ := Complex.arg ⟨y.ofLp 0, y.ofLp 1⟩
    have hy_eq : pt (‖y‖ * Real.cos θ) (‖y‖ * Real.sin θ) = y := by
      let z : ℂ := ⟨y.ofLp 0, y.ofLp 1⟩
      have hzn : ‖z‖ = ‖y‖ := by
        have h1 : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [z, sq, Real.norm_eq_abs]
        nlinarith [norm_nonneg z, norm_nonneg y]
      have hcs := Complex.norm_mul_cos_add_sin_mul_I z
      rw [hzn] at hcs
      ext i
      fin_cases i
      · simpa [pt, θ, z, ← Complex.ofReal_cos] using congr_arg Complex.re hcs
      · simpa [pt, θ, z, ← Complex.ofReal_sin] using congr_arg Complex.im hcs
    let γ : ℝ → E := fun t =>
      pt (((1 - t) * (3 / 2) + t * ‖y‖) * Real.cos (t * θ))
        (((1 - t) * (3 / 2) + t * ‖y‖) * Real.sin (t * θ))
    have hγc : Continuous γ :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
        continuous_pi fun i => by fin_cases i <;> dsimp <;> fun_prop
    refine ⟨{ toFun := fun t : unitInterval => γ t.1
              continuous_toFun := hγc.comp continuous_subtype_val
              source' := by ext i; fin_cases i <;> simp [γ, pt]
              target' := by simpa [γ] using hy_eq }, fun t => ?_⟩
    have hy1 : 1 < ‖y‖ := hy.1
    have hy2 : ‖y‖ < 2 := hy.2
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hr1 : 1 < (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * ‖y‖ := by nlinarith
    have hr2 : (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * ‖y‖ < 2 := by nlinarith
    have hns : ‖γ t.1‖ ^ 2 = ((1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * ‖y‖) ^ 2 := by
      dsimp [γ]
      rw [pt_norm_sq]
      linear_combination ((1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * ‖y‖) ^ 2 *
        Real.cos_sq_add_sin_sq ((t : ℝ) * θ)
    have hn : ‖γ t.1‖ = (1 - (t : ℝ)) * (3 / 2) + (t : ℝ) * ‖y‖ := by
      nlinarith [norm_nonneg (γ t.1)]
    change 1 < ‖γ t.1‖ ∧ ‖γ t.1‖ < 2
    exact ⟨by linarith, by linarith⟩
  have hfront : frontier annulus = {y : E | ‖y‖ = 1 ∨ ‖y‖ = 2} := by
    rw [frontier, closure_annulus_eq, isOpen_annulus.interior_eq]
    ext y
    simp only [Set.mem_sdiff, annulus, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hn⟩
      by_cases h : 1 < ‖y‖
      · exact Or.inr (le_antisymm h2 (not_lt.mp fun h' => hn ⟨h, h'⟩))
      · exact Or.inl (le_antisymm (not_lt.mp h) h1)
    · rintro (h | h) <;> simp [h]
  refine ⟨isOpen_annulus, ⟨pt (3 / 2) 0, hx0⟩, hpc.isConnected,
    isBounded_ball.subset annulus_subset_ball2, ?_⟩
  intro x _
  let ρ : E → ℝ := fun y => (‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 - 4)
  refine ⟨univ, ρ, isOpen_univ, mem_univ x,
    (norm_sq_contDiff.sub contDiff_const).mul (norm_sq_contDiff.sub contDiff_const), ?_, ?_, ?_⟩
  · ext y
    simp only [annulus, ρ, inter_univ, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith)
    · intro h
      rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by nlinarith [norm_nonneg y], by nlinarith [norm_nonneg y]⟩
      · linarith
  · rw [hfront]
    ext y
    simp only [ρ, inter_univ, mem_ofPred_eq, mem_univ, true_and, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h) <;> [left; right] <;> nlinarith
    · rintro (h | h) <;> [left; right] <;> nlinarith [norm_nonneg y]
  · rw [hfront]
    intro y hy hf
    have hdy : HasFDerivAt ρ ((2 * (2 * ‖y‖ ^ 2 - 5)) • innerSL ℝ y) y := by
      have h1 := (hasFDerivAt_norm_sq y).sub (hasFDerivAt_const (1 : ℝ) y)
      have h2 := (hasFDerivAt_norm_sq y).sub (hasFDerivAt_const (4 : ℝ) y)
      refine (h1.mul h2).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_sub, FunLike.coe_smul,
        Pi.sub_apply, Pi.smul_apply, zero_apply, add_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul]
      ring
    have h0 : ((2 * (2 * ‖y‖ ^ 2 - 5)) • innerSL ℝ y) y = 0 := by
      rw [← hdy.fderiv, hf]; simp
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul] at h0
    rcases hy.1 with h | h <;> rw [h] at h0 <;> norm_num at h0

private lemma closure_annulus_subset_bigBall : closure annulus ⊆ bigBall := by
  rw [closure_annulus_eq]
  intro x hx
  simp only [bigBall, mem_ball, dist_zero_right]
  linarith [hx.2]

private lemma cont_euclidGrad {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (euclidGrad f) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
    continuous_pi fun _ => (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma euclidGrad_eq_zero_of_notMem_tsupport {f : E → ℝ} {x : E}
    (hx : x ∉ tsupport f) : euclidGrad f x = 0 := by
  have heq : f =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hx,
      fun _ hy => image_eq_zero_of_notMem_tsupport hy⟩
  ext i
  simp [euclidGrad, heq.fderiv_eq]

private lemma euclidGrad_add {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    euclidGrad (f + g) x = euclidGrad f x + euclidGrad g x := by
  ext i
  change (fderiv ℝ (f + g) x) (EuclideanSpace.single i 1) = _
  rw [fderiv_add hf hg]; rfl

private lemma euclidGrad_mul {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    euclidGrad (f * g) x = f x • euclidGrad g x + g x • euclidGrad f x := by
  ext i
  change (fderiv ℝ (f * g) x) (EuclideanSpace.single i 1) = _
  rw [fderiv_mul hf hg]
  simp [euclidGrad]

private noncomputable def toLpMeas : (Fin 2 → ℝ) ≃ᵐ E :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.toMeasurableEquiv

private noncomputable def coordEquiv (i : Fin 2) : (ℝ × ℝ) ≃ᵐ E :=
  if i = 0 then
    MeasurableEquiv.finTwoArrow.symm.trans toLpMeas
  else
    MeasurableEquiv.prodComm.trans (MeasurableEquiv.finTwoArrow.symm.trans toLpMeas)

private lemma coordEquiv_apply (i : Fin 2) (p : ℝ × ℝ) :
    coordEquiv i p = if i = 0 then pt p.1 p.2 else pt p.2 p.1 := by
  fin_cases i <;> ext j <;> fin_cases j <;> rfl

private lemma mp_coordEquiv (i : Fin 2) :
    MeasurePreserving (coordEquiv i) (volume.prod volume) volume := by
  have he : MeasurePreserving toLpMeas volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have hpi : MeasurePreserving MeasurableEquiv.finTwoArrow.symm
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) volume := by
    simpa only [Measure.volume_eq_prod] using (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  fin_cases i
  · exact he.comp hpi
  · exact (he.comp hpi).comp Measure.measurePreserving_swap

private lemma integral_partial_eq_zero {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ) (i : Fin 2) :
    ∫ x : E, (euclidGrad ψ x).ofLp i = 0 := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hsupp.isCompact.isBounded
  set M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  let g : E → ℝ := fun x => (euclidGrad ψ x).ofLp i
  have hgc : Continuous g := (EuclideanSpace.proj i).continuous.comp (cont_euclidGrad hψ)
  have hgsupp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx =>
      by_contra fun hnx => hx (by simp [g, euclidGrad_eq_zero_of_notMem_tsupport hnx])
  have hgint : Integrable g volume := hgc.integrable_of_hasCompactSupport hgsupp
  have hmp := mp_coordEquiv i
  rw [← hmp.integral_comp (coordEquiv i).measurableEmbedding g,
    integral_prod_symm (fun p => g (coordEquiv i p))
      ((hmp.integrable_comp_emb (coordEquiv i).measurableEmbedding).mpr hgint)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
  have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖coordEquiv i (t, s)‖ := fun t => by
    have hsq : |t| ^ 2 ≤ ‖coordEquiv i (t, s)‖ ^ 2 := by
      rw [sq_abs, coordEquiv_apply]
      fin_cases i <;> simp [pt_norm_sq] <;> nlinarith [sq_nonneg s]
    nlinarith [norm_nonneg (coordEquiv i (t, s)), abs_nonneg t]
  have hnot_tsupp : ∀ t : ℝ, M ≤ |t| → coordEquiv i (t, s) ∉ tsupport ψ := fun t ht hmem => by
    linarith [hR _ hmem, hnorm_ge t, le_max_left R 0]
  have hder : ∀ t : ℝ,
      HasDerivAt (fun r => ψ (coordEquiv i (r, s))) (g (coordEquiv i (t, s))) t := fun t => by
    have hΦ : HasDerivAt (fun r : ℝ => coordEquiv i (r, s)) (EuclideanSpace.single i 1) t := by
      fin_cases i <;> dsimp only
      · change HasDerivAt (fun r => coordEquiv 0 (r, s)) (EuclideanSpace.single 0 1) t
        have he : (fun r : ℝ => coordEquiv 0 (r, s)) = fun r => pt r s :=
          funext fun r => coordEquiv_apply 0 (r, s)
        rw [he]; exact hasDerivAt_pt_fst t s
      · change HasDerivAt (fun r => coordEquiv 1 (r, s)) (EuclideanSpace.single 1 1) t
        have he : (fun r : ℝ => coordEquiv 1 (r, s)) = fun r => pt s r :=
          funext fun r => by rw [coordEquiv_apply]; simp
        rw [he]; exact hasDerivAt_pt_snd s t
    exact (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hΦ
  have hslice_c : Continuous fun t : ℝ => g (coordEquiv i (t, s)) :=
    hgc.comp <| (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
      continuous_pi fun j => by fin_cases i <;> fin_cases j <;> simp [coordEquiv_apply, pt] <;> fun_prop
  have hsub : ∫ t : ℝ, g (coordEquiv i (t, s)) = ∫ t in (-M)..M, g (coordEquiv i (t, s)) := by
    rw [intervalIntegral.integral_of_le (by linarith : -M ≤ M),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc (-M) M
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      have hmt : M ≤ |t| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · exact le_trans h.le (le_abs_self t)
      simp [g, euclidGrad_eq_zero_of_notMem_tsupport (hnot_tsupp t hmt)]
  change ∫ t : ℝ, g (coordEquiv i (t, s)) = 0
  rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hslice_c.intervalIntegrable _ _),
    image_eq_zero_of_notMem_tsupport (hnot_tsupp M (by rw [abs_of_pos hM])),
    image_eq_zero_of_notMem_tsupport (hnot_tsupp (-M) (by rw [abs_neg, abs_of_pos hM])),
    sub_self]

private lemma hasWeakGrad_of_smooth {U : Set E} {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    HasWeakGrad U f (euclidGrad f) := by
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn U,
    (cont_euclidGrad hf).locallyIntegrable.locallyIntegrableOn U, fun φ hφ i => ?_⟩
  have hs1 : ∀ x ∉ U, f x * (euclidGrad φ x).ofLp i = 0 := fun x hx => by
    rw [euclidGrad_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h))]; simp
  have hs2 : ∀ x ∉ U, (euclidGrad f x).ofLp i * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hs2]
  have hi1 : Integrable (fun x => f x * (euclidGrad φ x).ofLp i) volume :=
    (hf.continuous.mul ((EuclideanSpace.proj i).continuous.comp (cont_euclidGrad hφ.1)))
      |>.integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact hφ.2.1.isCompact fun x hx =>
        by_contra fun hnx => hx (by simp [euclidGrad_eq_zero_of_notMem_tsupport hnx])
  have hi2 : Integrable (fun x => (euclidGrad f x).ofLp i * φ x) volume :=
    (((EuclideanSpace.proj i).continuous.comp (cont_euclidGrad hf)).mul hφ.1.continuous)
      |>.integrable_of_hasCompactSupport hφ.2.1.mul_left
  have h0 := integral_partial_eq_zero (hf.mul hφ.1) hφ.2.1.mul_left i
  have hpt : ∀ x, (euclidGrad (f * φ) x).ofLp i =
      f x * (euclidGrad φ x).ofLp i + (euclidGrad f x).ofLp i * φ x := fun x => by
    have hm := congr_arg (fun v : E => v.ofLp i)
      (euclidGrad_mul (hf.differentiable (by simp) x) (hφ.1.differentiable (by simp) x))
    dsimp only at hm
    rw [hm, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have h0' : ∫ x : E, (f x * (euclidGrad φ x).ofLp i + (euclidGrad f x).ofLp i * φ x) = 0 := by
    rwa [← integral_congr_ae (Eventually.of_forall hpt)]
  clear h0; rename' h0' => h0
  rw [integral_add hi1 hi2] at h0
  linarith

private lemma norm_ofLp_le (i : Fin 2) (v : E) : ‖v.ofLp i‖ ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

private lemma bdd_of_compactSupport {f : E → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact le_trans (hC x hx) (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma bdd_grad_of_test {f : E → ℝ} (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖euclidGrad f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn (cont_euclidGrad hc).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact le_trans (hC x hx) (le_max_left _ _)
  · simp [euclidGrad_eq_zero_of_notMem_tsupport hx]

private lemma memSobolevW1p_of_smooth_bdd {U : Set E} (hUb : Bornology.IsBounded U)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    MemSobolevW1p 3 U f (euclidGrad f) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  obtain ⟨C1, _, hC1⟩ := bdd_of_compactSupport hf.continuous hs
  obtain ⟨C2, _, hC2⟩ := bdd_grad_of_test hf hs
  refine ⟨hasWeakGrad_of_smooth hf,
    MemLp.of_bound hf.continuous.aestronglyMeasurable.restrict C1
      (Eventually.of_forall hC1),
    MemLp.of_bound (cont_euclidGrad hf).aestronglyMeasurable.restrict C2
      (Eventually.of_forall hC2)⟩

private noncomputable def bumpF : ContDiffBump (0 : E) :=
  ⟨5 / 4, 7 / 4, by norm_num, by norm_num⟩

private noncomputable def bumpChi : ContDiffBump (0 : E) :=
  ⟨4 / 3, 5 / 3, by norm_num, by norm_num⟩

private noncomputable def mollBump (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : E) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩

private lemma weakGrad_mul_bumpChi {u : E → ℝ} {gu : E → E}
    (hu : MemSobolevW1p 3 bigBall u gu) {η : E → ℝ} (hη : IsTestFunction bigBall η) (i : Fin 2) :
    ∫ x in bigBall, bumpChi x * u x * (euclidGrad η x).ofLp i =
      -∫ x in bigBall,
        (bumpChi x * (gu x).ofLp i + u x * (euclidGrad bumpChi x).ofLp i) * η x := by
  have hfin : volume bigBall < ⊤ := (isBounded_ball (x := (0 : E)) (r := 3)).measure_lt_top
  have : IsFiniteMeasure (volume.restrict bigBall) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hiu : IntegrableOn u bigBall volume :=
    hu.2.1.integrable one_le_ofReal3
  have higu : IntegrableOn gu bigBall volume :=
    hu.2.2.integrable one_le_ofReal3
  have higu_i : IntegrableOn (fun x => (gu x).ofLp i) bigBall volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp higu
  have hχc : ContDiff ℝ ∞ (bumpChi : E → ℝ) := bumpChi.contDiff
  have hχs : HasCompactSupport (bumpChi : E → ℝ) := bumpChi.hasCompactSupport
  have hχη : IsTestFunction bigBall ((bumpChi : E → ℝ) * η) :=
    ⟨hχc.mul hη.1, hη.2.1.mul_left, fun x hx => hη.2.2 (tsupport_mul_subset_right hx)⟩
  have h1 := hu.1.2.2 ((bumpChi : E → ℝ) * η) hχη i
  have hpt1 : ∀ x, (euclidGrad ((bumpChi : E → ℝ) * η) x).ofLp i =
      bumpChi x * (euclidGrad η x).ofLp i + (euclidGrad bumpChi x).ofLp i * η x := fun x => by
    have hm := congr_arg (fun v : E => v.ofLp i)
      (euclidGrad_mul (hχc.differentiable (by simp) x) (hη.1.differentiable (by simp) x))
    dsimp only at hm
    rw [hm, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨Cχ, _, hCχ⟩ := bdd_of_compactSupport hχc.continuous hχs
  obtain ⟨Cgχ, _, hCgχ⟩ := bdd_grad_of_test hχc hχs
  obtain ⟨Cη, _, hCη⟩ := bdd_of_compactSupport hη.1.continuous hη.2.1
  obtain ⟨Cgη, _, hCgη⟩ := bdd_grad_of_test hη.1 hη.2.1
  have bm : ∀ {a b : E → ℝ}, Integrable a (volume.restrict bigBall) → Continuous b →
      (∃ C, ∀ x, ‖b x‖ ≤ C) → IntegrableOn (fun x => a x * b x) bigBall volume := by
    intro a b ha hb ⟨C, hC⟩
    have h1 : IntegrableOn (fun x => b x * a x) bigBall volume :=
      (ha.norm.const_mul (max C 0)).mono'
        (hb.aestronglyMeasurable.restrict.mul ha.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (norm_nonneg (a x)))
    simpa only [mul_comm] using h1
  have hbi : ∀ {q : E → E} {C : ℝ}, (∀ x, ‖q x‖ ≤ C) → ∀ x, ‖(q x).ofLp i‖ ≤ C :=
    fun hC x => (norm_ofLp_le i _).trans (hC x)
  have hi_u1 : IntegrableOn (fun x => u x * (bumpChi x * (euclidGrad η x).ofLp i)) bigBall volume :=
    bm hiu (hχc.continuous.mul ((EuclideanSpace.proj i).continuous.comp (cont_euclidGrad hη.1)))
      ⟨Cχ * Cgη, fun x => by
        rw [norm_mul]; exact mul_le_mul (hCχ x) (hbi hCgη x) (norm_nonneg _) (by positivity)⟩
  have hi_u2 : IntegrableOn (fun x => u x * ((euclidGrad bumpChi x).ofLp i * η x)) bigBall volume :=
    bm hiu (((EuclideanSpace.proj i).continuous.comp (cont_euclidGrad hχc)).mul hη.1.continuous)
      ⟨Cgχ * Cη, fun x => by
        rw [norm_mul]; exact mul_le_mul (hbi hCgχ x) (hCη x) (norm_nonneg _) (by positivity)⟩
  have hi_gu : IntegrableOn (fun x => (gu x).ofLp i * (bumpChi x * η x)) bigBall volume :=
    bm higu_i (hχc.continuous.mul hη.1.continuous) ⟨Cχ * Cη, fun x => by
      rw [norm_mul]; exact mul_le_mul (hCχ x) (hCη x) (norm_nonneg _) (by positivity)⟩
  have h1' : ∫ x in bigBall, bumpChi x * u x * (euclidGrad η x).ofLp i =
      -∫ x in bigBall, (bumpChi x * (gu x).ofLp i + u x * (euclidGrad bumpChi x).ofLp i) * η x := by
    have hlhs : ∫ x in bigBall, u x * (euclidGrad ((bumpChi : E → ℝ) * η) x).ofLp i =
        (∫ x in bigBall, bumpChi x * u x * (euclidGrad η x).ofLp i) +
        (∫ x in bigBall, u x * ((euclidGrad bumpChi x).ofLp i * η x)) := by
      simp_rw [hpt1, mul_add]
      rw [integral_add hi_u1 hi_u2]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hrhs : ∫ x in bigBall, (bumpChi x * (gu x).ofLp i +
          u x * (euclidGrad bumpChi x).ofLp i) * η x =
        (∫ x in bigBall, (gu x).ofLp i * (bumpChi x * η x)) +
        (∫ x in bigBall, u x * ((euclidGrad bumpChi x).ofLp i * η x)) := by
      have hi_gu' : IntegrableOn (fun x => bumpChi x * (gu x).ofLp i * η x) bigBall volume :=
        hi_gu.congr_fun (fun x _ => by ring) isOpen_ball.measurableSet
      have hi_u2' : IntegrableOn (fun x => u x * (euclidGrad bumpChi x).ofLp i * η x) bigBall volume :=
        hi_u2.congr_fun (fun x _ => by ring) isOpen_ball.measurableSet
      simp_rw [add_mul]
      rw [integral_add hi_gu' hi_u2']
      congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hlhs] at h1
    rw [hrhs]
    have h1s : ∫ x in bigBall, (gu x).ofLp i * (((bumpChi : E → ℝ) * η) x) =
        ∫ x in bigBall, (gu x).ofLp i * (bumpChi x * η x) := rfl
    linarith
  exact h1'

private lemma int_bdd_mul_B {a b : E → ℝ} {C : ℝ} (ha : IntegrableOn a bigBall volume)
    (hb : Continuous b) (hC : ∀ x, ‖b x‖ ≤ C) :
    IntegrableOn (fun x => b x * a x) bigBall volume :=
  (ha.norm.const_mul (max C 0)).mono'
    (hb.aestronglyMeasurable.restrict.mul ha.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (norm_nonneg _))

private lemma weakGrad_f2 {w0 : E → ℝ} (hw0c : ContDiff ℝ ∞ w0)
    {η : E → ℝ} (hη : IsTestFunction bigBall η) (i : Fin 2) :
    ∫ x in bigBall, (1 - bumpChi x) * w0 x * (euclidGrad η x).ofLp i =
      -∫ x in bigBall,
        ((1 - bumpChi x) * (euclidGrad w0 x).ofLp i -
          w0 x * (euclidGrad bumpChi x).ofLp i) * η x := by
  have hχc : ContDiff ℝ ∞ (bumpChi : E → ℝ) := bumpChi.contDiff
  let f2 : E → ℝ := fun x => (1 - bumpChi x) * w0 x
  have hf2c : ContDiff ℝ ∞ f2 := (contDiff_const.sub hχc).mul hw0c
  have h2 := (hasWeakGrad_of_smooth (U := bigBall) hf2c).2.2 η hη i
  have hf2g : ∀ x, (euclidGrad f2 x).ofLp i =
      (1 - bumpChi x) * (euclidGrad w0 x).ofLp i - w0 x * (euclidGrad bumpChi x).ofLp i := fun x => by
    have hd1 : DifferentiableAt ℝ (fun y => 1 - bumpChi y) x :=
      ((contDiff_const.sub hχc).differentiable (by simp) x)
    have hm := congr_arg (fun v : E => v.ofLp i)
      (euclidGrad_mul hd1 (hw0c.differentiable (by simp) x))
    have hsub : (euclidGrad (fun y => 1 - bumpChi y) x).ofLp i = -(euclidGrad bumpChi x).ofLp i := by
      have hs : HasFDerivAt (fun y : E => (1 : ℝ) - bumpChi y) (-(fderiv ℝ bumpChi x)) x := by
        simpa using (hχc.differentiable (by simp) x).hasFDerivAt.const_sub (1 : ℝ)
      change (fderiv ℝ (fun y => (1 : ℝ) - bumpChi y) x) (EuclideanSpace.single i 1) = _
      rw [hs.fderiv]; rfl
    change (euclidGrad ((fun y => 1 - bumpChi y) * w0) x).ofLp i = _
    dsimp only at hm
    rw [hm, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hsub]
    ring
  simpa only [f2, hf2g] using h2

private lemma int_mul_bumpChi_terms {u : E → ℝ} {gu : E → E}
    (hu : MemSobolevW1p 3 bigBall u gu) {η : E → ℝ} (hη : IsTestFunction bigBall η)
    (i : Fin 2) :
    IntegrableOn (fun x => bumpChi x * u x * (euclidGrad η x).ofLp i) bigBall volume ∧
      IntegrableOn (fun x => (bumpChi x * (gu x).ofLp i +
        u x * (euclidGrad bumpChi x).ofLp i) * η x) bigBall volume := by
  have : IsFiniteMeasure (volume.restrict bigBall) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (isBounded_ball (x := (0 : E)) (r := 3)).measure_lt_top⟩
  have hiu : IntegrableOn u bigBall volume := hu.2.1.integrable one_le_ofReal3
  have higu_i : IntegrableOn (fun x => (gu x).ofLp i) bigBall volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hu.2.2.integrable one_le_ofReal3)
  have hχc : ContDiff ℝ ∞ (bumpChi : E → ℝ) := bumpChi.contDiff
  have hχs : HasCompactSupport (bumpChi : E → ℝ) := bumpChi.hasCompactSupport
  obtain ⟨Cχ, hCχ0, hCχ⟩ := bdd_of_compactSupport hχc.continuous hχs
  obtain ⟨Cgχ, hCgχ0, hCgχ⟩ := bdd_grad_of_test hχc hχs
  obtain ⟨Cη, _, hCη⟩ := bdd_of_compactSupport hη.1.continuous hη.2.1
  obtain ⟨Cgη, _, hCgη⟩ := bdd_grad_of_test hη.1 hη.2.1
  refine ⟨?_, ?_⟩
  · exact (int_bdd_mul_B (a := u) (b := fun x => bumpChi x * (euclidGrad η x).ofLp i)
      (C := Cχ * Cgη) hiu
      (hχc.continuous.mul ((EuclideanSpace.proj i).continuous.comp (cont_euclidGrad hη.1)))
      fun x => by
        rw [norm_mul]
        exact mul_le_mul (hCχ x) ((norm_ofLp_le i _).trans (hCgη x)) (norm_nonneg _) hCχ0).congr_fun
      (fun x _ => by dsimp only; ring) isOpen_ball.measurableSet
  · have h1a : IntegrableOn (fun x => bumpChi x * (gu x).ofLp i * η x) bigBall volume :=
      (int_bdd_mul_B (a := fun x => (gu x).ofLp i) (b := fun x => bumpChi x * η x)
        (C := Cχ * Cη) higu_i (hχc.continuous.mul hη.1.continuous) fun x => by
          rw [norm_mul]
          exact mul_le_mul (hCχ x) (hCη x) (norm_nonneg _) hCχ0).congr_fun
        (fun x _ => by dsimp only; ring) isOpen_ball.measurableSet
    have h1b : IntegrableOn (fun x => u x * (euclidGrad bumpChi x).ofLp i * η x) bigBall volume :=
      (int_bdd_mul_B (a := u) (b := fun x => (euclidGrad bumpChi x).ofLp i * η x)
        (C := Cgχ * Cη) hiu
        (((EuclideanSpace.proj i).continuous.comp (cont_euclidGrad hχc)).mul hη.1.continuous)
        fun x => by
          rw [norm_mul]
          exact mul_le_mul ((norm_ofLp_le i _).trans (hCgχ x)) (hCη x) (norm_nonneg _)
            hCgχ0).congr_fun
        (fun x _ => by dsimp only; ring) isOpen_ball.measurableSet
    exact (h1a.add h1b).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring)
      isOpen_ball.measurableSet

private lemma int_compact_mul_B {a b : E → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hbs : HasCompactSupport b) :
    IntegrableOn (fun x => a x * b x) bigBall volume :=
  ((ha.mul hb).integrable_of_hasCompactSupport hbs.mul_left).integrableOn

private lemma weakGrad_h_identity_full {u : E → ℝ} {gu : E → E}
    (hu : MemSobolevW1p 3 bigBall u gu) {φ : E → ℝ} (hφ : IsTestFunction annulus φ) :
    let w0 : E → ℝ := fun x => bumpF x + φ x
    let h : E → ℝ := fun x => bumpChi x * u x + (1 - bumpChi x) * w0 x
    let gh : E → E := fun x =>
      bumpChi x • gu x + u x • euclidGrad bumpChi x +
        (1 - bumpChi x) • euclidGrad w0 x - w0 x • euclidGrad bumpChi x
    ∀ η : E → ℝ, IsTestFunction bigBall η → ∀ i : Fin 2,
      ∫ x in bigBall, h x * (euclidGrad η x).ofLp i = -∫ x in bigBall, (gh x).ofLp i * η x := by
  intro w0 h gh η hη i
  obtain ⟨hi_u1', hi_g1⟩ := int_mul_bumpChi_terms hu hη i
  have hχc : ContDiff ℝ ∞ (bumpChi : E → ℝ) := bumpChi.contDiff
  have hw0c : ContDiff ℝ ∞ w0 := (bumpF.contDiff (n := (⊤ : ℕ∞))).add hφ.1
  have hpi : Continuous (fun v : E => v.ofLp i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hgη_s : HasCompactSupport (fun x => (euclidGrad η x).ofLp i) :=
    HasCompactSupport.of_support_subset_isCompact hη.2.1.isCompact fun x hx => by
      by_contra hnot
      exact hx (by simp [euclidGrad_eq_zero_of_notMem_tsupport hnot])
  have hi_f2_1 : IntegrableOn (fun x => (1 - bumpChi x) * w0 x * (euclidGrad η x).ofLp i)
      bigBall volume :=
    int_compact_mul_B ((continuous_const.sub hχc.continuous).mul hw0c.continuous)
      (hpi.comp (cont_euclidGrad hη.1)) hgη_s
  have hi_f2_2 : IntegrableOn (fun x => ((1 - bumpChi x) * (euclidGrad w0 x).ofLp i -
      w0 x * (euclidGrad bumpChi x).ofLp i) * η x) bigBall volume :=
    int_compact_mul_B
      (((continuous_const.sub hχc.continuous).mul (hpi.comp (cont_euclidGrad hw0c))).sub
        (hw0c.continuous.mul (hpi.comp (cont_euclidGrad hχc))))
      hη.1.continuous hη.2.1
  have hlhs : ∫ x in bigBall, h x * (euclidGrad η x).ofLp i =
      (∫ x in bigBall, bumpChi x * u x * (euclidGrad η x).ofLp i) +
      (∫ x in bigBall, (1 - bumpChi x) * w0 x * (euclidGrad η x).ofLp i) := by
    rw [← integral_add hi_u1' hi_f2_1]
    exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)
  have hrhs : ∫ x in bigBall, (gh x).ofLp i * η x =
      (∫ x in bigBall, (bumpChi x * (gu x).ofLp i +
        u x * (euclidGrad bumpChi x).ofLp i) * η x) +
      (∫ x in bigBall, ((1 - bumpChi x) * (euclidGrad w0 x).ofLp i -
        w0 x * (euclidGrad bumpChi x).ofLp i) * η x) := by
    rw [← integral_add hi_g1 hi_f2_2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [gh, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hlhs, weakGrad_mul_bumpChi hu hη i, weakGrad_f2 hw0c hη i, hrhs]; ring

private lemma mollify_test_and_grad {h : E → ℝ} {gh : E → E} {R : ℝ}
    (_hR0 : 0 < R) (_hR2 : R < 2)
    (hh_int : Integrable h volume) (hgh_int : Integrable gh volume)
    (hh_supp : ∀ x, R < ‖x‖ → h x = 0) (hgh_supp : ∀ x, R < ‖x‖ → gh x = 0)
    (hwk : ∀ η : E → ℝ, IsTestFunction bigBall η → ∀ i : Fin 2,
      ∫ x in bigBall, h x * (euclidGrad η x).ofLp i = -∫ x in bigBall, (gh x).ofLp i * η x)
    {δ : ℝ} (hδ : 0 < δ) (hδR : R + δ < 2) (hδ4 : δ < 1 / 4) :
    let ρ : E → ℝ := (mollBump δ hδ).normed volume
    let hδf : E → ℝ := fun x => ∫ y : E, h y * ρ (x - y)
    IsTestFunction bigBall hδf ∧
      ∀ x : E, euclidGrad hδf x = ∫ y : E, ρ (x - y) • gh y := by
  intro ρ hδf
  have hρc : ContDiff ℝ ∞ ρ := (mollBump δ hδ).contDiff_normed
  have hρ_zero : ∀ z : E, δ ≤ ‖z‖ → ρ z = 0 := fun z hz => by
    refine Function.notMem_support.mp fun hm => ?_
    rw [(mollBump δ hδ).support_normed_eq, mem_ball, dist_zero_right] at hm
    exact not_lt.mpr hz hm
  have hρs : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) δ) fun z hz => by
      rw [(mollBump δ hδ).support_normed_eq] at hz
      exact ball_subset_closedBall hz
  have hconv_eq : hδf = MeasureTheory.convolution h ρ (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    rfl
  have hhδ_smooth : ContDiff ℝ ∞ hδf := by
    rw [hconv_eq]
    exact hρs.contDiff_convolution_right _ hh_int.locallyIntegrable hρc
  have hhδ_zero : ∀ x : E, R + δ < ‖x‖ → hδf x = 0 := fun x hx => by
    dsimp [hδf]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : R < ‖y‖
    · simp [hh_supp y hy]
    · have hle : ‖y‖ ≤ R := not_lt.mp hy
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x - y) y
      have hxy : δ ≤ ‖x - y‖ := by linarith [hx, hle, htri]
      simp [hρ_zero _ hxy]
  have htsupp_sub : tsupport hδf ⊆ closedBall (0 : E) (R + δ) :=
    closure_minimal (fun x hx => by
      rw [mem_closedBall, dist_zero_right]
      exact not_lt.mp fun hlt => hx (hhδ_zero x hlt)) isClosed_closedBall
  have htest : IsTestFunction bigBall hδf :=
    ⟨hhδ_smooth, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + δ))
      ((subset_tsupport hδf).trans htsupp_sub),
      htsupp_sub.trans fun x hx => by
        rw [mem_closedBall, dist_zero_right] at hx
        simp only [bigBall, mem_ball, dist_zero_right]; linarith⟩
  refine ⟨htest, fun x => ?_⟩
  by_cases hx5 : (5 / 2 : ℝ) ≤ ‖x‖
  · have h1 : euclidGrad hδf x = 0 := by
      refine euclidGrad_eq_zero_of_notMem_tsupport fun hm => ?_
      have := htsupp_sub hm
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    have h2 : ∫ y : E, ρ (x - y) • gh y = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : R < ‖y‖
      · simp [hgh_supp y hy]
      · have hle : ‖y‖ ≤ R := not_lt.mp hy
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x - y) y
        have hxy : δ ≤ ‖x - y‖ := by linarith [hx5, _hR2, hδ4, hle, htri]
        simp [hρ_zero _ hxy]
    rw [h1, h2]
  · push Not at hx5
    obtain ⟨Cgρ, _, hCgρ⟩ := bdd_grad_of_test hρc hρs
    have hder_i : ∀ i : Fin 2, (euclidGrad hδf x).ofLp i =
        ∫ y : E, h y * (euclidGrad ρ (x - y)).ofLp i := fun i => by
      let ei : E := EuclideanSpace.single i 1
      have hfd : HasDerivAt (fun t : ℝ => ∫ y : E, h y * ρ (x + t • ei - y))
          (∫ y : E, h y * (euclidGrad ρ (x - y)).ofLp i) 0 := by
        have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun (t : ℝ) (y : E) => h y * ρ (x + t • ei - y))
          (F' := fun (t : ℝ) (y : E) => h y * (euclidGrad ρ (x + t • ei - y)).ofLp i)
          (bound := fun y : E => ‖h y‖ * Cgρ)
          (Metric.ball_mem_nhds (0 : ℝ) one_pos)
          (Eventually.of_forall fun t =>
            hh_int.aestronglyMeasurable.mul
              (hρc.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (by
            obtain ⟨Cρ, _, hCρ⟩ := bdd_of_compactSupport hρc.continuous hρs
            have hcρ : Continuous fun y : E => ρ (x - y) :=
              hρc.continuous.comp ((continuous_const (y := x)).sub continuous_id)
            have hi0 : Integrable (fun y : E => h y * ρ (x - y)) volume :=
              (hh_int.norm.mul_const Cρ).mono'
                (hh_int.aestronglyMeasurable.mul hcρ.aestronglyMeasurable)
                (Eventually.of_forall fun y => by
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hCρ _) (norm_nonneg _))
            simpa only [zero_smul, add_zero] using hi0)
          (hh_int.aestronglyMeasurable.mul
            (((EuclideanSpace.proj i).continuous.comp (cont_euclidGrad hρc)).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y t _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              ((norm_ofLp_le i _).trans (hCgρ _)) (norm_nonneg _))
          (hh_int.norm.mul_const Cgρ)
          (Eventually.of_forall fun y t _ => by
            have hlin : HasDerivAt (fun s : ℝ => x + s • ei - y) ei t := by
              simpa using ((hasDerivAt_id t).smul_const ei).const_add x |>.sub_const y
            have hcomp := ((hρc.differentiable (by simp) (x + t • ei - y)).hasFDerivAt).comp_hasDerivAt t hlin
            exact hcomp.const_mul (h y))
        simpa [zero_smul, add_zero] using hres.2
      have hchain : HasDerivAt (fun t : ℝ => hδf (x + t • ei)) ((euclidGrad hδf x).ofLp i) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => x + t • ei) ei 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
        have hx0 : x + (0 : ℝ) • ei = x := by simp
        have hda : HasFDerivAt hδf (fderiv ℝ hδf x) (x + (0 : ℝ) • ei) := by
          rw [hx0]; exact (hhδ_smooth.differentiable (by simp) x).hasFDerivAt
        exact hda.comp_hasDerivAt 0 hlin
      exact tendsto_nhds_unique hchain.tendsto_slope_zero hfd.tendsto_slope_zero
    let η : E → ℝ := fun y => ρ (x - y)
    have hη_test : IsTestFunction bigBall η := by
      have hηc : ContDiff ℝ ∞ η := hρc.comp (contDiff_const.sub contDiff_id)
      have hη_sub : tsupport η ⊆ closedBall x δ :=
        closure_minimal (fun y hy => by
          rw [mem_closedBall, dist_eq_norm']
          exact not_lt.mp fun hlt => hy (hρ_zero (x - y) hlt.le)) isClosed_closedBall
      refine ⟨hηc, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ)
        ((subset_tsupport η).trans hη_sub), hη_sub.trans fun y hy => ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hy
      simp only [bigBall, mem_ball, dist_zero_right]
      have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa only [add_sub_cancel] using norm_add_le x (y - x)
      linarith
    have hη_grad : ∀ y i, (euclidGrad η y).ofLp i = -(euclidGrad ρ (x - y)).ofLp i := fun y i => by
      change (fderiv ℝ η y) (EuclideanSpace.single i 1) = _
      have hd : HasFDerivAt η (-(fderiv ℝ ρ (x - y))) y := by
        have hsub : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
          simpa using (hasFDerivAt_id y).const_sub x
        exact ((hρc.differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub).congr_fderiv
          (by ext v; simp)
      rw [hd.fderiv]; simp [euclidGrad]
    ext i
    rw [hder_i i]
    have hwk_i := hwk η hη_test i
    simp_rw [hη_grad, mul_neg, integral_neg] at hwk_i
    have hset1 : ∫ y in bigBall, h y * (euclidGrad ρ (x - y)).ofLp i =
        ∫ y, h y * (euclidGrad ρ (x - y)).ofLp i :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        have hny : R < ‖y‖ := by
          simp only [bigBall, mem_ball, dist_zero_right, not_lt] at hy; linarith
        simp [hh_supp y hny]
    have hset2 : ∫ y in bigBall, (gh y).ofLp i * η y = ∫ y, (gh y).ofLp i * η y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        have hny : R < ‖y‖ := by
          simp only [bigBall, mem_ball, dist_zero_right, not_lt] at hy; linarith
        simp [hgh_supp y hny]
    rw [hset1, hset2] at hwk_i
    have hproj : ((∫ y : E, ρ (x - y) • gh y).ofLp i) = ∫ y : E, ρ (x - y) * (gh y).ofLp i := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (by
          obtain ⟨Cρ, _, hCρ⟩ := bdd_of_compactSupport hρc.continuous hρs
          exact (hgh_int.norm.const_mul Cρ).mono'
            ((hρc.continuous.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable.smul
              hgh_int.aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCρ _) (norm_nonneg _)) :
          Integrable (fun y : E => ρ (x - y) • gh y) volume)
      simpa using this.symm
    rw [hproj]
    have heq : ∫ y, (gh y).ofLp i * η y = ∫ y, ρ (x - y) * (gh y).ofLp i :=
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    linarith

private lemma memLp3_of_integrable {f : E → E} (hfm : AEStronglyMeasurable f volume)
    (hfi : Integrable (fun x => ‖f x‖ ^ 3) volume) : MemLp f (ENNReal.ofReal 3) volume := by
  refine ⟨hfm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)]
  have heq : ∀ x, ‖f x‖ₑ ^ (3 : ℝ) = ENNReal.ofReal (‖f x‖ ^ 3) := fun x => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp_rw [heq, ← ofReal_integral_eq_lintegral_ofReal hfi
    (Eventually.of_forall fun _ => by positivity)]
  exact ENNReal.ofReal_lt_top

private lemma memLp3_norm_cube {α : Type*} [NormedAddCommGroup α] {μ : Measure E} {f : E → α}
    (hf : MemLp f (ENNReal.ofReal 3) μ) : Integrable (fun x => ‖f x‖ ^ 3) μ := by
  have h3 : ENNReal.ofReal 3 = ((3 : ℕ) : ENNReal) := by norm_num
  rw [h3] at hf
  exact hf.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)

private lemma cube_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b), mul_nonneg ha hb]

private lemma jensen_cube_moll {ρ : E → ℝ} (hρ_nn : ∀ z, 0 ≤ ρ z)
    (hρ_c : Continuous ρ) (hρ_s : HasCompactSupport ρ) (hρ_one : ∫ z, ρ z = 1)
    {g : E → E} (hg : MemLp g (ENNReal.ofReal 3) volume) :
    Integrable (fun x : E => ‖∫ y : E, ρ (x - y) • g y‖ ^ 3) volume ∧
      ∫ x : E, ‖∫ y : E, ρ (x - y) • g y‖ ^ 3 ≤ ∫ x : E, ‖g x‖ ^ 3 := by
  have hg3 : Integrable (fun x : E => ‖g x‖ ^ 3) volume := by
    exact memLp3_norm_cube (hg)
  have hgi_loc : LocallyIntegrable g volume :=
    hg.locallyIntegrable one_le_ofReal3
  have hρ_int : Integrable ρ volume := hρ_c.integrable_of_hasCompactSupport hρ_s
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hρ_s.isCompact.isBounded
  have hpt : ∀ x : E, ‖∫ y : E, ρ (x - y) • g y‖ ^ 3 ≤ ∫ z : E, ρ z * ‖g (x - z)‖ ^ 3 := by
    intro x
    have hsub : ∫ y : E, ρ (x - y) • g y = ∫ z : E, ρ z • g (x - z) := by
      simpa using integral_sub_left_eq_self (fun y => ρ y • g (x - y)) volume x |> fun h => by
        simpa [sub_sub_cancel] using (integral_sub_left_eq_self (fun y => ρ (x - y) • g y) volume x).symm
    have hchg : ∫ y : E, ρ (x - y) • g y = ∫ z : E, ρ z • g (x - z) := by
      rw [← integral_sub_left_eq_self (fun y => ρ (x - y) • g y) volume x]
      simp [sub_sub_cancel]
    clear hsub; rw [hchg]
    have hgi_shift : Integrable (fun z : E => ρ z * ‖g (x - z)‖) volume := by
      obtain ⟨Cρ, _, hCρ⟩ := bdd_of_compactSupport hρ_c hρ_s
      have hK : IntegrableOn (fun z => ‖g (x - z)‖) (tsupport ρ) volume := by
        have himg : IntegrableOn (fun y => ‖g y‖) ((fun z => x - z) '' tsupport ρ) volume :=
          (hgi_loc.integrableOn_isCompact (hρ_s.isCompact.image (by fun_prop))).norm
        have hmp : MeasurePreserving (fun z : E => x - z) volume volume :=
          ⟨measurable_const.sub measurable_id, Measure.map_sub_left_eq_self volume x⟩
        have hpre : (fun z => x - z) ⁻¹' ((fun z => x - z) '' tsupport ρ) = tsupport ρ :=
          preimage_image_eq _ sub_right_injective
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr himg
      have hKb : IntegrableOn (fun z => ρ z * ‖g (x - z)‖) (tsupport ρ) volume :=
        (hK.norm.const_mul Cρ).mono' (hρ_c.aestronglyMeasurable.restrict.mul hK.aestronglyMeasurable)
          (Eventually.of_forall fun z => by
            rw [norm_mul, norm_norm]; exact mul_le_mul_of_nonneg_right (hCρ z) (norm_nonneg _))
      exact hKb.integrable_of_forall_notMem_eq_zero fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport hz]
    have hg3_shift : Integrable (fun z : E => ρ z * ‖g (x - z)‖ ^ 3) volume := by
      obtain ⟨Cρ, _, hCρ⟩ := bdd_of_compactSupport hρ_c hρ_s
      have hshift : Integrable (fun z : E => ‖g (x - z)‖ ^ 3) volume :=
        hg3.comp_sub_left x
      exact (hshift.norm.const_mul Cρ).mono'
        (hρ_c.aestronglyMeasurable.mul hshift.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCρ z) (norm_nonneg _))
    set I : ℝ := ∫ z : E, ρ z * ‖g (x - z)‖
    have hle1 : ‖∫ z : E, ρ z • g (x - z)‖ ≤ I :=
      (norm_integral_le_integral_norm _).trans <| le_of_eq <|
        integral_congr_ae (Eventually.of_forall fun z => by
          dsimp; rw [norm_smul, Real.norm_of_nonneg (hρ_nn z)])
    have hI_nn : 0 ≤ I := integral_nonneg fun z => mul_nonneg (hρ_nn z) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hle1 3).trans ?_
    by_cases hI0 : I = 0
    · rw [hI0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact integral_nonneg fun z => mul_nonneg (hρ_nn z) (by positivity)
    · have hIp : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
      have hyoung : ∀ z, ρ z * (3 * I ^ 2 * ‖g (x - z)‖) ≤
          ρ z * ‖g (x - z)‖ ^ 3 + 2 * I ^ 3 * ρ z := fun z => by
        have hnn : 0 ≤ (‖g (x - z)‖ - I) ^ 2 * (‖g (x - z)‖ + 2 * I) := mul_nonneg (sq_nonneg _) (by positivity)
        nlinarith [hρ_nn z]
      have hint_l : Integrable (fun z => ρ z * (3 * I ^ 2 * ‖g (x - z)‖)) volume := by
        exact (hgi_shift.const_mul (3 * I ^ 2)).congr (Eventually.of_forall fun z => by dsimp; ring)
      have hint_r : Integrable (fun z => ρ z * ‖g (x - z)‖ ^ 3 + 2 * I ^ 3 * ρ z) volume :=
        hg3_shift.add (hρ_int.const_mul (2 * I ^ 3))
      have hint := integral_mono hint_l hint_r hyoung
      have hl : ∫ z, ρ z * (3 * I ^ 2 * ‖g (x - z)‖) = 3 * I ^ 3 := by
        have : (fun z => ρ z * (3 * I ^ 2 * ‖g (x - z)‖)) =
            fun z => (3 * I ^ 2) * (ρ z * ‖g (x - z)‖) := by ext z; ring
        rw [this, integral_const_mul]; change 3 * I ^ 2 * I = 3 * I ^ 3; ring
      rw [hl, integral_add hg3_shift (hρ_int.const_mul _), integral_const_mul, hρ_one,
        mul_one] at hint
      linarith
  have _ := hR
  have hprod_asm : AEStronglyMeasurable
      (Function.uncurry fun x z : E => ρ z * ‖g (x - z)‖ ^ 3) (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : E × E => ρ p.2) (volume.prod volume) :=
      hρ_c.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hqmp : Measure.QuasiMeasurePreserving (fun p : E × E => p.1 - p.2)
        (volume.prod volume) volume := by
      have hsh : MeasurePreserving (fun p : E × E => (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        measurePreserving_sub_prod (μ := volume) (ν := volume)
      simpa [Function.comp_def] using
        Measure.quasiMeasurePreserving_fst.comp hsh.quasiMeasurePreserving
    have h2 : AEStronglyMeasurable (fun p : E × E => ‖g (p.1 - p.2)‖ ^ 3) (volume.prod volume) :=
      hg3.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    exact h1.mul h2
  have hprod_int : Integrable (Function.uncurry fun x z : E => ρ z * ‖g (x - z)‖ ^ 3)
      (volume.prod volume) := by
    rw [integrable_prod_iff' hprod_asm]
    refine ⟨Eventually.of_forall fun z => (hg3.comp_sub_right z).const_mul (ρ z), ?_⟩
    · dsimp only [Function.uncurry]
      have heq : (fun z : E => ∫ x : E, ‖ρ z * ‖g (x - z)‖ ^ 3‖) =
          fun z : E => ρ z * ∫ x : E, ‖g x‖ ^ 3 := by
        ext z
        simp_rw [norm_mul, Real.norm_of_nonneg (hρ_nn z),
          Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), integral_const_mul,
          integral_sub_right_eq_self (fun x => ‖g x‖ ^ 3) z]
      rw [heq]; exact hρ_int.mul_const _
  have hF_int : Integrable (fun x : E => ∫ z : E, ρ z * ‖g (x - z)‖ ^ 3) volume :=
    hprod_int.integral_prod_left
  have hF_eq : ∫ x : E, ∫ z : E, ρ z * ‖g (x - z)‖ ^ 3 = ∫ x : E, ‖g x‖ ^ 3 := by
    rw [integral_integral_swap hprod_int]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖g x‖ ^ 3)]
    rw [integral_mul_const, hρ_one, one_mul]
  have hconv_meas : AEStronglyMeasurable (fun x : E => ‖∫ y : E, ρ (x - y) • g y‖ ^ 3) volume := by
    have hc : Continuous fun x : E => ∫ y : E, ρ (x - y) • g y :=
      hρ_s.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hgi_loc hρ_c
    exact (hc.norm.pow 3).aestronglyMeasurable
  have hl_int : Integrable (fun x : E => ‖∫ y : E, ρ (x - y) • g y‖ ^ 3) volume :=
    hF_int.mono' hconv_meas (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt x)
  exact ⟨hl_int, (integral_mono hl_int hF_int hpt).trans hF_eq.le⟩

private lemma mollify_L3_tendsto {g : E → E} (hg : MemLp g (ENNReal.ofReal 3) volume)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x : E,
        ‖(∫ y : E, (mollBump (δ k) (hδ_pos k)).normed volume (x - y) • g y) - g x‖ ^ 3)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < (ε / 64) ^ ((1 : ℝ) / 3) := by positivity
  obtain ⟨gc, hgc_s, hgc_lt, hgc_c, _⟩ :=
    MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le
      ofReal3_ne_top hg (ENNReal.ofReal_pos.mpr hη).ne'
  have hgc_lp : MemLp gc (ENNReal.ofReal 3) volume :=
    hgc_c.memLp_of_hasCompactSupport hgc_s
  have hdiff_lp : MemLp (g - gc) (ENNReal.ofReal 3) volume := hg.sub hgc_lp
  have hdiff_int : ∫ x : E, ‖g x - gc x‖ ^ 3 ≤ ε / 64 := by
    have h1 : eLpNorm (g - gc) (ENNReal.ofReal 3) volume ≤
        ENNReal.ofReal ((ε / 64) ^ ((1 : ℝ) / 3)) := by
      simpa [sub_eq_add_neg] using hgc_lt
    have hlp := MemLp.eLpNorm_eq_integral_rpow_norm ofReal3_ne_zero
      ofReal3_ne_top hdiff_lp
    have hnn : 0 ≤ ∫ x : E, ‖g x - gc x‖ ^ 3 := integral_nonneg fun _ => by positivity
    have hrw : eLpNorm (g - gc) (ENNReal.ofReal 3) volume =
        ENNReal.ofReal ((∫ x : E, ‖g x - gc x‖ ^ 3) ^ ((1 : ℝ) / 3)) := by
      rw [hlp, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)]
      simp [Pi.sub_apply, one_div]
    rw [hrw] at h1
    have hle := (ENNReal.ofReal_le_ofReal_iff hη.le).mp h1
    have hp := pow_le_pow_left₀ (by positivity) hle 3
    have hc1 : ((∫ x : E, ‖g x - gc x‖ ^ 3) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
        ∫ x : E, ‖g x - gc x‖ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
    have hc2 : ((ε / 64) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = ε / 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hc1, hc2] at hp
  obtain ⟨Rg, hRg⟩ := isBounded_iff_forall_norm_le.mp hgc_s.isCompact.isBounded
  set K : Set E := closedBall (0 : E) (max Rg 0 + 1)
  set V : ℝ := (volume K).toReal + 1
  have hVp : 0 < V := by positivity
  set ηu : ℝ := (ε / (64 * V)) ^ ((1 : ℝ) / 3)
  have hηu : 0 < ηu := by positivity
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuous_iff.mp
    (hgc_s.uniformContinuous_of_continuous hgc_c) ηu hηu
  have hev : ∀ᶠ k in atTop, δ k < min r 1 :=
    hδ_lim.eventually (gt_mem_nhds (lt_min hr one_pos))
  filter_upwards [hev] with k hk
  have hkr : δ k < r := lt_of_lt_of_le hk (min_le_left _ _)
  have hk1 : δ k < 1 := lt_of_lt_of_le hk (min_le_right _ _)
  let ρ : E → ℝ := (mollBump (δ k) (hδ_pos k)).normed volume
  have hρc : Continuous ρ := ((mollBump (δ k) (hδ_pos k)).contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hρ_nn : ∀ z, 0 ≤ ρ z := (mollBump (δ k) (hδ_pos k)).nonneg_normed
  have hρ_one : ∫ z, ρ z = 1 := (mollBump (δ k) (hδ_pos k)).integral_normed
  have hρ_s : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (δ k)) fun z hz => by
      rw [(mollBump (δ k) (hδ_pos k)).support_normed_eq] at hz
      exact ball_subset_closedBall hz
  let conv : (E → E) → E → E := fun f x => ∫ y : E, ρ (x - y) • f y
  have hgc_err : ∀ x : E, ‖conv gc x - gc x‖ ≤ ηu := fun x => by
    have h1 : conv gc x - gc x = ∫ z : E, ρ z • (gc (x - z) - gc x) := by
      have hchg : conv gc x = ∫ z : E, ρ z • gc (x - z) := by
        dsimp [conv]
        rw [← integral_sub_left_eq_self (fun y => ρ (x - y) • gc y) volume x]
        simp [sub_sub_cancel]
      have hcst : gc x = ∫ z : E, ρ z • gc x := by
        rw [integral_smul_const, hρ_one, one_smul]
      have hi1 : Integrable (fun z => ρ z • gc (x - z)) volume :=
        (hρc.smul (hgc_c.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hρ_s.smul_right
      have hi2 : Integrable (fun z => ρ z • gc x) volume :=
        (hρc.integrable_of_hasCompactSupport hρ_s).smul_const _
      conv_lhs => rw [hchg]; rhs; rw [hcst]
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun z => (smul_sub _ _ _).symm)
    rw [h1]
    calc ‖∫ z : E, ρ z • (gc (x - z) - gc x)‖
        ≤ ∫ z : E, ‖ρ z • (gc (x - z) - gc x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : E, ρ z * ηu := by
          refine integral_mono
            ((hρc.smul ((hgc_c.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm.integrable_of_hasCompactSupport hρ_s.smul_right.norm)
            ((hρc.integrable_of_hasCompactSupport hρ_s).mul_const ηu) fun z => ?_
          rw [norm_smul, Real.norm_of_nonneg (hρ_nn z)]
          by_cases hz : z ∈ Function.support ρ
          · rw [(mollBump (δ k) (hδ_pos k)).support_normed_eq, mem_ball, dist_zero_right] at hz
            have hd : dist (x - z) x < r := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz.trans hkr
            exact mul_le_mul_of_nonneg_left (huc hd).le (hρ_nn z)
          · rw [Function.notMem_support.mp hz, zero_mul, zero_mul]
      _ = ηu := by rw [integral_mul_const, hρ_one, one_mul]
  have hgc_supp : ∀ x ∉ K, conv gc x - gc x = 0 := fun x hx => by
    have hxn : max Rg 0 + 1 < ‖x‖ := by
      simpa [K, mem_closedBall, dist_zero_right, not_le] using hx
    have hgx : gc x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      by linarith [hRg x hm, le_max_left Rg 0]
    have hcx : conv gc x = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun y => by
      by_cases hy : y ∈ tsupport gc
      · have hxy : δ k ≤ ‖x - y‖ := by
          have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x - y) y
          have hyb : ‖y‖ ≤ Rg := hRg y hy
          have hrm : Rg ≤ max Rg 0 := le_max_left Rg 0
          linarith [htri, hyb, hrm, hxn, hk1]
        have hρ0 : ρ (x - y) = 0 := Function.notMem_support.mp fun hs => by
          rw [(mollBump (δ k) (hδ_pos k)).support_normed_eq, mem_ball, dist_zero_right] at hs
          exact not_lt.mpr hxy hs
        dsimp; rw [hρ0, zero_smul]
      · dsimp; rw [image_eq_zero_of_notMem_tsupport hy, smul_zero])
    rw [hcx, hgx, sub_self]
  have hgc_c_conv : Continuous (fun x => conv gc x - gc x) :=
    (hρ_s.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      hgc_c.locallyIntegrable hρc).sub hgc_c
  have hgc_int3 : Integrable (fun x => ‖conv gc x - gc x‖ ^ 3) volume :=
    (hgc_c_conv.norm.pow 3).integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (max Rg 0 + 1)) fun x hx =>
        by_contra fun hnx => hx (by simp [hgc_supp x hnx])
  have hgc_bd : ∫ x : E, ‖conv gc x - gc x‖ ^ 3 ≤ ε / 64 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hgc_supp x hx]]
    have hle : ∫ x in K, ‖conv gc x - gc x‖ ^ 3 ≤ ∫ _ in K, ηu ^ 3 :=
      setIntegral_mono_on hgc_int3.integrableOn (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        measurableSet_closedBall fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hgc_err x) 3
    have hη3 : ηu ^ 3 = ε / (64 * V) := by
      dsimp [ηu]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [setIntegral_const, smul_eq_mul, Measure.real, hη3] at hle
    refine hle.trans ?_
    have : (volume K).toReal * (ε / (64 * V)) ≤ V * (ε / (64 * V)) :=
      mul_le_mul_of_nonneg_right (by dsimp [V]; linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  obtain ⟨hjm_int, hjm_le⟩ := jensen_cube_moll hρ_nn hρc hρ_s hρ_one hdiff_lp
  have hd3_int : Integrable (fun x => ‖g x - gc x‖ ^ 3) volume := by
    simpa [Pi.sub_apply] using memLp3_norm_cube (hdiff_lp)
  have hpt_split : ∀ x : E, ‖conv g x - g x‖ ^ 3 ≤
      4 * ‖conv (g - gc) x‖ ^ 3 + 16 * ‖conv gc x - gc x‖ ^ 3 + 16 * ‖g x - gc x‖ ^ 3 := by
    intro x
    obtain ⟨Cρ, _, hCρ⟩ := bdd_of_compactSupport hρc hρ_s
    have hconv_sub : conv g x - conv gc x = conv (g - gc) x := by
      have mk_i : ∀ {f : E → E}, MemLp f (ENNReal.ofReal 3) volume →
          Integrable (fun y => ρ (x - y) • f y) volume := by
        intro f hf
        have hloc := hf.locallyIntegrable one_le_ofReal3
        have hB : IntegrableOn f (closedBall x (δ k)) volume :=
          hloc.integrableOn_isCompact (isCompact_closedBall x (δ k))
        have hBi : IntegrableOn (fun y => ρ (x - y) • f y) (closedBall x (δ k)) volume :=
          (hB.norm.const_mul Cρ).mono'
            ((hρc.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable.restrict.smul
              hB.aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              change ‖ρ (x - y) • f y‖ ≤ _
              rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCρ _) (norm_nonneg _))
        exact hBi.integrable_of_forall_notMem_eq_zero fun y hy => by
            rw [mem_closedBall, dist_eq_norm', not_le] at hy
            have h0 : ρ (x - y) = 0 := Function.notMem_support.mp fun hs => by
              rw [(mollBump (δ k) (hδ_pos k)).support_normed_eq, mem_ball, dist_zero_right] at hs
              exact not_lt.mpr hy.le hs
            rw [h0, zero_smul]
      dsimp [conv]
      rw [← integral_sub (mk_i hg) (mk_i hgc_lp)]
      exact integral_congr_ae (Eventually.of_forall fun y => (smul_sub _ _ _).symm)
    have htri1 : ‖conv g x - g x‖ ≤ ‖conv (g - gc) x‖ + (‖conv gc x - gc x‖ + ‖g x - gc x‖) := by
      have heq : conv g x - g x = (conv g x - conv gc x) + ((conv gc x - gc x) - (g x - gc x)) := by
        abel
      rw [heq, hconv_sub]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    have hc1 := pow_le_pow_left₀ (norm_nonneg _) htri1 3
    have hc2 := cube_add_le ‖conv (g - gc) x‖ (‖conv gc x - gc x‖ + ‖g x - gc x‖)
      (norm_nonneg _) (by positivity)
    have hc3 := cube_add_le ‖conv gc x - gc x‖ ‖g x - gc x‖ (norm_nonneg _) (norm_nonneg _)
    linarith
  have hrhs_int : Integrable (fun x : E =>
      4 * ‖conv (g - gc) x‖ ^ 3 + 16 * ‖conv gc x - gc x‖ ^ 3 + 16 * ‖g x - gc x‖ ^ 3) volume :=
    ((hjm_int.const_mul 4).add (hgc_int3.const_mul 16)).add (hd3_int.const_mul 16)
  have hlhs_meas : AEStronglyMeasurable (fun x : E => ‖conv g x - g x‖ ^ 3) volume :=
    (((hρ_s.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (hg.locallyIntegrable one_le_ofReal3) hρc).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow 3)
  have hlhs_int : Integrable (fun x : E => ‖conv g x - g x‖ ^ 3) volume :=
    hrhs_int.mono' hlhs_meas (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt_split x)
  have htot : ∫ x : E, ‖conv g x - g x‖ ^ 3 ≤ 36 * (ε / 64) := by
    have hm := integral_mono hlhs_int hrhs_int hpt_split
    have ha1 := integral_add ((hjm_int.const_mul 4).add (hgc_int3.const_mul 16)) (hd3_int.const_mul 16)
    have ha2 := integral_add (hjm_int.const_mul 4) (hgc_int3.const_mul 16)
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul] at hm

    have hjm' : ∫ x, ‖conv (g - gc) x‖ ^ 3 ≤ ε / 64 :=
      hjm_le.trans (by simpa [Pi.sub_apply] using hdiff_int)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)]
  linarith

private lemma young_two_thirds {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {s : Set E} {f g : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf3 : IntegrableOn (fun x => f x ^ 3) s volume)
    (hg3 : IntegrableOn (fun x => g x ^ 3) s volume)
    (hf2g : IntegrableOn (fun x => f x ^ 2 * g x) s volume)
    (hA_eq : ∫ x in s, f x ^ 3 = A) (hB_eq : ∫ x in s, g x ^ 3 = B) :
    (∫ x in s, f x ^ 2 * g x) ^ 3 ≤ A ^ 2 * B := by
  set J : ℝ := ∫ x in s, f x ^ 2 * g x
  have hJ_nn : 0 ≤ J := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hg_nn x)
  have hstep : ∀ q : ℝ, 0 < q → 3 * J ≤ 2 * q * A + q⁻¹ ^ 2 * B := by
    intro q hq
    let t : ℝ := q ^ ((1 : ℝ) / 3)
    have ht : 0 < t := Real.rpow_pos_of_pos hq _
    have ht3 : t ^ 3 = q := by
      dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
    have hpt : ∀ x, 3 * (f x ^ 2 * g x) ≤ 2 * q * f x ^ 3 + q⁻¹ ^ 2 * g x ^ 3 := fun x => by
      have ha : 0 ≤ t * f x := mul_nonneg ht.le (hf_nn x)
      have hb : 0 ≤ (t ^ 2)⁻¹ * g x := mul_nonneg (by positivity) (hg_nn x)
      have h0 : 0 ≤ (t * f x - (t ^ 2)⁻¹ * g x) ^ 2 * (2 * (t * f x) + (t ^ 2)⁻¹ * g x) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have h1 : (t * f x) ^ 2 * ((t ^ 2)⁻¹ * g x) = f x ^ 2 * g x := by field_simp
      have h2 : ((t ^ 2)⁻¹ * g x) ^ 3 = q⁻¹ ^ 2 * g x ^ 3 := by rw [← ht3]; field_simp
      have h3 : (t * f x) ^ 3 = q * f x ^ 3 := by rw [mul_pow, ht3]
      nlinarith [show (t * f x - (t ^ 2)⁻¹ * g x) ^ 2 * (2 * (t * f x) + (t ^ 2)⁻¹ * g x) =
        2 * (t * f x) ^ 3 + ((t ^ 2)⁻¹ * g x) ^ 3 - 3 * ((t * f x) ^ 2 * ((t ^ 2)⁻¹ * g x))
        by ring]
    have hm := integral_mono (hf2g.const_mul 3)
      ((hf3.const_mul (2 * q)).add (hg3.const_mul (q⁻¹ ^ 2))) hpt
    have hadd := integral_add (hf3.const_mul (2 * q)) (hg3.const_mul (q⁻¹ ^ 2))
    dsimp only [Pi.add_apply] at hm
    rwa [integral_const_mul, hadd, integral_const_mul, integral_const_mul, hA_eq, hB_eq] at hm
  by_cases hAB : A = 0 ∨ B = 0
  · have hJ0 : J = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) hJ_nn
      rw [zero_add]
      rcases hAB with rfl | rfl
      · rcases eq_or_lt_of_le hB with hB0 | hBp
        · have hs := hstep 1 one_pos; rw [← hB0] at hs; linarith
        · set u : ℝ := (B / η) ^ ((1 : ℝ) / 2)
          have hu2 : u ^ 2 = B / η := by
            dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have hs := hstep (u + 1) (by positivity)
          have hle : (u + 1)⁻¹ ^ 2 * B ≤ η := by
            rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
            have hBe : B = η * u ^ 2 := by rw [hu2]; field_simp
            have hu_nn : 0 ≤ u := Real.rpow_nonneg (div_nonneg hBp.le hη.le) _
            nlinarith
          linarith
      · rcases eq_or_lt_of_le hA with hA0 | hAp
        · have hs := hstep 1 one_pos; rw [← hA0] at hs; linarith
        · have hs := hstep (η / (2 * A)) (by positivity)
          have hAe : 2 * (η / (2 * A)) * A = η := by field_simp
          linarith
    rcases hAB with rfl | rfl <;> simp [hJ0]
  · push Not at hAB
    have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAB.1)
    have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hAB.2)
    let q : ℝ := (B / A) ^ ((1 : ℝ) / 3)
    have hq : 0 < q := Real.rpow_pos_of_pos (div_pos hBp hAp) _
    have hq3 : q ^ 3 = B / A := by
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h1 := hstep q hq
    have h2 : q⁻¹ ^ 2 * B = q * A := by
      field_simp; linarith [show B = q ^ 3 * A by rw [hq3]; field_simp]
    have hJle : J ≤ q * A := by linarith
    calc J ^ 3 ≤ (q * A) ^ 3 := pow_le_pow_left₀ hJ_nn hJle 3
      _ = q ^ 3 * A ^ 3 := by ring
      _ = A ^ 2 * B := by rw [hq3]; field_simp

private lemma annulus_grad_lower_bound {φ : E → ℝ} (hφ : IsTestFunction annulus φ) :
    (1 / 5 : ℝ) ^ 3 / 256 ≤ ∫ x in annulus, ‖euclidGrad bumpF x + euclidGrad φ x‖ ^ 3 := by
  let g : E → ℝ := (bumpF : E → ℝ) + φ
  have hgc : ContDiff ℝ ∞ g := bumpF.contDiff.add hφ.1
  have hge : ∀ x, euclidGrad g x = euclidGrad bumpF x + euclidGrad φ x := fun x =>
    euclidGrad_add (f := (bumpF : E → ℝ)) (g := φ)
      ((bumpF.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) x) (hφ.1.differentiable (by simp) x)
  have hg_int : IntegrableOn (fun x => ‖euclidGrad g x‖) annulus volume :=
    ((cont_euclidGrad hgc).norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 2)).mono_set
      (annulus_subset_ball2.trans ball_subset_closedBall)
  have hg3_int : IntegrableOn (fun x => ‖euclidGrad g x‖ ^ 3) annulus volume :=
    (((cont_euclidGrad hgc).norm.pow 3).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) 2)).mono_set (annulus_subset_ball2.trans ball_subset_closedBall)
  have h1d : (1 / 5 : ℝ) ≤ ∫ x in annulus, ‖euclidGrad g x‖ := by
    have hmp := mp_coordEquiv 0
    have hpre : coordEquiv 0 ⁻¹' annulus = {p : ℝ × ℝ | 1 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 4} := by
      ext ⟨t, s⟩
      simp only [mem_preimage, coordEquiv_apply, ↓reduceIte, annulus, mem_ofPred_eq]
      have hns := pt_norm_sq t s
      have hnn := norm_nonneg (pt t s)
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
    let S : Set (ℝ × ℝ) := coordEquiv 0 ⁻¹' annulus
    have hS_open : IsOpen S := isOpen_annulus.preimage (by
      change Continuous fun p : ℝ × ℝ => coordEquiv 0 p
      have hce : (fun p : ℝ × ℝ => coordEquiv 0 p) = fun p => pt p.1 p.2 := funext fun p => by simp [coordEquiv_apply]
      rw [hce]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        (continuous_pi fun j => by fin_cases j <;> dsimp [pt] <;> fun_prop))
    have htr : ∫ x in annulus, ‖euclidGrad g x‖ =
        ∫ p in S, ‖euclidGrad g (pt p.1 p.2)‖ ∂(volume.prod volume) := by
      have h := hmp.setIntegral_preimage_emb (coordEquiv 0).measurableEmbedding
        (fun x => ‖euclidGrad g x‖) annulus
      simpa [S, coordEquiv_apply] using h.symm
    have hfi_prod : Integrable (S.indicator fun p : ℝ × ℝ => ‖euclidGrad g (pt p.1 p.2)‖)
        (volume.prod volume) := by
      have h0 := (integrable_indicator_iff hS_open.measurableSet).mpr
        ((hmp.integrableOn_comp_preimage (coordEquiv 0).measurableEmbedding).mpr hg_int)
      simpa only [Function.comp_def, coordEquiv_apply, ↓reduceIte] using h0
    rw [htr, ← integral_indicator hS_open.measurableSet, integral_prod_symm _ hfi_prod]
    have hslice_nn : ∀ s : ℝ, 0 ≤ ∫ t : ℝ, S.indicator (fun p => ‖euclidGrad g (pt p.1 p.2)‖) (t, s) :=
      fun s => integral_nonneg fun t => indicator_nonneg (fun _ _ => norm_nonneg _) _
    have hslice_int : Integrable
        (fun s : ℝ => ∫ t : ℝ, S.indicator (fun p => ‖euclidGrad g (pt p.1 p.2)‖) (t, s)) volume :=
      hfi_prod.integral_prod_right
    have hsub1 : ∫ s in Ioo (0 : ℝ) (1 / 5),
        (∫ t : ℝ, S.indicator (fun p => ‖euclidGrad g (pt p.1 p.2)‖) (t, s)) ≤
        ∫ s : ℝ, ∫ t : ℝ, S.indicator (fun p => ‖euclidGrad g (pt p.1 p.2)‖) (t, s) :=
      MeasureTheory.setIntegral_le_integral hslice_int (Eventually.of_forall hslice_nn)
    refine le_trans ?_ hsub1
    have hslice_ge : ∀ s ∈ Ioo (0 : ℝ) (1 / 5),
        (1 : ℝ) ≤ ∫ t : ℝ, S.indicator (fun p => ‖euclidGrad g (pt p.1 p.2)‖) (t, s) := by
      intro s hs
      let a : ℝ := Real.sqrt (1 - s ^ 2)
      let b : ℝ := Real.sqrt (4 - s ^ 2)
      have ha2 : a ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith [hs.1, hs.2])
      have hb2 : b ^ 2 = 4 - s ^ 2 := Real.sq_sqrt (by nlinarith [hs.1, hs.2])
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
      have hab : a < b := Real.sqrt_lt_sqrt (by nlinarith [hs.1, hs.2]) (by norm_num)
      have hmemS : ∀ t ∈ Ioo a b, (t, s) ∈ S := fun t ht => by
        rw [show S = _ from hpre, mem_ofPred_eq]
        have ht1 : a < t := ht.1; have ht2 : t < b := ht.2
        exact ⟨by nlinarith, by nlinarith⟩
      have hga : g (pt a s) = 1 := by
        have hn1 : ‖pt a s‖ = 1 := by
          have : ‖pt a s‖ ^ 2 = 1 := by rw [pt_norm_sq, ha2]; ring
          nlinarith [norm_nonneg (pt a s)]
        have hf1 : bumpF (pt a s) = 1 :=
          bumpF.one_of_mem_closedBall (by simp [bumpF, mem_closedBall, dist_zero_right, hn1]; norm_num)
        have hφ0 : φ (pt a s) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          (not_lt_of_ge (le_of_eq hn1)) (hφ.2.2 hm).1
        simp [g, hf1, hφ0]
      have hgb : g (pt b s) = 0 := by
        have hn2 : ‖pt b s‖ = 2 := by
          have : ‖pt b s‖ ^ 2 = 4 := by rw [pt_norm_sq, hb2]; ring
          nlinarith [norm_nonneg (pt b s)]
        have hf0 : bumpF (pt b s) = 0 :=
          bumpF.zero_of_le_dist (by simp [bumpF, dist_zero_right, hn2]; norm_num)
        have hφ0 : φ (pt b s) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          (not_lt_of_ge (le_of_eq hn2.symm)) (hφ.2.2 hm).2
        simp [g, hf0, hφ0]
      have hder : ∀ t : ℝ, HasDerivAt (fun r => g (pt r s)) ((euclidGrad g (pt t s)).ofLp 0) t :=
        fun t => by
          have hpt_d : HasDerivAt (fun r : ℝ => pt r s) (EuclideanSpace.single 0 1) t :=
            hasDerivAt_pt_fst t s
          exact (hgc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hpt_d
      have hpt_c : Continuous fun r : ℝ => pt r s :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (continuous_pi fun j => by fin_cases j <;> dsimp [pt] <;> fun_prop)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
        (fun t _ => hder t)
        ((((EuclideanSpace.proj 0).continuous.comp (cont_euclidGrad hgc)).comp hpt_c).intervalIntegrable a b)
      rw [hgb, hga, zero_sub, intervalIntegral.integral_of_le hab.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      have h1le : (1 : ℝ) ≤ ∫ t in Ioo a b, ‖euclidGrad g (pt t s)‖ := by
        calc (1 : ℝ) = ‖∫ t in Ioo a b, (euclidGrad g (pt t s)).ofLp 0‖ := by rw [hftc]; norm_num
          _ ≤ ∫ t in Ioo a b, ‖(euclidGrad g (pt t s)).ofLp 0‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Ioo a b, ‖euclidGrad g (pt t s)‖ :=
              integral_mono
                ((((EuclideanSpace.proj 0).continuous.comp (cont_euclidGrad hgc)).comp hpt_c).norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                (((cont_euclidGrad hgc).comp hpt_c).norm.integrableOn_Icc.mono_set
                  Ioo_subset_Icc_self)
                fun t => norm_ofLp_le 0 _
      have heq_ind : ∫ t in Ioo a b, ‖euclidGrad g (pt t s)‖ =
          ∫ t in Ioo a b, S.indicator (fun p => ‖euclidGrad g (pt p.1 p.2)‖) (t, s) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht => (indicator_of_mem (hmemS t ht) (fun p : ℝ × ℝ => ‖euclidGrad g (pt p.1 p.2)‖)).symm
      rw [heq_ind] at h1le
      have hfi : Integrable (fun t : ℝ => S.indicator (fun p => ‖euclidGrad g (pt p.1 p.2)‖) (t, s))
          volume := by
        have hbd : IntegrableOn (fun t : ℝ => ‖euclidGrad g (pt t s)‖) (Icc (-2) 2) volume :=
          ((cont_euclidGrad hgc).comp hpt_c).norm.integrableOn_Icc
        have hmaj : Integrable (fun t : ℝ => (Icc (-2 : ℝ) 2).indicator
            (fun r => ‖euclidGrad g (pt r s)‖) t) volume :=
          (integrable_indicator_iff measurableSet_Icc).mpr hbd
        refine hmaj.mono'
          (((cont_euclidGrad hgc).norm.comp
            hpt_c).aestronglyMeasurable.indicator
            (hS_open.measurableSet.preimage (by fun_prop)))
          (Eventually.of_forall fun t => ?_)
        by_cases hts : (t, s) ∈ S
        · have ht2 : t ∈ Icc (-2 : ℝ) 2 := by
            rw [show S = _ from hpre, mem_ofPred_eq] at hts
            exact ⟨by nlinarith [hts.2, sq_nonneg s], by nlinarith [hts.2, sq_nonneg s]⟩
          simp [indicator_of_mem hts, indicator_of_mem ht2]
        · simp only [indicator_of_notMem hts, norm_zero]
          exact indicator_nonneg (fun _ _ => norm_nonneg _) _
      exact h1le.trans (setIntegral_le_integral hfi
        (Eventually.of_forall fun t => indicator_nonneg (fun _ _ => norm_nonneg _) _))
    have hm := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      hslice_int.integrableOn measurableSet_Ioo hslice_ge
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)] at hm
    simpa only [sub_zero] using hm
  have hvol : (volume annulus).toReal ≤ 16 := by
    have hsub : annulus ⊆ coordEquiv 0 '' (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) := fun x hx => by
      refine ⟨(x.ofLp 0, x.ofLp 1), ?_, by ext j; fin_cases j <;> simp [coordEquiv_apply, pt]⟩
      have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 < 4 := by
        have h1 : ‖x‖ ^ 2 < 4 := by nlinarith [hx.2, norm_nonneg x]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      exact ⟨⟨by nlinarith [sq_nonneg (x.ofLp 1)], by nlinarith [sq_nonneg (x.ofLp 1)]⟩,
        ⟨by nlinarith [sq_nonneg (x.ofLp 0)], by nlinarith [sq_nonneg (x.ofLp 0)]⟩⟩
    have hmv : volume (coordEquiv 0 '' (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)) = 16 := by
      have himg : coordEquiv 0 '' (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) =
          (coordEquiv 0).symm ⁻¹' (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :=
        (coordEquiv 0).toEquiv.image_eq_preimage_symm _
      rw [himg, (mp_coordEquiv 0).symm.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
        Measure.prod_prod, Real.volume_Icc]
      norm_num
    have hle : volume annulus ≤ 16 := (measure_mono hsub).trans hmv.le
    exact (ENNReal.toReal_mono (by norm_num) hle).trans (by norm_num)
  have hv_fin : volume annulus ≠ ⊤ :=
    (isBounded_ball.subset annulus_subset_ball2).measure_lt_top.ne
  have hy := young_two_thirds (s := annulus) (f := fun _ => (1 : ℝ))
    (g := fun x => ‖euclidGrad g x‖)
    (A := (volume annulus).toReal) (B := ∫ x in annulus, ‖euclidGrad g x‖ ^ 3)
    ENNReal.toReal_nonneg (integral_nonneg fun _ => by positivity)
    (fun _ => zero_le_one) (fun _ => norm_nonneg _)
    (integrableOn_const (hs := hv_fin)) hg3_int (by simpa using hg_int)
    (by simp [Measure.real]) rfl
  simp only [one_pow, one_mul] at hy
  have hcube : (1 / 5 : ℝ) ^ 3 ≤ 16 ^ 2 * ∫ x in annulus, ‖euclidGrad g x‖ ^ 3 :=
    (pow_le_pow_left₀ (by positivity) h1d 3).trans <| hy.trans <|
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg hvol 2)
        (integral_nonneg fun _ => by positivity)
  simp_rw [← hge]
  linarith

private lemma memLp_sub_set {α : Type*} [NormedAddCommGroup α] {s t : Set E} {f : E → α}
    (hf : MemLp f (ENNReal.ofReal 3) (volume.restrict t)) (hst : s ⊆ t) :
    MemLp f (ENNReal.ofReal 3) (volume.restrict s) :=
  hf.mono_measure (Measure.restrict_mono hst le_rfl)

private lemma L3_le_of_sobolev {u : E → ℝ} {g : E → E} {ε : ℝ} (hε : 0 < ε)
    (hu : MemLp u (ENNReal.ofReal 3) (volume.restrict annulus))
    (hg : MemLp g (ENNReal.ofReal 3) (volume.restrict annulus))
    (hs : sobolevW1pNorm 3 annulus u g < ENNReal.ofReal ε) :
    ∫ x in annulus, ‖u x‖ ^ 3 ≤ ε ^ 3 ∧ ∫ x in annulus, ‖g x‖ ^ 3 ≤ ε ^ 3 := by
  have hp := ENNReal.rpow_le_rpow hs.le (by norm_num : (0 : ℝ) ≤ 3)
  dsimp only [sobolevW1pNorm] at hp
  rw [← ENNReal.rpow_mul, show (1 : ℝ) / 3 * 3 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hε] at hp
  have extr : ∀ {α : Type} [NormedAddCommGroup α] {f : E → α},
      MemLp f (ENNReal.ofReal 3) (volume.restrict annulus) →
      eLpNorm f (ENNReal.ofReal 3) (volume.restrict annulus) ^ (3 : ℝ) ≤
        ENNReal.ofReal (ε ^ (3 : ℝ)) →
      ∫ x in annulus, ‖f x‖ ^ 3 ≤ ε ^ 3 := by
    intro α _ f hf hle
    have hfi : IntegrableOn (fun x => ‖f x‖ ^ 3) annulus volume := memLp3_norm_cube hf
    have heq : eLpNorm f (ENNReal.ofReal 3) (volume.restrict annulus) ^ (3 : ℝ) =
        ∫⁻ x in annulus, ‖f x‖ₑ ^ (3 : ℝ) := by
      have h0 := eLpNorm_eq_lintegral_rpow_enorm_toReal ofReal3_ne_zero ofReal3_ne_top
        (μ := volume.restrict annulus) (f := f)
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)] at h0
      rw [h0, ← ENNReal.rpow_mul, show (1 : ℝ) / 3 * 3 = 1 by norm_num, ENNReal.rpow_one]
    have hlin : (∫⁻ x in annulus, ‖f x‖ₑ ^ (3 : ℝ)) =
        ENNReal.ofReal (∫ x in annulus, ‖f x‖ ^ 3) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun _ => by positivity)]
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [heq, hlin, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hε.le 3)).mp hle
  exact ⟨extr hu (le_self_add.trans hp), extr hg (le_add_self.trans hp)⟩

protected theorem disproof_aux : ¬ (type_of% @OMA.S_mo_195088.main) := by
  intro hmain
  have hdense := hmain 2 le_rfl 3 (by norm_num) annulus bigBall
    isBoundedSmoothDomain_annulus isBoundedSmoothDomain_bigBall closure_annulus_subset_bigBall
  have hf_w1p : MemSobolevW1p 3 annulus bumpF (euclidGrad bumpF) :=
    memSobolevW1p_of_smooth_bdd (isBounded_ball.subset annulus_subset_ball2)
      bumpF.contDiff bumpF.hasCompactSupport
  obtain ⟨Mχ, _, hMχ⟩ := bdd_grad_of_test bumpChi.contDiff bumpChi.hasCompactSupport
  set c0 : ℝ := (1 / 5 : ℝ) ^ 3 / 256
  have hc0 : 0 < c0 := by positivity
  set K : ℝ := 160 + 128 * Mχ ^ 3
  have hKp : 0 < K := by positivity
  set ε : ℝ := (c0 / (2 * K)) ^ ((1 : ℝ) / 3)
  have hε : 0 < ε := by positivity
  have hε3 : ε ^ 3 = c0 / (2 * K) := by
    dsimp [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  obtain ⟨u, gu, hu_w1p, hu_harm, w, gw, hw_zero, hclose1⟩ :=
    hdense bumpF (euclidGrad bumpF) hf_w1p ε hε
  obtain ⟨φ, hφ_test, hclose2⟩ := hw_zero.2 ε hε
  have hφ_w1p : MemSobolevW1p 3 annulus φ (euclidGrad φ) :=
    memSobolevW1p_of_smooth_bdd (isBounded_ball.subset annulus_subset_ball2)
      hφ_test.1 hφ_test.2.1
  have hu_ann : MemLp u (ENNReal.ofReal 3) (volume.restrict annulus) :=
    memLp_sub_set hu_w1p.2.1 (annulus_subset_ball2.trans ball2_subset_bigBall)
  have hgu_ann : MemLp gu (ENNReal.ofReal 3) (volume.restrict annulus) :=
    memLp_sub_set hu_w1p.2.2 (annulus_subset_ball2.trans ball2_subset_bigBall)
  have ⟨he1_u, he1_g⟩ := L3_le_of_sobolev hε
    ((hu_ann.sub hf_w1p.2.1).sub hw_zero.1.2.1)
    ((hgu_ann.sub hf_w1p.2.2).sub hw_zero.1.2.2) hclose1
  have ⟨he2_u, he2_g⟩ := L3_le_of_sobolev hε
    (hw_zero.1.2.1.sub hφ_w1p.2.1) (hw_zero.1.2.2.sub hφ_w1p.2.2) hclose2
  let v : E → ℝ := fun x => u x - bumpF x - φ x
  let gv : E → E := fun x => gu x - euclidGrad bumpF x - euclidGrad φ x
  have hv_lp : MemLp v (ENNReal.ofReal 3) (volume.restrict annulus) :=
    (hu_ann.sub hf_w1p.2.1).sub hφ_w1p.2.1
  have hgv_lp : MemLp gv (ENNReal.ofReal 3) (volume.restrict annulus) :=
    (hgu_ann.sub hf_w1p.2.2).sub hφ_w1p.2.2
  have hv3_le : ∫ x in annulus, ‖v x‖ ^ 3 ≤ 8 * ε ^ 3 := by
    have hi1 : IntegrableOn (fun x => ‖(u - bumpF - w) x‖ ^ 3) annulus volume := memLp3_norm_cube (((hu_ann.sub hf_w1p.2.1).sub hw_zero.1.2.1))
    have hi2 : IntegrableOn (fun x => ‖(w - φ) x‖ ^ 3) annulus volume := by
      exact memLp3_norm_cube ((hw_zero.1.2.1.sub hφ_w1p.2.1))
    have hiv : IntegrableOn (fun x => ‖v x‖ ^ 3) annulus volume := by
      exact memLp3_norm_cube (hv_lp)
    have hm := integral_mono hiv ((hi1.add hi2).const_mul 4) fun x => by
      have heq : v x = (u - bumpF - w) x + (w - φ) x := by simp only [v, Pi.sub_apply]; ring
      rw [heq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 3).trans
        (cube_add_le _ _ (norm_nonneg _) (norm_nonneg _))
    dsimp only [Pi.add_apply] at hm
    rw [integral_const_mul, integral_add hi1 hi2] at hm
    linarith
  have hgv3_le : ∫ x in annulus, ‖gv x‖ ^ 3 ≤ 8 * ε ^ 3 := by
    have hi1 : IntegrableOn (fun x => ‖(gu - euclidGrad bumpF - gw) x‖ ^ 3) annulus volume := by
      exact memLp3_norm_cube (((hgu_ann.sub hf_w1p.2.2).sub hw_zero.1.2.2))
    have hi2 : IntegrableOn (fun x => ‖(gw - euclidGrad φ) x‖ ^ 3) annulus volume := by
      exact memLp3_norm_cube ((hw_zero.1.2.2.sub hφ_w1p.2.2))
    have higv : IntegrableOn (fun x => ‖gv x‖ ^ 3) annulus volume := by
      exact memLp3_norm_cube (hgv_lp)
    have hm := integral_mono higv ((hi1.add hi2).const_mul 4) fun x => by
      have heq : gv x = (gu - euclidGrad bumpF - gw) x + (gw - euclidGrad φ) x := by
        simp only [gv, Pi.sub_apply]; abel
      rw [heq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 3).trans
        (cube_add_le _ _ (norm_nonneg _) (norm_nonneg _))
    dsimp only [Pi.add_apply] at hm
    rw [integral_const_mul, integral_add hi1 hi2] at hm
    linarith
  have hR_ex : ∃ R : ℝ, 7 / 4 ≤ R ∧ R < 2 ∧ tsupport φ ⊆ closedBall (0 : E) R := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨x0, hx0, hmax⟩ := hφ_test.2.1.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
      have hx0_lt : ‖x0‖ < 2 := (hφ_test.2.2 hx0).2
      refine ⟨max (7 / 4) ‖x0‖, le_max_left _ _, max_lt (by norm_num) hx0_lt, fun y hy => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      exact (hmax hy).trans (le_max_right _ _)
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨7 / 4, le_rfl, by norm_num, by simp [hne]⟩
  obtain ⟨R, hR74, hR2, hφ_R⟩ := hR_ex
  let w0 : E → ℝ := fun x => bumpF x + φ x
  let h : E → ℝ := fun x => bumpChi x * u x + (1 - bumpChi x) * w0 x
  let gh : E → E := fun x =>
    bumpChi x • gu x + u x • euclidGrad bumpChi x +
      (1 - bumpChi x) • euclidGrad w0 x - w0 x • euclidGrad bumpChi x
  have hχ_zero : ∀ x, (5 / 3 : ℝ) ≤ ‖x‖ → bumpChi x = 0 := fun x hx =>
    bumpChi.zero_of_le_dist (by simpa [bumpChi, dist_zero_right] using hx)
  have hgχ_zero : ∀ x, (5 / 3 : ℝ) < ‖x‖ → euclidGrad bumpChi x = 0 := fun x hx =>
    euclidGrad_eq_zero_of_notMem_tsupport fun hm => by
      have : tsupport (bumpChi : E → ℝ) ⊆ closedBall (0 : E) (5 / 3) :=
        closure_minimal (fun y hy => by
          rw [mem_closedBall, dist_zero_right]
          exact not_lt.mp fun hlt => hy (hχ_zero y hlt.le)) isClosed_closedBall
      have hle := this hm; rw [mem_closedBall, dist_zero_right] at hle; linarith
  have hw0_zero : ∀ x, R < ‖x‖ → w0 x = 0 ∧ euclidGrad w0 x = 0 := fun x hx => by
    have hnf : x ∉ tsupport (bumpF : E → ℝ) := fun hm => by
      have hsub : tsupport (bumpF : E → ℝ) ⊆ closedBall (0 : E) (7 / 4) :=
        closure_minimal (fun y hy => by
          rw [mem_closedBall, dist_zero_right]
          exact not_lt.mp fun hlt => hy (bumpF.zero_of_le_dist
            (by simpa [bumpF, dist_zero_right] using hlt.le))) isClosed_closedBall
      have hle := hsub hm; rw [mem_closedBall, dist_zero_right] at hle; linarith
    have hnφ : x ∉ tsupport φ := fun hm => by
      have hle := hφ_R hm; rw [mem_closedBall, dist_zero_right] at hle; linarith
    refine ⟨by simp [w0, image_eq_zero_of_notMem_tsupport hnf,
        image_eq_zero_of_notMem_tsupport hnφ], ?_⟩
    change euclidGrad ((bumpF : E → ℝ) + φ) x = 0
    rw [euclidGrad_add ((bumpF.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) x)
      (hφ_test.1.differentiable (by simp) x),
      euclidGrad_eq_zero_of_notMem_tsupport hnf, euclidGrad_eq_zero_of_notMem_tsupport hnφ,
      add_zero]
  have hh_supp : ∀ x, R < ‖x‖ → h x = 0 := fun x hx => by
    simp [h, hχ_zero x (by linarith), (hw0_zero x hx).1]
  have hgh_supp : ∀ x, R < ‖x‖ → gh x = 0 := fun x hx => by
    simp [gh, hχ_zero x (by linarith), hgχ_zero x (by linarith),
      (hw0_zero x hx).1, (hw0_zero x hx).2]
  have extend_lp : ∀ {α : Type} [NormedAddCommGroup α] {f : E → α},
      MemLp f (ENNReal.ofReal 3) (volume.restrict bigBall) → (∀ x, R < ‖x‖ → f x = 0) →
      MemLp f (ENNReal.ofReal 3) volume := by
    intro α _ f hf hfs
    have hfeq : f = bigBall.indicator f := by
      ext x
      by_cases hx : x ∈ bigBall
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hfs x (by
          simp only [bigBall, mem_ball, dist_zero_right, not_lt] at hx; linarith)]
    rw [hfeq]
    exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet).mpr hf
  obtain ⟨Cχ, _, hCχ⟩ := bdd_of_compactSupport (bumpChi.contDiff (n := (⊤ : ℕ∞))).continuous bumpChi.hasCompactSupport
  have hw0c : ContDiff ℝ ∞ w0 := bumpF.contDiff.add hφ_test.1
  have hw0s : HasCompactSupport w0 := bumpF.hasCompactSupport.add hφ_test.2.1
  have hw0_lp : MemSobolevW1p 3 bigBall w0 (euclidGrad w0) :=
    memSobolevW1p_of_smooth_bdd isBounded_ball hw0c hw0s
  have bms : ∀ {c f : E → ℝ} {C : ℝ}, Continuous c → (∀ x, ‖c x‖ ≤ C) →
      MemLp f (ENNReal.ofReal 3) (volume.restrict bigBall) →
      MemLp (fun x => c x * f x) (ENNReal.ofReal 3) (volume.restrict bigBall) :=
    fun hcc hCb hf => hf.of_le_mul
      (hcc.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCb x) (norm_nonneg _))
  have bsv : ∀ {c : E → ℝ} {f : E → E} {C : ℝ}, Continuous c → (∀ x, ‖c x‖ ≤ C) →
      MemLp f (ENNReal.ofReal 3) (volume.restrict bigBall) →
      MemLp (fun x => c x • f x) (ENNReal.ofReal 3) (volume.restrict bigBall) :=
    fun hcc hCb hf => hf.norm.of_le_mul
      (hcc.aestronglyMeasurable.restrict.smul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul, norm_norm]; exact mul_le_mul_of_nonneg_right (hCb x) (norm_nonneg _))
  have h1χ_bd : ∀ x, ‖(1 : ℝ) - bumpChi x‖ ≤ 1 + Cχ := fun x =>
    (norm_sub_le _ _).trans (by simpa using add_le_add_left (hCχ x) 1)
  have hh_lp_B : MemLp h (ENNReal.ofReal 3) (volume.restrict bigBall) :=
    (bms (bumpChi.contDiff (n := (⊤ : ℕ∞))).continuous hCχ hu_w1p.2.1).add
      (bms (continuous_const.sub (bumpChi.contDiff (n := (⊤ : ℕ∞))).continuous) h1χ_bd hw0_lp.2.1)
  have bvs : ∀ {f : E → ℝ}, MemLp f (ENNReal.ofReal 3) (volume.restrict bigBall) →
      MemLp (fun x => f x • euclidGrad bumpChi x) (ENNReal.ofReal 3) (volume.restrict bigBall) :=
    fun hf => hf.of_le_mul
      (hf.aestronglyMeasurable.smul
        (cont_euclidGrad bumpChi.contDiff).aestronglyMeasurable.restrict)
      (Eventually.of_forall fun x => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hMχ x) (norm_nonneg _))
  have hgh_lp_B : MemLp gh (ENNReal.ofReal 3) (volume.restrict bigBall) :=
    (((bsv (bumpChi.contDiff (n := (⊤ : ℕ∞))).continuous hCχ hu_w1p.2.2).add (bvs hu_w1p.2.1)).add
      (bsv (continuous_const.sub (bumpChi.contDiff (n := (⊤ : ℕ∞))).continuous) h1χ_bd hw0_lp.2.2)).sub
      (bvs hw0_lp.2.1)
  have hh_lp : MemLp h (ENNReal.ofReal 3) volume := extend_lp hh_lp_B hh_supp
  have hgh_lp : MemLp gh (ENNReal.ofReal 3) volume := extend_lp hgh_lp_B hgh_supp
  have : IsFiniteMeasure (volume.restrict bigBall) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_ball (x := (0 : E)) (r := 3)).measure_lt_top⟩
  have hh_int : Integrable h volume := by
    have hi : IntegrableOn h bigBall volume :=
      hh_lp_B.integrable one_le_ofReal3
    exact hi.integrable_of_forall_notMem_eq_zero fun x hx => hh_supp x (by
      simp only [bigBall, mem_ball, dist_zero_right, not_lt] at hx; linarith)
  have hgh_int : Integrable gh volume := by
    have hi : IntegrableOn gh bigBall volume :=
      hgh_lp_B.integrable one_le_ofReal3
    exact hi.integrable_of_forall_notMem_eq_zero fun x hx => hgh_supp x (by
      simp only [bigBall, mem_ball, dist_zero_right, not_lt] at hx; linarith)
  set δ0 : ℝ := min ((2 - R) / 2) (1 / 8)
  have hδ0 : 0 < δ0 := lt_min (by linarith) (by norm_num)
  let δ : ℕ → ℝ := fun k => δ0 / (k + 1 : ℝ)
  have hδ_pos : ∀ k, 0 < δ k := fun k => div_pos hδ0 (by positivity)
  have hδ_le : ∀ k, δ k ≤ δ0 := fun k =>
    div_le_self hδ0.le (by exact_mod_cast Nat.succ_pos k)
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hwk := weakGrad_h_identity_full hu_w1p hφ_test
  let gconv : ℕ → E → E := fun k x =>
    ∫ y : E, (mollBump (δ k) (hδ_pos k)).normed volume (x - y) • gh y
  have hzero_k : ∀ k : ℕ, ∫ x in bigBall, ‖gu x‖ * inner ℝ (gu x) (gconv k x) = 0 := by
    intro k
    have ⟨htk, hgk⟩ := mollify_test_and_grad (by linarith) hR2 hh_int hgh_int
      hh_supp hgh_supp hwk (hδ_pos k)
      (by linarith [hδ_le k, min_le_left ((2 - R) / 2) (1 / 8)])
      (by linarith [hδ_le k, min_le_right ((2 - R) / 2) (1 / 8)])
    have hh0 := hu_harm _ htk
    have h32 : (3 : ℝ) - 2 = 1 := by norm_num
    simp only [h32, Real.rpow_one] at hh0
    simpa only [hgk] using hh0
  have hgu3_B : IntegrableOn (fun x => ‖gu x‖ ^ 3) bigBall volume := by
    exact memLp3_norm_cube (hu_w1p.2.2)
  have int_pair : ∀ {q : E → E}, MemLp q (ENNReal.ofReal 3) (volume.restrict bigBall) →
      IntegrableOn (fun x => ‖gu x‖ ^ 2 * ‖q x‖) bigBall volume := fun {q} hq => by
    have hq3 : IntegrableOn (fun x => ‖q x‖ ^ 3) bigBall volume := by
      exact memLp3_norm_cube (hq)
    refine (hgu3_B.add hq3).mono'
      ((hu_w1p.2.2.aestronglyMeasurable.norm.pow 2).mul hq.aestronglyMeasurable.norm)
      (Eventually.of_forall fun x => ?_)
    change ‖‖gu x‖ ^ 2 * ‖q x‖‖ ≤ ‖gu x‖ ^ 3 + ‖q x‖ ^ 3
    rw [Real.norm_of_nonneg (by positivity)]
    have : 0 ≤ (‖gu x‖ - ‖q x‖) ^ 2 * (2 * ‖gu x‖ + ‖q x‖) := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith [pow_nonneg (norm_nonneg (gu x)) 3, pow_nonneg (norm_nonneg (q x)) 3]
  have int_inn : ∀ {q : E → E}, MemLp q (ENNReal.ofReal 3) (volume.restrict bigBall) →
      IntegrableOn (fun x => ‖gu x‖ * inner ℝ (gu x) (q x)) bigBall volume := fun {q} hq =>
    (int_pair hq).mono'
      (hu_w1p.2.2.aestronglyMeasurable.norm.mul
        (hu_w1p.2.2.aestronglyMeasurable.inner hq.aestronglyMeasurable))
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖gu x‖ * ‖inner ℝ (gu x) (q x)‖
            ≤ ‖gu x‖ * (‖gu x‖ * ‖q x‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖gu x‖ ^ 2 * ‖q x‖ := by ring)
  have hlim_zero : ∫ x in bigBall, ‖gu x‖ * inner ℝ (gu x) (gh x) = 0 := by
    have htend := mollify_L3_tendsto hgh_lp hδ_pos hδ_lim
    have hdiff_lim : Tendsto
        (fun k => (∫ x in bigBall, ‖gu x‖ * inner ℝ (gu x) (gconv k x)) -
          ∫ x in bigBall, ‖gu x‖ * inner ℝ (gu x) (gh x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k => ((∫ x in bigBall, ‖gu x‖ ^ 3) ^ 2 *
        ∫ x : E, ‖gconv k x - gh x‖ ^ 3) ^ ((1 : ℝ) / 3)) (fun k => ?_) ?_
      · let ρ : E → ℝ := (mollBump (δ k) (hδ_pos k)).normed (volume : Measure E)
        have hρc : Continuous ρ :=
          ((mollBump (δ k) (hδ_pos k)).contDiff_normed (μ := (volume : Measure E)) (n := (⊤ : ℕ∞))).continuous
        have hρ_s : HasCompactSupport ρ :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (δ k))
            fun z hz => ball_subset_closedBall
              ((mollBump (δ k) (hδ_pos k)).support_normed_eq (μ := (volume : Measure E)) ▸ hz)
        obtain ⟨hjm_i, _⟩ := jensen_cube_moll (ρ := ρ)
          (fun z => (mollBump (δ k) (hδ_pos k)).nonneg_normed (μ := (volume : Measure E)) z)
          hρc hρ_s ((mollBump (δ k) (hδ_pos k)).integral_normed (μ := (volume : Measure E))) hgh_lp
        have hgk_lp : MemLp (gconv k) (ENNReal.ofReal 3) (volume.restrict bigBall) :=
          (memLp3_of_integrable
            (hρ_s.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
              (hgh_lp.locallyIntegrable (by norm_num)) hρc).aestronglyMeasurable
            hjm_i).restrict bigBall
        rw [← integral_sub (int_inn hgk_lp) (int_inn hgh_lp_B)]
        have h1 : ‖∫ x in bigBall, (‖gu x‖ * inner ℝ (gu x) (gconv k x) -
            ‖gu x‖ * inner ℝ (gu x) (gh x))‖ ≤
            ∫ x in bigBall, ‖gu x‖ ^ 2 * ‖gconv k x - gh x‖ :=
          (norm_integral_le_integral_norm _).trans <| integral_mono
            ((int_inn hgk_lp).sub (int_inn hgh_lp_B)).norm (int_pair (hgk_lp.sub hgh_lp_B))
            fun x => by
              rw [← mul_sub, ← inner_sub_right, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
              calc ‖gu x‖ * ‖inner ℝ (gu x) (gconv k x - gh x)‖
                  ≤ ‖gu x‖ * (‖gu x‖ * ‖gconv k x - gh x‖) :=
                    mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
                _ = ‖gu x‖ ^ 2 * ‖gconv k x - gh x‖ := by ring
        have hd3_B : IntegrableOn (fun x => ‖gconv k x - gh x‖ ^ 3) bigBall volume := by
          exact memLp3_norm_cube (hgk_lp.sub hgh_lp_B)
        have hd3_all : Integrable (fun x => ‖gconv k x - gh x‖ ^ 3) volume := by
          have hgh3 : Integrable (fun x => ‖gh x‖ ^ 3) volume := by
            exact memLp3_norm_cube (hgh_lp)
          refine ((hjm_i.add hgh3).const_mul 4).mono'
            (((hρ_s.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
              (hgh_lp.locallyIntegrable (by norm_num)) hρc).aestronglyMeasurable.sub
              hgh_lp.aestronglyMeasurable).norm.pow 3)
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 3).trans
                (cube_add_le _ _ (norm_nonneg _) (norm_nonneg _)))
        have hy := young_two_thirds (s := bigBall) (f := fun x => ‖gu x‖)
          (g := fun x => ‖gconv k x - gh x‖)
          (A := ∫ x in bigBall, ‖gu x‖ ^ 3) (B := ∫ x in bigBall, ‖gconv k x - gh x‖ ^ 3)
          (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
          hgu3_B hd3_B (int_pair (hgk_lp.sub hgh_lp_B)) rfl rfl
        have hsub_all : ∫ x in bigBall, ‖gconv k x - gh x‖ ^ 3 ≤
            ∫ x : E, ‖gconv k x - gh x‖ ^ 3 :=
          setIntegral_le_integral hd3_all (Eventually.of_forall fun _ => by positivity)
        have hcube : (∫ x in bigBall, ‖gu x‖ ^ 2 * ‖gconv k x - gh x‖) ^ 3 ≤
            (∫ x in bigBall, ‖gu x‖ ^ 3) ^ 2 * ∫ x : E, ‖gconv k x - gh x‖ ^ 3 :=
          hy.trans (mul_le_mul_of_nonneg_left hsub_all (by positivity))
        have hrp := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
          show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hrp
        exact h1.trans hrp
      · have hc : Tendsto (fun k => ((∫ x in bigBall, ‖gu x‖ ^ 3) ^ 2 *
            ∫ x : E, ‖gconv k x - gh x‖ ^ 3) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
          have hm : Tendsto (fun k => (∫ x in bigBall, ‖gu x‖ ^ 3) ^ 2 *
              ∫ x : E, ‖gconv k x - gh x‖ ^ 3) atTop (𝓝 0) := by
            simpa using htend.const_mul ((∫ x in bigBall, ‖gu x‖ ^ 3) ^ 2)
          simpa [Function.comp_def] using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp hm
        exact hc
    have hneg_lim : Tendsto (fun _ : ℕ => -∫ x in bigBall, ‖gu x‖ * inner ℝ (gu x) (gh x))
        atTop (𝓝 0) := hdiff_lim.congr fun k => by rw [hzero_k k, zero_sub]
    exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hneg_lim)
  classical
  let ψ : E → E := fun x =>
    if x ∈ annulus then (1 - bumpChi x) • gv x - v x • euclidGrad bumpChi x else 0
  have hgh_decomp : ∀ x ∈ ball (0 : E) 2, gh x = gu x - ψ x := by
    intro x hx
    by_cases h1 : x ∈ annulus
    · simp only [ψ, h1, ↓reduceIte, gh, gv, v]
      have hw0g : euclidGrad w0 x = euclidGrad bumpF x + euclidGrad φ x :=
        euclidGrad_add ((bumpF.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) x)
          (hφ_test.1.differentiable (by simp) x)
      rw [hw0g]; dsimp only [w0]
      ext j
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · have hle1 : ‖x‖ ≤ 1 := by
        rw [mem_ball, dist_zero_right] at hx
        exact not_lt.mp fun hgt => h1 ⟨hgt, hx⟩
      have hχ1 : bumpChi x = 1 := bumpChi.one_of_mem_closedBall
        (by rw [mem_closedBall, dist_zero_right]; simp [bumpChi]; linarith)
      have hgχ0 : euclidGrad bumpChi x = 0 := by
        have heq : (bumpChi : E → ℝ) =ᶠ[𝓝 x] 1 := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball (0 : E) (4 / 3), isOpen_ball.mem_nhds
            (by rw [mem_ball, dist_zero_right]; linarith),
            fun y hy => bumpChi.one_of_mem_closedBall (ball_subset_closedBall hy)⟩
        ext i; simp [euclidGrad, heq.fderiv_eq]
      simp only [ψ, h1, ↓reduceIte, gh, hχ1, hgχ0, one_smul, smul_zero, add_zero, sub_self, zero_smul, sub_zero]
  have hb2_eq : ∫ x in bigBall, ‖gu x‖ * inner ℝ (gu x) (gh x) =
      ∫ x in ball (0 : E) 2, ‖gu x‖ * inner ℝ (gu x) (gh x) := by
    dsimp only [bigBall]
    rw [← integral_indicator (isOpen_ball (x := (0 : E)) (ε := 3)).measurableSet,
      ← integral_indicator (isOpen_ball (x := (0 : E)) (ε := 2)).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx2 : x ∈ ball (0 : E) 2
    · have hx3 : x ∈ ball (0 : E) 3 := ball_subset_ball (by norm_num) hx2
      rw [indicator_of_mem hx3, indicator_of_mem hx2]
    · rw [indicator_of_notMem hx2]
      by_cases hx3 : x ∈ ball (0 : E) 3
      · rw [indicator_of_mem hx3, hgh_supp x (by
          rw [mem_ball, dist_zero_right, not_lt] at hx2; linarith), inner_zero_right, mul_zero]
      · rw [indicator_of_notMem hx3]
  rw [hb2_eq] at hlim_zero
  have hψ_lp : MemLp ψ (ENNReal.ofReal 3) (volume.restrict (ball (0 : E) 2)) := by
    have hψ_eq : ∀ x ∈ ball (0 : E) 2, ψ x = gu x - gh x := fun x hx => by
      rw [hgh_decomp x hx]; abel
    exact MemLp.ae_eq
      ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
        (Eventually.of_forall fun x hx => (hψ_eq x hx).symm))
      ((memLp_sub_set hu_w1p.2.2 ball2_subset_bigBall).sub
        (memLp_sub_set hgh_lp_B ball2_subset_bigBall))
  have hψ3_b2 : IntegrableOn (fun x => ‖ψ x‖ ^ 3) (ball (0 : E) 2) volume := by
    exact memLp3_norm_cube (hψ_lp)
  have hA_eq_int : ∫ x in ball (0 : E) 2, ‖gu x‖ ^ 3 =
      ∫ x in ball (0 : E) 2, ‖gu x‖ * inner ℝ (gu x) (ψ x) := by
    have hpt : ∀ x ∈ ball (0 : E) 2, ‖gu x‖ * inner ℝ (gu x) (gh x) =
        ‖gu x‖ ^ 3 - ‖gu x‖ * inner ℝ (gu x) (ψ x) := fun x hx => by
      rw [hgh_decomp x hx, inner_sub_right, real_inner_self_eq_norm_sq, mul_sub]
      ring
    have hψ_inn_int : IntegrableOn (fun x => ‖gu x‖ * inner ℝ (gu x) (ψ x)) (ball (0 : E) 2) volume :=
      ((hgu3_B.mono_set ball2_subset_bigBall).add hψ3_b2).mono'
        ((memLp_sub_set hu_w1p.2.2 ball2_subset_bigBall).aestronglyMeasurable.norm.mul
          ((memLp_sub_set hu_w1p.2.2 ball2_subset_bigBall).aestronglyMeasurable.inner
            hψ_lp.aestronglyMeasurable))
        (Eventually.of_forall fun x => by
          change ‖‖gu x‖ * inner ℝ (gu x) (ψ x)‖ ≤ ‖gu x‖ ^ 3 + ‖ψ x‖ ^ 3
          rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
          have h0 : 0 ≤ (‖gu x‖ - ‖ψ x‖) ^ 2 * (2 * ‖gu x‖ + ‖ψ x‖) :=
            mul_nonneg (sq_nonneg _) (by positivity)
          have hi : ‖gu x‖ * ‖inner ℝ (gu x) (ψ x)‖ ≤ ‖gu x‖ ^ 2 * ‖ψ x‖ := by
            calc ‖gu x‖ * ‖inner ℝ (gu x) (ψ x)‖
                ≤ ‖gu x‖ * (‖gu x‖ * ‖ψ x‖) :=
                  mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
              _ = ‖gu x‖ ^ 2 * ‖ψ x‖ := by ring
          nlinarith [pow_nonneg (norm_nonneg (gu x)) 3, pow_nonneg (norm_nonneg (ψ x)) 3])
    rw [setIntegral_congr_fun isOpen_ball.measurableSet hpt,
      integral_sub (hgu3_B.mono_set ball2_subset_bigBall) hψ_inn_int] at hlim_zero
    exact sub_eq_zero.mp hlim_zero
  set A : ℝ := ∫ x in ball (0 : E) 2, ‖gu x‖ ^ 3
  set B : ℝ := ∫ x in ball (0 : E) 2, ‖ψ x‖ ^ 3
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => by positivity
  have hB_nn : 0 ≤ B := integral_nonneg fun _ => by positivity
  have hgu2ψ_int : IntegrableOn (fun x => ‖gu x‖ ^ 2 * ‖ψ x‖) (ball (0 : E) 2) volume :=
    ((hgu3_B.mono_set ball2_subset_bigBall).add hψ3_b2).mono'
      (((memLp_sub_set hu_w1p.2.2 ball2_subset_bigBall).aestronglyMeasurable.norm.pow 2).mul
        hψ_lp.aestronglyMeasurable.norm)
      (Eventually.of_forall fun x => by
        change ‖‖gu x‖ ^ 2 * ‖ψ x‖‖ ≤ ‖gu x‖ ^ 3 + ‖ψ x‖ ^ 3
        rw [Real.norm_of_nonneg (by positivity)]
        have : 0 ≤ (‖gu x‖ - ‖ψ x‖) ^ 2 * (2 * ‖gu x‖ + ‖ψ x‖) := mul_nonneg (sq_nonneg _) (by positivity)
        nlinarith [pow_nonneg (norm_nonneg (gu x)) 3, pow_nonneg (norm_nonneg (ψ x)) 3])
  have hAle_prod : A ≤ ∫ x in ball (0 : E) 2, ‖gu x‖ ^ 2 * ‖ψ x‖ := by
    rw [hA_eq_int]
    refine integral_mono
      (hgu2ψ_int.mono'
        ((memLp_sub_set hu_w1p.2.2 ball2_subset_bigBall).aestronglyMeasurable.norm.mul
          ((memLp_sub_set hu_w1p.2.2 ball2_subset_bigBall).aestronglyMeasurable.inner
            hψ_lp.aestronglyMeasurable))
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖gu x‖ * ‖inner ℝ (gu x) (ψ x)‖
              ≤ ‖gu x‖ * (‖gu x‖ * ‖ψ x‖) :=
                mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
            _ = ‖gu x‖ ^ 2 * ‖ψ x‖ := by ring))
      hgu2ψ_int fun x => by
        calc ‖gu x‖ * inner ℝ (gu x) (ψ x) ≤ ‖gu x‖ * ‖inner ℝ (gu x) (ψ x)‖ :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
          _ ≤ ‖gu x‖ * (‖gu x‖ * ‖ψ x‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖gu x‖ ^ 2 * ‖ψ x‖ := by ring
  have hA3 : A ^ 3 ≤ A ^ 2 * B :=
    (pow_le_pow_left₀ hA_nn hAle_prod 3).trans <|
      young_two_thirds hA_nn hB_nn (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (hgu3_B.mono_set ball2_subset_bigBall) hψ3_b2 hgu2ψ_int rfl rfl
  have hA_le_B : A ≤ B := by
    by_cases hA0 : A = 0
    · rw [hA0]; exact hB_nn
    · have hAp : 0 < A ^ 2 := sq_pos_of_pos (lt_of_le_of_ne hA_nn (Ne.symm hA0))
      have : A ^ 2 * A ≤ A ^ 2 * B := by linarith [show A ^ 2 * A = A ^ 3 by ring, hA3]
      exact le_of_mul_le_mul_left this hAp
  have hB_le : B ≤ 4 * (8 * ε ^ 3) + 4 * Mχ ^ 3 * (8 * ε ^ 3) := by
    have hBeq : B = ∫ x in annulus, ‖(1 - bumpChi x) • gv x - v x • euclidGrad bumpChi x‖ ^ 3 := by
      dsimp only [B]
      rw [← integral_indicator isOpen_ball.measurableSet,
        ← integral_indicator isOpen_annulus.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ annulus
      · rw [indicator_of_mem (annulus_subset_ball2 hx), indicator_of_mem hx]
        simp only [ψ, hx, ↓reduceIte]
      · rw [indicator_of_notMem hx]
        by_cases hx2 : x ∈ ball (0 : E) 2
        · rw [indicator_of_mem hx2]; simp only [ψ, hx, ↓reduceIte, norm_zero]; norm_num
        · rw [indicator_of_notMem hx2]
    rw [hBeq]
    have higv3 : IntegrableOn (fun x => ‖gv x‖ ^ 3) annulus volume := by
      exact memLp3_norm_cube (hgv_lp)
    have hiv3 : IntegrableOn (fun x => ‖v x‖ ^ 3) annulus volume := by
      exact memLp3_norm_cube (hv_lp)
    have hψa_i : IntegrableOn
        (fun x => ‖(1 - bumpChi x) • gv x - v x • euclidGrad bumpChi x‖ ^ 3) annulus volume := by
      refine (hψ3_b2.mono_set annulus_subset_ball2).congr_fun
        (fun x hx => by simp only [ψ, hx, ↓reduceIte]) isOpen_annulus.measurableSet
    have hm := integral_mono hψa_i ((higv3.const_mul 4).add (hiv3.const_mul (4 * Mχ ^ 3)))
      fun x => by
        have h1χ : ‖1 - bumpChi x‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (bumpChi.le_one (x := x)))]
          linarith [show (0 : ℝ) ≤ bumpChi x from bumpChi.nonneg]
        have htri : ‖(1 - bumpChi x) • gv x - v x • euclidGrad bumpChi x‖ ≤
            ‖gv x‖ + Mχ * ‖v x‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) h1χ
          · rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hMχ x) (norm_nonneg _)
        calc _ ≤ (‖gv x‖ + Mχ * ‖v x‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) htri 3
          _ ≤ 4 * (‖gv x‖ ^ 3 + (Mχ * ‖v x‖) ^ 3) :=
              cube_add_le _ _ (norm_nonneg _) (by positivity)
          _ = 4 * ‖gv x‖ ^ 3 + 4 * Mχ ^ 3 * ‖v x‖ ^ 3 := by ring
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (higv3.const_mul 4) (hiv3.const_mul _),
      integral_const_mul, integral_const_mul] at hm
    refine hm.trans (add_le_add (by linarith) ?_)
    exact mul_le_mul_of_nonneg_left hv3_le (by positivity)
  have hgu_ann_le : ∫ x in annulus, ‖gu x‖ ^ 3 ≤ A :=
    setIntegral_mono_set (hgu3_B.mono_set ball2_subset_bigBall)
      (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall annulus_subset_ball2)
  have hlb : c0 ≤ ∫ x in annulus, ‖euclidGrad bumpF x + euclidGrad φ x‖ ^ 3 :=
    annulus_grad_lower_bound hφ_test
  have hub : ∫ x in annulus, ‖euclidGrad bumpF x + euclidGrad φ x‖ ^ 3 ≤ K * ε ^ 3 := by
    have higf : IntegrableOn (fun x => ‖euclidGrad bumpF x + euclidGrad φ x‖ ^ 3)
        annulus volume := by
      exact memLp3_norm_cube ((hf_w1p.2.2.add hφ_w1p.2.2))
    have higu_a : IntegrableOn (fun x => ‖gu x‖ ^ 3) annulus volume :=
      hgu3_B.mono_set (annulus_subset_ball2.trans ball2_subset_bigBall)
    have higv_a : IntegrableOn (fun x => ‖gv x‖ ^ 3) annulus volume := by
      exact memLp3_norm_cube (hgv_lp)
    have hm := integral_mono higf ((higu_a.const_mul 4).add (higv_a.const_mul 4)) fun x => by
      have heq : euclidGrad bumpF x + euclidGrad φ x = gu x - gv x := by simp [gv]; abel
      rw [heq]
      have hc := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (gu x) (gv x)) 3).trans
        (cube_add_le _ _ (norm_nonneg _) (norm_nonneg _))
      dsimp only [Pi.add_apply]; linarith [hc]
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (higu_a.const_mul 4) (higv_a.const_mul 4),
      integral_const_mul, integral_const_mul] at hm
    have hKeq : K * ε ^ 3 = 4 * (4 * (8 * ε ^ 3) + 4 * Mχ ^ 3 * (8 * ε ^ 3)) + 4 * (8 * ε ^ 3) := by
      dsimp only [K]; ring
    linarith [hm, hgu_ann_le, hA_le_B, hB_le, hgv3_le, hKeq]
  have hKc : K * ε ^ 3 = c0 / 2 := by rw [hε3]; field_simp
  have hfin_contra : c0 ≤ c0 / 2 := hlb.trans (hKc ▸ hub)
  linarith [hc0, hfin_contra]

end MO195088

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195088.main) :=
  MO195088.disproof_aux
