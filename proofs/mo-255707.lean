import OMAStatements.S_mo_255707
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

section
open OMA.S_mo_255707 MeasureTheory Filter
open scoped ContDiff Topology

private abbrev R2 := Fin 2 → ℝ
private abbrev MI2 := Fin 2 → ℕ

private def α0 : MI2 := 0
private def α1 : MI2 := Pi.single 0 1
private def α2 : MI2 := Pi.single 1 1
private def eulerS : Finset MI2 := {α0, α1, α2}
private def eulerA (α : MI2) (x : R2) : ℝ := if α = α1 then x 0 else if α = α2 then x 1 else if α = α0 then -1 else 0

private lemma ne01 : α0 ≠ α1 := fun h => by have := congr_fun h 0; simp [α0, α1] at this
private lemma ne02 : α0 ≠ α2 := fun h => by have := congr_fun h 1; simp [α0, α2] at this
private lemma ne12 : α1 ≠ α2 := fun h => by have := congr_fun h 0; simp [α1, α2] at this

private lemma mo0 : multiOrder α0 = 0 := by simp [multiOrder, α0]
private lemma mo1 : multiOrder α1 = 1 := by simp [multiOrder, α1]
private lemma mo2 : multiOrder α2 = 1 := by simp [multiOrder, α2]
private lemma mp0 (f : R2 → ℝ) : multiPartial α0 f = f := by simp [multiPartial, List.finRange, α0]
private lemma mp1 (f : R2 → ℝ) : multiPartial α1 f = partialDeriv 0 f := by simp [multiPartial, List.finRange, α1]
private lemma mp2 (f : R2 → ℝ) : multiPartial α2 f = partialDeriv 1 f := by simp [multiPartial, List.finRange, α2]

private lemma eA0 : eulerA α0 = fun _ => (-1 : ℝ) := funext fun _ => by simp [eulerA, ne01, ne02]
private lemma eA1 : eulerA α1 = fun x : R2 => x 0 := funext fun _ => by simp [eulerA]
private lemma eA2 : eulerA α2 = fun x : R2 => x 1 := funext fun _ => by simp [eulerA, ne12.symm]

private lemma eulerA_smooth : ∀ α ∈ eulerS, ContDiffOn ℝ ∞ (eulerA α) Set.univ := fun α hα => by
  simp only [eulerS, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl
  · rw [eA0]; exact contDiff_const.contDiffOn
  · rw [eA1]; exact (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn
  · rw [eA2]; exact (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffOn

private lemma applyPDO_euler (v : R2 → ℝ) (x : R2) :
    applyPDO eulerS eulerA v x = x 0 * partialDeriv 0 v x + x 1 * partialDeriv 1 v x - v x := by
  unfold applyPDO eulerS
  rw [Finset.sum_insert (by simp [ne01, ne02]), Finset.sum_insert (by simp [ne12]), Finset.sum_singleton, mp0, mp1, mp2]
  simp only [eulerA, ne01, ne02, ne12.symm, ↓reduceIte]; ring

private lemma applyPDOTranspose_euler (φ : R2 → ℝ) (x : R2) :
    applyPDOTranspose eulerS eulerA φ x = -partialDeriv 0 (fun y => y 0 * φ y) x - partialDeriv 1 (fun y => y 1 * φ y) x - φ x := by
  unfold applyPDOTranspose eulerS
  rw [Finset.sum_insert (by simp [ne01, ne02]), Finset.sum_insert (by simp [ne12]), Finset.sum_singleton,
    mo0, mo1, mo2, mp0, mp1, mp2, eA0, eA1, eA2]; ring

private noncomputable def uRad (x : R2) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
private noncomputable def uEps (ε : ℝ) (x : R2) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + ε ^ 2)
private noncomputable def eulerD (β : MI2) (x : R2) : ℝ :=
  if β = α0 then uRad x else if β = α1 then x 0 / uRad x else if β = α2 then x 1 / uRad x else 0

private lemma cont_uRad : Continuous uRad := Real.continuous_sqrt.comp (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
private lemma cont_uEps (ε : ℝ) : Continuous (uEps ε) := Real.continuous_sqrt.comp ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add continuous_const)
private lemma uEps_pos {ε : ℝ} (hε : 0 < ε) (x : R2) : 0 < uEps ε x := Real.sqrt_pos.mpr (by positivity)

private lemma abs_le_uRad (i : Fin 2) (x : R2) : |x i| ≤ uRad x := by
  unfold uRad; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by fin_cases i <;> dsimp <;> nlinarith)

private lemma abs_div_uRad (i : Fin 2) (x : R2) : |x i / uRad x| ≤ 1 := by
  by_cases h0 : uRad x = 0
  · simp [h0]
  · have hp : 0 < uRad x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hp, div_le_one hp]; exact abs_le_uRad i x

private lemma abs_div_uEps {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : R2) : |x i / uEps ε x| ≤ 1 := by
  have hp := uEps_pos hε x; rw [abs_div, abs_of_pos hp, div_le_one hp]; unfold uEps; rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by fin_cases i <;> dsimp <;> nlinarith)

private lemma hd_uEps {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : R2) :
    HasDerivAt (fun t : ℝ => uEps ε (Function.update x i t)) (x i / uEps ε x) (x i) := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x i) (x i) := by simpa using hasDerivAt_pow 2 (x i)
  have hval : 1 / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + ε ^ 2)) * (2 * x i) = x i / uEps ε x := by
    unfold uEps; have h := (uEps_pos hε x).ne'; field_simp [h]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [show (fun t : ℝ => uEps ε (Function.update x 0 t)) = fun t => Real.sqrt (t ^ 2 + x 1 ^ 2 + ε ^ 2) by funext t; simp [uEps]]
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + x 1 ^ 2 + ε ^ 2) (2 * x 0) (x 0) := by simpa using (hsq.add_const (x 1 ^ 2)).add_const (ε ^ 2)
    have h := (Real.hasDerivAt_sqrt (by positivity : x 0 ^ 2 + x 1 ^ 2 + ε ^ 2 ≠ 0)).comp (x 0) h1
    rwa [hval] at h
  · rw [show (fun t : ℝ => uEps ε (Function.update x 1 t)) = fun t => Real.sqrt (x 0 ^ 2 + t ^ 2 + ε ^ 2) by funext t; simp [uEps]]
    have h1 : HasDerivAt (fun t : ℝ => x 0 ^ 2 + t ^ 2 + ε ^ 2) (2 * x 1) (x 1) := by simpa using (hsq.const_add (x 0 ^ 2)).add_const (ε ^ 2)
    have h := (Real.hasDerivAt_sqrt (by positivity : x 0 ^ 2 + x 1 ^ 2 + ε ^ 2 ≠ 0)).comp (x 1) h1
    rwa [hval] at h

private lemma pd_uEps {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : R2) : partialDeriv i (uEps ε) x = x i / uEps ε x := (hd_uEps hε i x).deriv
private lemma cont_pd_uEps {ε : ℝ} (hε : 0 < ε) (i : Fin 2) : Continuous (partialDeriv i (uEps ε)) := by
  rw [show partialDeriv i (uEps ε) = fun x => x i / uEps ε x from funext (pd_uEps hε i)]
  exact (continuous_apply i).div (cont_uEps ε) fun x => (uEps_pos hε x).ne'

private lemma pd_eq_fderiv {ψ : R2 → ℝ} (hψ : Differentiable ℝ ψ) (i : Fin 2) (x : R2) :
    partialDeriv i ψ x = fderiv ℝ ψ x (Pi.single i 1) := by
  have hupd : HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) :=
    hasDerivAt_pi.2 fun j => by
      by_cases h : j = i
      · subst h; simpa [Function.update_self] using hasDerivAt_id' (x j)
      · simpa [Function.update_of_ne h, Pi.single_eq_of_ne h] using hasDerivAt_const (x i) (x j)
  have hfx : HasFDerivAt ψ (fderiv ℝ ψ x) (Function.update x i (x i)) := by rw [Function.update_eq_self]; exact (hψ x).hasFDerivAt
  exact (hfx.comp_hasDerivAt (x i) hupd).deriv

private lemma hd_coord {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 2) (x : R2) :
    HasDerivAt (fun t : ℝ => ψ (Function.update x i t)) (partialDeriv i ψ x) (x i) := by
  have hu : ContDiff ℝ ∞ (fun t : ℝ => Function.update x i t) := contDiff_pi.2 fun j => by
    by_cases h : j = i
    · subst h; simp only [Function.update_self]; exact contDiff_id
    · simp only [Function.update_of_ne h]; exact contDiff_const
  exact ((hψ.comp hu).differentiable (by simp)).differentiableAt.hasDerivAt

private lemma cont_pd {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 2) : Continuous (partialDeriv i ψ) := by
  rw [show partialDeriv i ψ = fun x => fderiv ℝ ψ x (Pi.single i 1) from funext (pd_eq_fderiv (hψ.differentiable (by simp)) i)]
  exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma hcs_pd {ψ : R2 → ℝ} (hψ : HasCompactSupport ψ) (i : Fin 2) : HasCompactSupport (partialDeriv i ψ) :=
  HasCompactSupport.of_support_subset_isCompact hψ.isCompact fun x hx => by
    by_contra hnot
    have hu : Continuous (fun t : ℝ => Function.update x i t) := continuous_pi fun j => by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne h]; exact continuous_const
    have hev : (fun t : ℝ => ψ (Function.update x i t)) =ᶠ[nhds (x i)] 0 := by
      filter_upwards [((isClosed_tsupport ψ).isOpen_compl.preimage hu).mem_nhds (by simpa [Function.update_eq_self] using hnot)] with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    exact hx (by unfold partialDeriv; rw [hev.deriv_eq]; simp)

private lemma ibp_1d {g ψ g' ψ' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hg' : Continuous g') (hψ' : Continuous ψ') (hsupp : HasCompactSupport ψ) :
    ∫ t : ℝ, g t * ψ' t = - ∫ t : ℝ, g' t * ψ t := by
  have hgC : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hψC : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  set M := max R 1; let B := M + 2
  have hψ0 : ∀ t : ℝ, M < |t| → ψ t = 0 := fun t ht => by
    by_contra hne; have hm := hR (subset_tsupport ψ hne); rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm; linarith [le_max_left R 1]
  have hψ'0 : ∀ t : ℝ, M + 1 < |t| → ψ' t = 0 := fun t ht => (hψ t).unique <|
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_iff_exists_mem.mpr
      ⟨{s : ℝ | M < |s|}, (isOpen_lt continuous_const continuous_abs).mem_nhds (by show M < |t|; linarith), fun s hs => hψ0 s hs⟩)
  have hint : ∀ f : ℝ → ℝ, (∀ t, M + 1 < |t| → f t = 0) → ∫ t : ℝ, f t = ∫ t in (-B)..B, f t := fun f hf => by
    rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 1] : -B ≤ B),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht; by_contra hne; apply ht
    have hle : |t| ≤ M + 1 := by by_contra hgt; push Not at hgt; exact hne (hf t hgt)
    rw [abs_le] at hle; exact ⟨by linarith, by linarith⟩
  rw [hint _ fun t ht => by rw [hψ'0 t ht, mul_zero], hint _ fun t ht => by rw [hψ0 t (by linarith), mul_zero]]
  have ia : IntervalIntegrable (fun y => g' y * ψ y) volume (-B) B := (hg'.mul hψC).intervalIntegrable (-B) B (μ := volume)
  have ib : IntervalIntegrable (fun y => g y * ψ' y) volume (-B) B := (hgC.mul hψ').intervalIntegrable (-B) B (μ := volume)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hg t).mul (hψ t)) (ia.add ib)
  have hB : 0 < B := by linarith [le_max_right R 1]
  simp only [Pi.mul_apply] at hftc
  rw [hψ0 B (by rw [abs_of_pos hB]; linarith), hψ0 (-B) (by rw [abs_neg, abs_of_pos hB]; linarith),
    mul_zero, mul_zero, sub_self, intervalIntegral.integral_add ia ib] at hftc; linarith

private lemma ibp_uEps {ε : ℝ} (hε : 0 < ε) (i : Fin 2) {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∫ x : R2, uEps ε x * partialDeriv i ψ x = - ∫ x : R2, partialDeriv i (uEps ε) x * ψ x := by
  have hi1 : Integrable (fun x : R2 => uEps ε x * partialDeriv i ψ x) volume :=
    ((cont_uEps ε).mul (cont_pd hψ i)).integrable_of_hasCompactSupport (hcs_pd hs i).mul_left
  have hi2 : Integrable (fun x : R2 => partialDeriv i (uEps ε) x * ψ x) volume :=
    ((cont_pd_uEps hε i).mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left
  let e : R2 ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e.symm volume volume := (volume_preserving_finTwoArrow ℝ).symm
  rw [(hmp.integral_comp' (fun x : R2 => uEps ε x * partialDeriv i ψ x)).symm,
    (hmp.integral_comp' (fun x : R2 => partialDeriv i (uEps ε) x * ψ x)).symm]
  have hp1 : Integrable (fun p : ℝ × ℝ => uEps ε (e.symm p) * partialDeriv i ψ (e.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hi1
  have hp2 : Integrable (fun p : ℝ × ℝ => partialDeriv i (uEps ε) (e.symm p) * ψ (e.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hi2
  have hslice : ∀ x0 : R2, ∫ t : ℝ, uEps ε (Function.update x0 i t) * partialDeriv i ψ (Function.update x0 i t) =
      - ∫ t : ℝ, partialDeriv i (uEps ε) (Function.update x0 i t) * ψ (Function.update x0 i t) := fun x0 => by
    have hu : Continuous (fun t : ℝ => Function.update x0 i t) := continuous_pi fun j => by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne h]; exact continuous_const
    obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : R2)
    have hcs : HasCompactSupport (fun t : ℝ => ψ (Function.update x0 i t)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun t ht => by
        have hm := hR (subset_tsupport ψ ht); rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
        simpa using (norm_le_pi_norm (Function.update x0 i t) i).trans hm
    exact ibp_1d
      (fun t => by rw [pd_uEps hε i]; simpa [Function.update_idem] using hd_uEps hε i (Function.update x0 i t))
      (fun t => by simpa [Function.update_idem] using hd_coord hψ i (Function.update x0 i t))
      ((cont_pd_uEps hε i).comp hu) ((cont_pd hψ i).comp hu) hcs
  change (∫ p : ℝ × ℝ, _ ∂(volume.prod volume)) = - ∫ p : ℝ × ℝ, _ ∂(volume.prod volume)
  fin_cases i
  · rw [integral_prod_symm _ hp1, integral_prod_symm _ hp2, ← integral_neg]; congr 1; funext y
    simp_rw [show ∀ t : ℝ, e.symm (t, y) = Function.update (![0, y] : R2) 0 t from fun t => by ext j; fin_cases j <;> simp [e]]
    exact hslice ![0, y]
  · rw [integral_prod _ hp1, integral_prod _ hp2, ← integral_neg]; congr 1; funext x
    simp_rw [show ∀ t : ℝ, e.symm (x, t) = Function.update (![x, 0] : R2) 1 t from fun t => by ext j; fin_cases j <;> simp [e]]
    exact hslice ![x, 0]

private lemma ibp_uRad (i : Fin 2) {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∫ x : R2, uRad x * partialDeriv i ψ x = - ∫ x : R2, (x i / uRad x) * ψ x := by
  have heps : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun _ => by positivity
  have htend : ∀ x : R2, Tendsto (fun m : ℕ => uEps (1 / ((m : ℝ) + 1)) x) atTop (nhds (uRad x)) := fun x =>
    (Real.continuous_sqrt.tendsto _).comp (by simpa using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2))
  have hLHS : Tendsto (fun m : ℕ => ∫ x : R2, uEps (1 / ((m : ℝ) + 1)) x * partialDeriv i ψ x) atTop (nhds (∫ x : R2, uRad x * partialDeriv i ψ x)) :=
    tendsto_integral_of_dominated_convergence (fun x : R2 => (uRad x + 1) * |partialDeriv i ψ x|)
      (fun _ => ((cont_uEps _).mul (cont_pd hψ i)).aestronglyMeasurable)
      (((cont_uRad.add continuous_const).mul (cont_pd hψ i).abs).integrable_of_hasCompactSupport ((hcs_pd hs i).comp_left abs_zero).mul_left)
      (fun m => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (uEps_pos (heps m) x)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        unfold uEps uRad; rw [Real.sqrt_le_left (by linarith [Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)])]
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2), Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2), heps m, h1])
      (Eventually.of_forall fun x => (htend x).mul_const _)
  have hRHS : Tendsto (fun m : ℕ => ∫ x : R2, partialDeriv i (uEps (1 / ((m : ℝ) + 1))) x * ψ x) atTop (nhds (∫ x : R2, (x i / uRad x) * ψ x)) :=
    tendsto_integral_of_dominated_convergence (fun x : R2 => |ψ x|)
      (fun m => ((cont_pd_uEps (heps m) i).mul hψ.continuous).aestronglyMeasurable)
      (hψ.continuous.abs.integrable_of_hasCompactSupport (hs.comp_left abs_zero))
      (fun m => Eventually.of_forall fun x => by
        rw [pd_uEps (heps m) i, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_div_uEps (heps m) i x) (abs_nonneg _)).trans_eq (one_mul _))
      (Eventually.of_forall fun x => by
        simp_rw [pd_uEps (heps _) i]
        by_cases hx : x i = 0
        · simp [hx]
        · exact (tendsto_const_nhds.div (htend x) fun h0 => hx (abs_eq_zero.mp (le_antisymm (h0 ▸ abs_le_uRad i x) (abs_nonneg _)))).mul_const _)
  refine tendsto_nhds_unique hLHS (hRHS.neg.congr fun m => (ibp_uEps (heps m) i hψ hs).symm)

private lemma isWkpLoc_uRad : IsWkpLoc Set.univ 1 2 uRad eulerD := by
  refine ⟨funext fun x => by simp [eulerD, α0], fun β hβ => ?_⟩
  have hcase : β = α0 ∨ β = α1 ∨ β = α2 := by
    rw [multiOrder, Fin.sum_univ_two] at hβ
    by_cases h0 : β 0 = 0
    · by_cases h1 : β 1 = 0
      · exact Or.inl (by ext i; fin_cases i <;> simp [α0, h0, h1])
      · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp [α2, h0, show β 1 = 1 by omega]))
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [α1, show β 0 = 1 by omega, show β 1 = 0 by omega]))
  have h1int (i : Fin 2) (K : Set R2) (hK : IsCompact K) : IntegrableOn (fun x : R2 => (x i / uRad x) ^ 2) K volume :=
    (continuousOn_const (c := (1 : ℝ))).integrableOn_compact hK |>.mono'
      ((((measurable_pi_apply i).div cont_uRad.measurable).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_pow]; nlinarith [abs_div_uRad i x, abs_nonneg (x i / uRad x)])
  rcases hcase with rfl | rfl | rfl
  · refine ⟨fun K hK _ => ?_, fun φ _ => by rw [mo0, mp0]; simp [eulerD]⟩
    rw [show (fun x : R2 => |eulerD α0 x| ^ (2 : ℝ)) = fun x => uRad x ^ 2 from funext fun x => by simp [eulerD, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two]]
    exact (cont_uRad.pow 2).continuousOn.integrableOn_compact hK
  · refine ⟨fun K hK _ => ?_, fun φ ⟨hs, hc, _⟩ => ?_⟩
    · rw [show (fun x : R2 => |eulerD α1 x| ^ (2 : ℝ)) = fun x => (x 0 / uRad x) ^ 2 from funext fun x => by simp [eulerD, ne01.symm, Real.rpow_two, sq_abs]]
      exact h1int 0 K hK
    · rw [mo1, mp1, show (fun x : R2 => eulerD α1 x * φ x) = fun x => (x 0 / uRad x) * φ x from funext fun x => by simp [eulerD, ne01.symm], pow_one, neg_one_mul]
      exact ibp_uRad 0 hs hc
  · refine ⟨fun K hK _ => ?_, fun φ ⟨hs, hc, _⟩ => ?_⟩
    · rw [show (fun x : R2 => |eulerD α2 x| ^ (2 : ℝ)) = fun x => (x 1 / uRad x) ^ 2 from funext fun x => by simp [eulerD, ne02.symm, ne12.symm, Real.rpow_two, sq_abs]]
      exact h1int 1 K hK
    · rw [mo2, mp2, show (fun x : R2 => eulerD α2 x * φ x) = fun x => (x 1 / uRad x) * φ x from funext fun x => by simp [eulerD, ne02.symm, ne12.symm], pow_one, neg_one_mul]
      exact ibp_uRad 1 hs hc

private lemma dist_euler_uRad (φ : R2 → ℝ) (hφ : IsTestFun Set.univ φ) :
    ∫ x : R2, uRad x * applyPDOTranspose eulerS eulerA φ x = 0 := by
  rcases hφ with ⟨hs, hc, _⟩
  let ψ (i : Fin 2) : R2 → ℝ := fun y => y i * φ y
  have hψs (i : Fin 2) : ContDiff ℝ ∞ (ψ i) := (contDiff_apply ℝ ℝ i).mul hs
  have hψc (i : Fin 2) : HasCompactSupport (ψ i) := hc.mul_left
  have hI (i : Fin 2) : Integrable (fun x : R2 => uRad x * partialDeriv i (ψ i) x) volume :=
    (cont_uRad.mul (cont_pd (hψs i) i)).integrable_of_hasCompactSupport (hcs_pd (hψc i) i).mul_left
  have hI2 : Integrable (fun x : R2 => uRad x * φ x) volume := (cont_uRad.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hJ (i : Fin 2) : Integrable (fun x : R2 => (x i / uRad x) * ψ i x) volume :=
    ((hs.continuous.abs.mul (continuous_apply i).abs).integrable_of_hasCompactSupport (hc.comp_left abs_zero).mul_right).mono'
      ((((measurable_pi_apply i).div cont_uRad.measurable).mul (hψs i).continuous.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        dsimp only [ψ]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |x i / uRad x| * (|x i| * |φ x|) ≤ 1 * (|x i| * |φ x|) := mul_le_mul_of_nonneg_right (abs_div_uRad i x) (by positivity)
          _ = |φ x| * |x i| := by ring)
  have hI0n : Integrable (fun x : R2 => -(uRad x * partialDeriv 0 (ψ 0) x)) volume := (hI 0).neg
  have hI01 : Integrable (fun x : R2 => -(uRad x * partialDeriv 0 (ψ 0) x) - uRad x * partialDeriv 1 (ψ 1) x) volume := hI0n.sub (hI 1)
  rw [show (fun x : R2 => uRad x * applyPDOTranspose eulerS eulerA φ x) =
        fun x => -(uRad x * partialDeriv 0 (ψ 0) x) - (uRad x * partialDeriv 1 (ψ 1) x) - (uRad x * φ x) from
        funext fun x => by rw [applyPDOTranspose_euler]; dsimp only [ψ]; ring,
    integral_sub hI01 hI2, integral_sub hI0n (hI 1), integral_neg,
    ibp_uRad 0 (hψs 0) (hψc 0), ibp_uRad 1 (hψs 1) (hψc 1)]
  have hadd : (∫ x : R2, (x 0 / uRad x) * ψ 0 x) + (∫ x : R2, (x 1 / uRad x) * ψ 1 x) = ∫ x : R2, uRad x * φ x := by
    rw [← integral_add (hJ 0) (hJ 1)]; congr 1; funext x; dsimp only [ψ]
    by_cases h0 : uRad x = 0
    · have hz (i : Fin 2) : x i = 0 := abs_eq_zero.mp (le_antisymm (h0 ▸ abs_le_uRad i x) (abs_nonneg _))
      simp [h0, hz 0, hz 1]
    · field_simp [h0]; simp only [uRad]; rw [Real.sq_sqrt (by positivity)]; ring
  linarith

private lemma smooth_euler_odd {v : R2 → ℝ} (hv : ContDiff ℝ ∞ v) (hpde : ∀ x : R2, applyPDO eulerS eulerA v x = 0) :
    ∀ x : R2, v (-x) = -v x := by
  have hd := hv.differentiable (by simp)
  have hv0 : v 0 = 0 := by have h := hpde 0; rw [applyPDO_euler] at h; simp at h; linarith
  have hlin (x : R2) : v x = fderiv ℝ v 0 x := by
    have hrad (t : ℝ) : HasDerivAt (fun s : ℝ => v (s • x)) (x 0 * partialDeriv 0 v (t • x) + x 1 * partialDeriv 1 v (t • x)) t := by
      have hc := (hd (t • x)).hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const x)
      have hx : x = x 0 • Pi.single (0 : Fin 2) (1 : ℝ) + x 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp
      have hdv : fderiv ℝ v (t • x) x = x 0 * partialDeriv 0 v (t • x) + x 1 * partialDeriv 1 v (t • x) := by
        have h := congr_arg (fderiv ℝ v (t • x)) hx
        rw [map_add, map_smul, map_smul, ← pd_eq_fderiv hd 0, ← pd_eq_fderiv hd 1] at h; simpa [smul_eq_mul] using h
      rwa [hdv] at hc
    have hqd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => v (s • x) / s) 0 t := fun t ht => by
      have h := (hrad t).div (hasDerivAt_id' t) (ne_of_gt ht)
      have hp := hpde (t • x); rw [applyPDO_euler] at hp; simp only [Pi.smul_apply, smul_eq_mul] at hp
      rwa [show ((x 0 * partialDeriv 0 v (t • x) + x 1 * partialDeriv 1 v (t • x)) * t - v (t • x) * 1) / t ^ 2 = 0 by
        rw [show (x 0 * partialDeriv 0 v (t • x) + x 1 * partialDeriv 1 v (t • x)) * t - v (t • x) * 1 = 0 by linarith, zero_div]] at h
    have hconst : ∀ t ∈ Set.Ioi (0 : ℝ), v (t • x) / t = v x := fun t ht => by
      simpa using (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun s hs => (hqd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [fderivWithin_of_isOpen isOpen_Ioi hs, (hqd s hs).hasFDerivAt.fderiv]; simp)
        ht (Set.mem_Ioi.mpr zero_lt_one)
    have ht1 : Tendsto (fun t : ℝ => v (t • x) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (v x)) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hconst t ht).symm)
    refine tendsto_nhds_unique ht1 ?_
    have hc0 : HasDerivAt (fun s : ℝ => v (s • x)) (fderiv ℝ v 0 x) 0 :=
      (by simpa using (hd 0).hasFDerivAt : HasFDerivAt v (fderiv ℝ v 0) ((0 : ℝ) • x)).comp_hasDerivAt 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const x)
    simpa [slope, vsub_eq_sub, hv0, smul_eq_mul, inv_mul_eq_div] using hc0.tendsto_slope_zero_right
  intro x; rw [hlin (-x), hlin x, map_neg]

private def boxK : Set R2 := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1

private lemma int_uRad_pos : 0 < ∫ x in boxK, uRad x ^ 2 := by
  let subB : Set R2 := Set.pi Set.univ fun _ => Set.Icc (1 / 2 : ℝ) 1
  have hsc : IsCompact subB := isCompact_univ_pi fun _ => isCompact_Icc
  have h1 : ∫ _ in subB, (1 / 2 : ℝ) ≤ ∫ x in subB, uRad x ^ 2 :=
    setIntegral_mono_on (integrableOn_const (hs := hsc.measure_lt_top.ne))
      ((cont_uRad.pow 2).continuousOn.integrableOn_compact hsc) (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      fun x hx => by rw [uRad, Real.sq_sqrt (by positivity)]; nlinarith [(hx 0 (Set.mem_univ 0)).1, (hx 1 (Set.mem_univ 1)).1]
  have h2 : ∫ x in subB, uRad x ^ 2 ≤ ∫ x in boxK, uRad x ^ 2 :=
    setIntegral_mono_set ((cont_uRad.pow 2).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc))
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun x hx i _ => ⟨by linarith [(hx i (Set.mem_univ i)).1], (hx i (Set.mem_univ i)).2⟩)
  have hvol : (0 : ℝ) < (volume : Measure R2).real subB := by
    rw [Measure.real, show (volume : Measure R2) subB = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) by
      change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) subB = _; rw [Measure.pi_pi]; simp only [Real.volume_Icc, Fin.prod_univ_two]; norm_num]
    exact ENNReal.toReal_pos (mul_ne_zero (by simp) (by simp)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [setIntegral_const, smul_eq_mul] at h1; linarith

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255707.main) := by
  open OMA.S_mo_255707 MeasureTheory Filter in
  open scoped ContDiff in
  intro hmain
  rcases hmain 2 (by norm_num) Set.univ isOpen_univ eulerS eulerA eulerA_smooth
      1 2 (by norm_num) uRad eulerD isWkpLoc_uRad dist_euler_uRad with ⟨uSeq, hu_s, hu_p, hu_t⟩
  have hK : IsCompact boxK := isCompact_univ_pi fun _ => isCompact_Icc
  have ht0 : Tendsto (fun j => ∫ x in boxK, |uSeq j x - uRad x| ^ (2 : ℝ)) atTop (nhds 0) := by
    simpa [mp0, eulerD] using hu_t boxK hK (Set.subset_univ _) α0 (by rw [mo0]; norm_num)
  have hge (j : ℕ) : ∫ x in boxK, uRad x ^ 2 ≤ ∫ x in boxK, |uSeq j x - uRad x| ^ (2 : ℝ) := by
    have hs := contDiffOn_univ.mp (hu_s j)
    have hodd := smooth_euler_odd hs fun x => hu_p j x (Set.mem_univ x)
    rw [show (fun x : R2 => |uSeq j x - uRad x| ^ (2 : ℝ)) = fun x => (uSeq j x - uRad x) ^ 2 from funext fun x => by rw [Real.rpow_two, sq_abs]]
    have hmp : MeasurePreserving (fun x : R2 => -x) (volume : Measure R2) volume :=
      measurePreserving_pi _ _ fun _ => ⟨measurable_neg, Measure.map_neg_eq_self _⟩
    have hpre : Neg.neg ⁻¹' boxK = boxK := by
      ext x; simp only [Set.mem_preimage, boxK, Set.mem_univ_pi, Set.mem_Icc, Pi.neg_apply]
      exact ⟨fun h i => ⟨by linarith [(h i).2], by linarith [(h i).1]⟩, fun h i => ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩
    have hneg : (∫ x in boxK, (uSeq j x - uRad x) ^ 2) = ∫ x in boxK, (uSeq j x + uRad x) ^ 2 := by
      have h := hmp.setIntegral_preimage_emb (Homeomorph.neg R2).measurableEmbedding (fun x : R2 => (uSeq j x - uRad x) ^ 2) boxK
      rw [hpre] at h; rw [← h]; congr 1; funext x; rw [hodd x, show uRad (-x) = uRad x by simp [uRad]]; ring
    have hI1 : IntegrableOn (fun x : R2 => (uSeq j x - uRad x) ^ 2) boxK volume := ((hs.continuous.sub cont_uRad).pow 2).continuousOn.integrableOn_compact hK
    have hI2 : IntegrableOn (fun x : R2 => (uSeq j x + uRad x) ^ 2) boxK volume := ((hs.continuous.add cont_uRad).pow 2).continuousOn.integrableOn_compact hK
    have hmono : ∫ x in boxK, (2 * uRad x ^ 2) ≤ ∫ x in boxK, ((uSeq j x - uRad x) ^ 2 + (uSeq j x + uRad x) ^ 2) :=
      setIntegral_mono_on ((continuous_const.mul (cont_uRad.pow 2)).continuousOn.integrableOn_compact hK) (hI1.add hI2)
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun x _ => by nlinarith [sq_nonneg (uSeq j x)]
    rw [integral_const_mul, integral_add hI1 hI2] at hmono; linarith
  linarith [ge_of_tendsto' ht0 hge, int_uRad_pos]
