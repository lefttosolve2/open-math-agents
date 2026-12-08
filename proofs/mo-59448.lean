import OMAStatements.S_mo_59448
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

section ProofHelpers

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal

private abbrev R2 := Fin 2 → ℝ

private noncomputable def pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (f : R2 → E) (x : R2) : E :=
  fderiv ℝ f x (Pi.single i 1)

private noncomputable def lapR (f : R2 → ℝ) (x : R2) : ℝ :=
  pd 0 (pd 0 f) x + pd 1 (pd 1 f) x

private noncomputable def adjR (w f : R2 → ℝ) (x : R2) : ℝ :=
  (w x)⁻¹ * lapR (fun y => w y * f y) x

-- 1. Partial derivative calculus rules

private lemma diffAt_coord (a : Fin 2) (x : R2) :
    DifferentiableAt ℝ (fun y : R2 => y a) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) a).differentiableAt

private lemma contDiff_coord (a : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => y a) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) a).contDiff

private lemma contDiffAt_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : R2 → E} {x : R2} (i : Fin 2)
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (pd i f) x :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma contDiff_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R2 → E} (i : Fin 2) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (pd i f) := by
  rw [contDiff_iff_contDiffAt] at hf ⊢
  intro x
  exact contDiffAt_pd i (hf x)

private lemma contDiffOn_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set R2} (hU : IsOpen U) {f : R2 → E} (i : Fin 2)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : ContDiffOn ℝ (⊤ : ℕ∞) (pd i f) U := by
  intro x hx
  exact (contDiffAt_pd i (hf.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt

private lemma contDiff_laplacian {u : R2 → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (OMA.S_mo_59448.laplacian u) := by
  have heq : OMA.S_mo_59448.laplacian u = fun x => pd 0 (pd 0 u) x + pd 1 (pd 1 u) x := by
    ext x; simp only [OMA.S_mo_59448.laplacian, Fin.sum_univ_two]; rfl
  rw [heq]
  exact (contDiff_pd 0 (contDiff_pd 0 hu)).add (contDiff_pd 1 (contDiff_pd 1 hu))

private lemma contDiff_lapR {u : R2 → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (lapR u) :=
  (contDiff_pd 0 (contDiff_pd 0 hu)).add (contDiff_pd 1 (contDiff_pd 1 hu))

private lemma pd_congr_of_ev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : R2 → E} {x : R2} (i : Fin 2) (h : f =ᶠ[𝓝 x] g) : pd i f x = pd i g x := by
  unfold pd; rw [h.fderiv_eq]

private lemma pd_congr_ev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : R2 → E} {x : R2} (i : Fin 2) (h : f =ᶠ[𝓝 x] g) :
    pd i f =ᶠ[𝓝 x] pd i g :=
  h.eventuallyEq_nhds.mono fun _ hy => pd_congr_of_ev i hy

private lemma pd_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : R2 → E} {x : R2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  unfold pd
  change fderiv ℝ (f + g) x (Pi.single i 1) = _
  rw [fderiv_add hf hg]; rfl

private lemma pd_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : R2 → E} {x : R2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  unfold pd
  change fderiv ℝ (f - g) x (Pi.single i 1) = _
  rw [fderiv_sub hf hg]; rfl

private lemma pd_const_mul {f : R2 → ℝ} {x : R2} (i : Fin 2) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => c * f y) x = c * pd i f x := by
  unfold pd
  change fderiv ℝ (c • f) x (Pi.single i 1) = _
  rw [fderiv_const_smul hf]; rfl

private lemma pd_mul_real {f g : R2 → ℝ} {x : R2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  unfold pd
  change fderiv ℝ (f * g) x (Pi.single i 1) = _
  rw [fderiv_mul hf hg]
  simp [smul_eq_mul]
  ring

private lemma pd_mul_complex {f g : R2 → ℂ} {x : R2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  unfold pd
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x (Pi.single i 1) = _
  rw [h]
  simp [smul_eq_mul]
  ring

private lemma pd_ofReal {f : R2 → ℝ} {x : R2} (i : Fin 2) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => (f y : ℂ)) x = ((pd i f x : ℝ) : ℂ) := by
  unfold pd
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x (Pi.single i 1) = _
  rw [h]; rfl

private lemma laplacian_ofReal {f : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : R2) :
    OMA.S_mo_59448.laplacian (fun y => (f y : ℂ)) x = (lapR f x : ℂ) := by
  simp only [OMA.S_mo_59448.laplacian, Fin.sum_univ_two, lapR, Complex.ofReal_add]
  have h0 : (fun y => pd 0 (fun z => (f z : ℂ)) y) = fun y => ((pd 0 f y : ℝ) : ℂ) :=
    funext fun y => pd_ofReal 0 (hf.differentiable (by simp) y)
  have h1 : (fun y => pd 1 (fun z => (f z : ℂ)) y) = fun y => ((pd 1 f y : ℝ) : ℂ) :=
    funext fun y => pd_ofReal 1 (hf.differentiable (by simp) y)
  change pd 0 (fun y => pd 0 (fun z => (f z : ℂ)) y) x +
      pd 1 (fun y => pd 1 (fun z => (f z : ℂ)) y) x = _
  rw [h0, h1, pd_ofReal 0 ((contDiff_pd 0 hf).differentiable (by simp) x),
    pd_ofReal 1 ((contDiff_pd 1 hf).differentiable (by simp) x)]

private lemma pd_comm {f : R2 → ℝ} {x : R2} (i j : Fin 2) (hf : ContDiffAt ℝ 2 f x) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have h1 : pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    unfold pd
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp x hd.hasFDerivAt
    exact congrArg (fun L => L (Pi.single i 1)) hclm.fderiv
  have h2 : pd j (pd i f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
    unfold pd
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp x hd.hasFDerivAt
    exact congrArg (fun L => L (Pi.single j 1)) hclm.fderiv
  rw [h1, h2, hsym.eq]

private lemma pd_coord (i j : Fin 2) (x : R2) :
    pd i (fun y : R2 => y j) x = if j = i then 1 else 0 := by
  unfold pd
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).hasFDerivAt (x := x)
  change fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j)) x
      (Pi.single i 1) = _
  rw [h.fderiv]
  simp [Pi.single_apply]

private lemma pd_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (c : E) (x : R2) : pd i (fun _ : R2 => c) x = 0 := by
  unfold pd; simp

private lemma pd_log_comp {w : R2 → ℝ} {x : R2} (i : Fin 2)
    (hw : DifferentiableAt ℝ w x) (hwpos : w x ≠ 0) :
    pd i (fun y => Real.log (w y)) x = pd i w x / w x := by
  unfold pd
  have h := ((Real.hasDerivAt_log hwpos).hasFDerivAt.comp x hw.hasFDerivAt).fderiv
  change fderiv ℝ (Real.log ∘ w) x (Pi.single i 1) = _
  rw [h]
  simp [div_eq_inv_mul, mul_comm]

private lemma tsupport_pd_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (f : R2 → E) : tsupport (pd i f) ⊆ tsupport f := by
  intro x hx
  by_contra hnx
  have hcompl : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds hnx
  have hev : f =ᶠ[𝓝 x] 0 := Filter.mem_of_superset hcompl fun y hy =>
    image_eq_zero_of_notMem_tsupport hy
  have hzero : pd i f =ᶠ[𝓝 x] 0 := (pd_congr_ev i hev).trans
    (Filter.Eventually.of_forall fun y => pd_const i 0 y)
  exact notMem_tsupport_iff_eventuallyEq.2 hzero hx

private lemma hasCompactSupport_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) {f : R2 → E} (hf : HasCompactSupport f) : HasCompactSupport (pd i f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_pd_subset i f)

private lemma tsupport_laplacian_subset (u : R2 → ℂ) :
    tsupport (OMA.S_mo_59448.laplacian u) ⊆ tsupport u := by
  have heq : OMA.S_mo_59448.laplacian u = fun x => pd 0 (pd 0 u) x + pd 1 (pd 1 u) x := by
    ext x; simp only [OMA.S_mo_59448.laplacian, Fin.sum_univ_two]; rfl
  rw [heq]
  exact (tsupport_add _ _).trans (Set.union_subset
    ((tsupport_pd_subset 0 _).trans (tsupport_pd_subset 0 _))
    ((tsupport_pd_subset 1 _).trans (tsupport_pd_subset 1 _)))

private lemma hasCompactSupport_laplacian {u : R2 → ℂ} (hu : HasCompactSupport u) :
    HasCompactSupport (OMA.S_mo_59448.laplacian u) :=
  hu.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset u)

private lemma tsupport_lapR_subset (u : R2 → ℝ) :
    tsupport (lapR u) ⊆ tsupport u :=
  (tsupport_add _ _).trans (Set.union_subset
    ((tsupport_pd_subset 0 _).trans (tsupport_pd_subset 0 _))
    ((tsupport_pd_subset 1 _).trans (tsupport_pd_subset 1 _)))

private lemma hasCompactSupport_lapR {u : R2 → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (lapR u) := by
  refine hu.of_isClosed_subset (isClosed_tsupport _) ?_
  exact (tsupport_add _ _).trans (Set.union_subset
    ((tsupport_pd_subset 0 _).trans (tsupport_pd_subset 0 _))
    ((tsupport_pd_subset 1 _).trans (tsupport_pd_subset 1 _)))

private lemma contDiff_mul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set R2} (hU : IsOpen U) {w : R2 → ℝ} {u : R2 → E}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hsupp : tsupport u ⊆ U) : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x • u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hw.contDiffAt (hU.mem_nhds hx)).smul (hu.contDiffAt)
  · have hnx : x ∉ tsupport u := fun h => hx (hsupp h)
    have hev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnx
    refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
    exact hev.mono fun y hy => by simp [hy]

private lemma contDiff_inv_mul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set R2} (hU : IsOpen U) {w : R2 → ℝ} {u : R2 → E}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) (hwpos : ∀ x ∈ U, 0 < w x)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : tsupport u ⊆ U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (w x)⁻¹ • u x) :=
  contDiff_mul_of_tsupport_subset hU (hw.inv fun x hx => (hwpos x hx).ne') hu hsupp

private lemma tsupport_ofReal_subset (u : R2 → ℝ) :
    tsupport (fun x => (u x : ℂ)) ⊆ tsupport u :=
  closure_minimal (fun x hx => subset_tsupport u fun h => by simp [h] at hx) (isClosed_tsupport _)

private lemma tsupport_smul_right_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : R2 → ℝ) (u : R2 → E) : tsupport (fun x => w x • u x) ⊆ tsupport u :=
  closure_minimal (fun x hx => subset_tsupport u fun h => by simp [h] at hx) (isClosed_tsupport _)

private lemma hasCompactSupport_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : R2 → ℝ) {u : R2 → E} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x => w x • u x) :=
  hu.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_right_subset w u)

-- 2. Integration by parts for compactly supported smooth functions on ℝ²

private lemma integral_deriv_eq_zero_of_compact {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) : ∫ t : ℝ, deriv f t = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le (by norm_num) (le_max_right R 1)
  let M : ℝ := max R 1 + 1
  have hvan : ∀ t, t ∉ Set.Icc (-M) M → f t = 0 := fun t ht => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hd := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hd
    exact ht ⟨by linarith [le_max_left R 1], by linarith [le_max_left R 1]⟩
  have hdvan : ∀ t, t ∉ Set.Ioc (-M) M → deriv f t = 0 := fun t ht => by
    by_cases hlt : t ≤ -M
    · have hev : f =ᶠ[𝓝 t] 0 := Filter.mem_of_superset (Iio_mem_nhds (by linarith : t < -(max R 1)))
        fun y hy => by
          apply image_eq_zero_of_notMem_tsupport
          intro hm; have hd := hR hm
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hd
          linarith [le_max_left R 1, Set.mem_Iio.1 hy]
      rw [hev.deriv_eq]; simp
    · have hgt : M < t := lt_of_not_ge fun hle => ht ⟨lt_of_not_ge hlt, hle⟩
      have hev : f =ᶠ[𝓝 t] 0 := Filter.mem_of_superset (Ioi_mem_nhds (by linarith : max R 1 < t))
        fun y hy => by
          apply image_eq_zero_of_notMem_tsupport
          intro hm; have hd := hR hm
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hd
          linarith [le_max_left R 1, Set.mem_Ioi.1 hy]
      rw [hev.deriv_eq]; simp
  have hset : ∫ t : ℝ, deriv f t = ∫ t in Set.Ioc (-M) M, deriv f t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hdvan).symm
  rw [hset, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  have hcont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hf.differentiable (by simp) t).hasDerivAt) (hcont.intervalIntegrable _ _)]
  have h1 : f M = 0 := by
    apply image_eq_zero_of_notMem_tsupport; intro hm; have hd := hR hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hd
    linarith [le_max_left R 1]
  have h2 : f (-M) = 0 := by
    apply image_eq_zero_of_notMem_tsupport; intro hm; have hd := hR hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hd
    linarith [le_max_left R 1]
  rw [h1, h2, sub_self]

private lemma hasDerivAt_update0 {f : R2 → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f ![x, y]) :
    HasDerivAt (fun t => f ![t, y]) (pd 0 f ![x, y]) x := by
  have hpath : HasDerivAt (fun t : ℝ => (![t, y] : R2)) (Pi.single 0 1) x := by
    have heq : (fun t : ℝ => (![t, y] : R2)) = fun t => t • Pi.single 0 1 + ![0, y] := by
      ext t i; fin_cases i <;> simp
    rw [heq]
    simpa using ((hasDerivAt_id (x : ℝ)).smul_const (Pi.single (0 : Fin 2) (1 : ℝ))).add_const
      (![0, y] : R2)
  exact hf.hasFDerivAt.comp_hasDerivAt x hpath

private lemma hasDerivAt_update1 {f : R2 → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f ![x, y]) :
    HasDerivAt (fun t => f ![x, t]) (pd 1 f ![x, y]) y := by
  have hpath : HasDerivAt (fun t : ℝ => (![x, t] : R2)) (Pi.single 1 1) y := by
    have heq : (fun t : ℝ => (![x, t] : R2)) = fun t => t • Pi.single 1 1 + ![x, 0] := by
      ext t i; fin_cases i <;> simp
    rw [heq]
    simpa using ((hasDerivAt_id (y : ℝ)).smul_const (Pi.single (1 : Fin 2) (1 : ℝ))).add_const
      (![x, 0] : R2)
  exact hf.hasFDerivAt.comp_hasDerivAt y hpath

private lemma integral_pd_eq_zero_of_compact {h : R2 → ℂ} (i : Fin 2)
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    ∫ z : R2, pd i h z = 0 := by
  have hpd_cont : Continuous (pd i h) :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpd_int : Integrable (pd i h) volume :=
    hpd_cont.integrable_of_hasCompactSupport (hasCompactSupport_pd i hsupp)
  have hvp := (volume_preserving_finTwoArrow ℝ).symm
  have heq : ∫ z : R2, pd i h z = ∫ p : ℝ × ℝ, pd i h ![p.1, p.2] :=
    (hvp.integral_comp' (pd i h)).symm
  rw [heq]
  have hint_prod : Integrable (fun p : ℝ × ℝ => pd i h ![p.1, p.2]) volume :=
    (hvp.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).2 hpd_int
  have hmk_cd : ∀ y : ℝ, ContDiff ℝ 1 (fun t : ℝ => (![t, y] : R2)) := fun y =>
    contDiff_pi.2 fun j => by fin_cases j <;> [exact contDiff_id; exact contDiff_const]
  have hmk_cd1 : ∀ x : ℝ, ContDiff ℝ 1 (fun t : ℝ => (![x, t] : R2)) := fun x =>
    contDiff_pi.2 fun j => by fin_cases j <;> [exact contDiff_const; exact contDiff_id]
  match i with
  | 0 =>
    have hint_p : Integrable (fun p : ℝ × ℝ => pd 0 h ![p.1, p.2]) (volume.prod volume) := hint_prod
    change ∫ p : ℝ × ℝ, pd 0 h ![p.1, p.2] ∂(volume.prod volume) = 0
    rw [integral_prod_symm _ hint_p]
    have hinner : ∀ y : ℝ, ∫ x : ℝ, pd 0 h ![x, y] = 0 := fun y => by
      have hderiv : ∀ x : ℝ, deriv (fun t => h ![t, y]) x = pd 0 h ![x, y] := fun x =>
        (hasDerivAt_update0 (hh.differentiable (by simp) ![x, y])).deriv
      simp_rw [← hderiv]
      refine integral_deriv_eq_zero_of_compact (hh.comp (hmk_cd y)) ?_
      obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : R2)
      refine (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun t ht => ?_) isClosed_Icc)
      have hmem : (![t, y] : R2) ∈ tsupport h := subset_tsupport h ht
      have hd := hR hmem
      rw [Metric.mem_closedBall, dist_pi_le_iff (by
        have := dist_nonneg (x := (![t, y] : R2)) (y := 0)
        linarith [Metric.mem_closedBall.1 hd])] at hd
      have h0 := hd 0
      simpa [Real.dist_eq, abs_le] using h0
    simp [hinner]
  | 1 =>
    have hint_p : Integrable (fun p : ℝ × ℝ => pd 1 h ![p.1, p.2]) (volume.prod volume) := hint_prod
    change ∫ p : ℝ × ℝ, pd 1 h ![p.1, p.2] ∂(volume.prod volume) = 0
    rw [integral_prod _ hint_p]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, pd 1 h ![x, y] = 0 := fun x => by
      have hderiv : ∀ y : ℝ, deriv (fun t => h ![x, t]) y = pd 1 h ![x, y] := fun y =>
        (hasDerivAt_update1 (hh.differentiable (by simp) ![x, y])).deriv
      simp_rw [← hderiv]
      refine integral_deriv_eq_zero_of_compact (hh.comp (hmk_cd1 x)) ?_
      obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : R2)
      refine (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun t ht => ?_) isClosed_Icc)
      have hmem : (![x, t] : R2) ∈ tsupport h := subset_tsupport h ht
      have hd := hR hmem
      rw [Metric.mem_closedBall, dist_pi_le_iff (by
        have := dist_nonneg (x := (![x, t] : R2)) (y := 0)
        linarith [Metric.mem_closedBall.1 hd])] at hd
      have h1 := hd 1
      simpa [Real.dist_eq, abs_le] using h1
    simp [hinner]

private lemma ibp_pd_left {f g : R2 → ℂ} (i : Fin 2)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport f) :
    ∫ x : R2, f x * pd i g x = -(∫ x : R2, pd i f x * g x) := by
  have h1 : Integrable (fun x => pd i f x * g x) volume :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous)
      |>.integrable_of_hasCompactSupport ((hasCompactSupport_pd i hsupp).mul_right)
  have h2 : Integrable (fun x => f x * pd i g x) volume :=
    (hf.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport hsupp.mul_right
  have hprod : ∀ x, pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := fun x =>
    pd_mul_complex i (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  have hzero := integral_pd_eq_zero_of_compact i (hf.mul hg) hsupp.mul_right
  simp_rw [hprod] at hzero
  rw [integral_add h1 h2] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

private lemma ibp_laplacian {f g : R2 → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : HasCompactSupport f) :
    ∫ x : R2, f x * OMA.S_mo_59448.laplacian g x =
      ∫ x : R2, OMA.S_mo_59448.laplacian f x * g x := by
  have hstep : ∀ i : Fin 2,
      ∫ x : R2, f x * pd i (pd i g) x = ∫ x : R2, pd i (pd i f) x * g x := fun i => by
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hpf1 : ContDiff ℝ 1 (pd i f) := (contDiff_pd i hf).of_le (by simp)
    have hpg1 : ContDiff ℝ 1 (pd i g) := (contDiff_pd i hg).of_le (by simp)
    rw [ibp_pd_left i hf1 hpg1 hsupp,
      ibp_pd_left i hpf1 hg1 (hasCompactSupport_pd i hsupp), neg_neg]
  have hlg : ∀ x, f x * OMA.S_mo_59448.laplacian g x =
      f x * pd 0 (pd 0 g) x + f x * pd 1 (pd 1 g) x := fun x => by
    simp only [OMA.S_mo_59448.laplacian, Fin.sum_univ_two, mul_add]; rfl
  have hlf : ∀ x, OMA.S_mo_59448.laplacian f x * g x =
      pd 0 (pd 0 f) x * g x + pd 1 (pd 1 f) x * g x := fun x => by
    simp only [OMA.S_mo_59448.laplacian, Fin.sum_univ_two, add_mul]; rfl
  have hint_g : ∀ i : Fin 2, Integrable (fun x => f x * pd i (pd i g) x) volume := fun i =>
    (hf.continuous.mul
      (contDiff_pd i (contDiff_pd i hg)).continuous).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hint_f : ∀ i : Fin 2, Integrable (fun x => pd i (pd i f) x * g x) volume := fun i =>
    ((contDiff_pd i (contDiff_pd i hf)).continuous.mul
      hg.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd i (hasCompactSupport_pd i hsupp)).mul_right
  simp_rw [hlg, hlf]
  rw [integral_add (hint_g 0) (hint_g 1), integral_add (hint_f 0) (hint_f 1), hstep 0, hstep 1]

-- 3. Smooth bump functions on ℝ² and fundamental lemma of calculus of variations

private lemma exists_bump_R2 (x₀ : R2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ χ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball x₀ ρ ∧ (∀ x, 0 ≤ χ x) ∧ χ =ᶠ[𝓝 x₀] 1 := by
  let b : ContDiffBump x₀ := ⟨ρ / 4, ρ / 2, by linarith, by linarith⟩
  refine ⟨b, b.contDiff (n := (⊤ : ℕ∞)), b.hasCompactSupport, ?_, fun _ => b.nonneg,
    b.eventuallyEq_one⟩
  exact b.tsupport_eq.subset.trans (Metric.closedBall_subset_ball (by show ρ / 2 < ρ; linarith))

private lemma eq_zero_of_forall_bump_integral_zero {U : Set R2} (hU : IsOpen U)
    {F : R2 → ℝ} (hFc : ContinuousOn F U)
    (h0 : ∀ u : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ U →
      ∫ x : R2, u x * F x = 0) :
    ∀ x ∈ U, F x = 0 := by
  intro x₀ hx₀
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hopen : IsOpen {x ∈ U | F x < F x₀ / 2} :=
      hFc.isOpen_inter_preimage hU isOpen_Iio
    have hmem : x₀ ∈ {x ∈ U | F x < F x₀ / 2} := ⟨hx₀, by linarith⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen x₀ hmem
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_sub, hχ_nn, hχ_one⟩ := exists_bump_R2 x₀ hρ
    have hχ_U : tsupport χ ⊆ U := hχ_sub.trans fun _ hx => (hball hx).1
    have hint_eq := h0 χ hχ_cd hχ_cs hχ_U
    have hneg_all : ∀ x, χ x * F x ≤ 0 := fun x => by
      by_cases hx : x ∈ tsupport χ
      · have := (hball (hχ_sub hx)).2; nlinarith [hχ_nn x]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.1 hχ_one
    let r' := min r (ρ / 2)
    have hr'_pos : 0 < r' := lt_min hr (by linarith)
    have hr'_sub : Metric.ball x₀ r' ⊆ Metric.ball x₀ ρ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith))
    have hcont_prod : Continuous (fun x => χ x * F x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ U
      · exact hχ_cd.continuous.continuousAt.mul (hFc.continuousAt (hU.mem_nhds hx))
      · have hnx : x ∉ tsupport χ := fun h => hx (hχ_U h)
        refine continuousAt_const (y := (0 : ℝ)).congr ?_
        exact (notMem_tsupport_iff_eventuallyEq.1 hnx).mono fun y hy => by simp [hy]
    have hint : Integrable (fun x => χ x * F x) volume :=
      hcont_prod.integrable_of_hasCompactSupport hχ_cs.mul_right
    have hle_ball : ∫ x : R2, χ x * F x ≤ ∫ x in Metric.ball x₀ r', χ x * F x := by
      have := setIntegral_le_integral (s := Metric.ball x₀ r') hint.neg
        (Filter.Eventually.of_forall fun x => by show 0 ≤ -(χ x * F x); linarith [hneg_all x])
      change ∫ x in Metric.ball x₀ r', -(χ x * F x) ≤ ∫ x : R2, -(χ x * F x) at this
      rw [integral_neg, integral_neg] at this; linarith
    have hball_le : ∫ x in Metric.ball x₀ r', χ x * F x ≤
        ∫ _ in Metric.ball x₀ r', (F x₀ / 2) := by
      refine setIntegral_mono_on hint.integrableOn
        (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball fun x hx => ?_
      have hx1 : χ x = 1 := hr_ball ((Metric.mem_ball.1 hx).trans_le (min_le_left _ _))
      rw [hx1, one_mul]; exact (hball (hr'_sub hx)).2.le
    have hvol_pos : 0 < (volume (Metric.ball x₀ r')).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr'_pos).ne'
        (measure_ball_lt_top.ne)
    have hconst_int : ∫ _ in Metric.ball x₀ r', (F x₀ / 2) =
        (volume (Metric.ball x₀ r')).toReal * (F x₀ / 2) := by simp [Measure.real]
    rw [hint_eq] at hle_ball
    rw [hconst_int] at hball_le
    nlinarith
  · have hopen : IsOpen {x ∈ U | F x₀ / 2 < F x} :=
      hFc.isOpen_inter_preimage hU isOpen_Ioi
    have hmem : x₀ ∈ {x ∈ U | F x₀ / 2 < F x} := ⟨hx₀, by linarith⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen x₀ hmem
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_sub, hχ_nn, hχ_one⟩ := exists_bump_R2 x₀ hρ
    have hχ_U : tsupport χ ⊆ U := hχ_sub.trans fun _ hx => (hball hx).1
    have hint_eq := h0 χ hχ_cd hχ_cs hχ_U
    have hnn_all : ∀ x, 0 ≤ χ x * F x := fun x => by
      by_cases hx : x ∈ tsupport χ
      · have := (hball (hχ_sub hx)).2; nlinarith [hχ_nn x]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.1 hχ_one
    let r' := min r (ρ / 2)
    have hr'_pos : 0 < r' := lt_min hr (by linarith)
    have hr'_sub : Metric.ball x₀ r' ⊆ Metric.ball x₀ ρ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith))
    have hcont_prod : Continuous (fun x => χ x * F x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ U
      · exact hχ_cd.continuous.continuousAt.mul (hFc.continuousAt (hU.mem_nhds hx))
      · have hnx : x ∉ tsupport χ := fun h => hx (hχ_U h)
        refine continuousAt_const (y := (0 : ℝ)).congr ?_
        exact (notMem_tsupport_iff_eventuallyEq.1 hnx).mono fun y hy => by simp [hy]
    have hint : Integrable (fun x => χ x * F x) volume :=
      hcont_prod.integrable_of_hasCompactSupport hχ_cs.mul_right
    have hge_ball : ∫ x in Metric.ball x₀ r', χ x * F x ≤ ∫ x : R2, χ x * F x :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall hnn_all)
    have hball_ge : ∫ _ in Metric.ball x₀ r', (F x₀ / 2) ≤
        ∫ x in Metric.ball x₀ r', χ x * F x := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hint.integrableOn measurableSet_ball fun x hx => ?_
      have hx1 : χ x = 1 := hr_ball ((Metric.mem_ball.1 hx).trans_le (min_le_left _ _))
      rw [hx1, one_mul]; exact (hball (hr'_sub hx)).2.le
    have hvol_pos : 0 < (volume (Metric.ball x₀ r')).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr'_pos).ne'
        (measure_ball_lt_top.ne)
    have hconst_int : ∫ _ in Metric.ball x₀ r', (F x₀ / 2) =
        (volume (Metric.ball x₀ r')).toReal * (F x₀ / 2) := by simp [Measure.real]
    rw [hint_eq] at hge_ball
    rw [hconst_int] at hball_ge
    nlinarith

-- 4. Weighted L² inner product & Parseval reduction to differential commutator

private lemma memLp_of_compact_in_open {Ω U : Set R2} {w : R2 → ℝ}
    (hw_meas : Measurable w) (hw_cont : ContinuousOn w U) (hU : IsOpen U) (_hUΩ : U ⊆ Ω)
    {u : R2 → ℂ} (hu_cont : Continuous u) (hu_cs : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ U) :
    MemLp u 2 (OMA.S_mo_59448.weightedMeasure Ω w) := by
  have hu_meas : AEStronglyMeasurable u (OMA.S_mo_59448.weightedMeasure Ω w) :=
    hu_cont.aestronglyMeasurable
  refine ⟨hu_meas, ?_⟩
  let K := tsupport u
  have hKc : IsCompact K := hu_cs
  obtain ⟨Mu, hMu⟩ : ∃ M : ℝ≥0, ∀ x ∈ K, ‖u x‖ ≤ (M : ℝ) := by
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hu_cont.continuousOn
    exact ⟨⟨max M 0, le_max_right _ _⟩, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  obtain ⟨Mw, hMw⟩ : ∃ M : ℝ≥0, ∀ x ∈ K, w x ≤ (M : ℝ) := by
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hw_cont.mono hu_sub)
    exact ⟨⟨max M 0, le_max_right _ _⟩, fun x hx =>
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _))⟩
  have he_lt : eLpNorm u 2 (OMA.S_mo_59448.weightedMeasure Ω w) < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    simp only [ENNReal.toReal_ofNat]
    have hwd : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂(OMA.S_mo_59448.weightedMeasure Ω w) =
        ∫⁻ x in Ω, ENNReal.ofReal (w x) * ‖u x‖ₑ ^ (2 : ℝ) ∂volume :=
      lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp hw_meas)
        (hu_cont.enorm.measurable.pow_const _)
    rw [hwd]
    have hle : ∫⁻ x in Ω, ENNReal.ofReal (w x) * ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≤
        ∫⁻ _ in K, (Mw : ℝ≥0∞) * (Mu : ℝ≥0∞) ^ (2 : ℝ) ∂volume := by
      have hsub : ∫⁻ x in Ω, ENNReal.ofReal (w x) * ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≤
          ∫⁻ x in K, ENNReal.ofReal (w x) * ‖u x‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [← lintegral_indicator
          (hU.measurableSet |> fun _ => (isClosed_tsupport _).measurableSet)]
        calc _ ≤ ∫⁻ x, ENNReal.ofReal (w x) * ‖u x‖ₑ ^ (2 : ℝ) ∂volume :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ x, K.indicator (fun x => ENNReal.ofReal (w x) * ‖u x‖ₑ ^ (2 : ℝ)) x ∂volume := by
              congr 1; ext x
              by_cases hx : x ∈ K
              · simp [Set.indicator_of_mem hx]
              · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      refine hsub.trans (setLIntegral_mono' (isClosed_tsupport _).measurableSet fun x hx => ?_)
      refine mul_le_mul' ?_ ?_
      · exact (ENNReal.ofReal_le_ofReal (hMw x hx)).trans_eq ENNReal.ofReal_coe_nnreal
      · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (hMu x hx)).trans_eq ENNReal.ofReal_coe_nnreal
    refine (hle.trans_lt ?_).ne
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)) hKc.measure_lt_top
  exact he_lt

private lemma inner_toLp_weighted {Ω U : Set R2} (hΩ : IsOpen Ω) (_hU : IsOpen U) (_hUΩ : U ⊆ Ω)
    {w : R2 → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x ∈ Ω, 0 ≤ w x)
    {u : R2 → ℂ} (hu : MemLp u 2 (OMA.S_mo_59448.weightedMeasure Ω w))
    (_hu_sub : tsupport u ⊆ U) (f : Lp ℂ 2 (OMA.S_mo_59448.weightedMeasure Ω w)) :
    ⟪hu.toLp u, f⟫_ℂ =
      ∫ x in Ω, (f : R2 → ℂ) x * (conj (u x) * (w x : ℂ)) ∂volume := by
  rw [L2.inner_def]
  have hae : (fun x => ⟪(hu.toLp u : R2 → ℂ) x, (f : R2 → ℂ) x⟫_ℂ)
      =ᵐ[OMA.S_mo_59448.weightedMeasure Ω w]
      fun x => (f : R2 → ℂ) x * conj (u x) :=
    (hu.coeFn_toLp).mono fun x hx => by
      dsimp only; rw [hx, RCLike.inner_apply]
  rw [integral_congr_ae hae]
  have hwm : Measurable (fun x : R2 => ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw_meas
  let g : R2 → ℂ := fun x => (f : R2 → ℂ) x * conj (u x)
  change ∫ x, g x ∂((volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (w x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hwm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  rw [ENNReal.toReal_ofReal (hw_pos x hx), Complex.real_smul]
  ring

private lemma adjR_formula {U : Set R2} (hU : IsOpen U)
    {w : R2 → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) (hwpos : ∀ x ∈ U, 0 < w x)
    {f : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {x : R2} (hx : x ∈ U) :
    adjR w f x = lapR f x +
      2 * (pd 0 (fun y => Real.log (w y)) x * pd 0 f x +
        pd 1 (fun y => Real.log (w y)) x * pd 1 f x) +
      (lapR w x / w x) * f x := by
  have hwx : ContDiffAt ℝ (⊤ : ℕ∞) w x := hw.contDiffAt (hU.mem_nhds hx)
  have hfx : ContDiffAt ℝ (⊤ : ℕ∞) f x := hf.contDiffAt
  have hwnz : w x ≠ 0 := (hwpos x hx).ne'
  have hpd2 : ∀ i : Fin 2, pd i (pd i (fun y => w y * f y)) x =
      pd i (pd i w) x * f x + 2 * pd i w x * pd i f x + w x * pd i (pd i f) x := fun i => by
    have hev : pd i (fun y => w y * f y) =ᶠ[𝓝 x]
        fun y => pd i w y * f y + w y * pd i f y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact pd_mul_real i ((hw.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
        (hf.differentiable (by simp) y)
    rw [pd_congr_of_ev i hev]
    have hd_w : DifferentiableAt ℝ w x := hwx.differentiableAt (by simp)
    have hd_pw : DifferentiableAt ℝ (pd i w) x :=
      (contDiffAt_pd (n := (⊤ : ℕ∞)) i hwx).differentiableAt (by simp)
    have hd_f : DifferentiableAt ℝ f x := hfx.differentiableAt (by simp)
    have hd_pf : DifferentiableAt ℝ (pd i f) x :=
      (contDiffAt_pd (n := (⊤ : ℕ∞)) i hfx).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ (fun y => pd i w y * f y) x := hd_pw.mul hd_f
    have hd2 : DifferentiableAt ℝ (fun y => w y * pd i f y) x := hd_w.mul hd_pf
    rw [pd_add i hd1 hd2, pd_mul_real i hd_pw hd_f, pd_mul_real i hd_w hd_pf]
    ring
  unfold adjR lapR
  rw [hpd2 0, hpd2 1,
    pd_log_comp 0 (hwx.differentiableAt (by simp)) hwnz,
    pd_log_comp 1 (hwx.differentiableAt (by simp)) hwnz]
  field_simp [hwnz]
  ring

private lemma inner_toLp_real_pair {Ω U : Set R2} (hΩ : IsOpen Ω) (hUΩ : U ⊆ Ω)
    {w : R2 → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x ∈ Ω, 0 ≤ w x)
    {g h : R2 → ℝ}
    (hgM : MemLp (fun x => (g x : ℂ)) 2 (OMA.S_mo_59448.weightedMeasure Ω w))
    (hhM : MemLp (fun x => (h x : ℂ)) 2 (OMA.S_mo_59448.weightedMeasure Ω w))
    (hg_sub : tsupport g ⊆ U) :
    ⟪hgM.toLp (fun x => (g x : ℂ)), hhM.toLp (fun x => (h x : ℂ))⟫_ℂ =
      Complex.ofReal (∫ x : R2, g x * (w x * h x)) := by
  rw [L2.inner_def]
  have hae : (fun x => ⟪(hgM.toLp (fun x => (g x : ℂ)) : R2 → ℂ) x,
        (hhM.toLp (fun x => (h x : ℂ)) : R2 → ℂ) x⟫_ℂ)
      =ᵐ[OMA.S_mo_59448.weightedMeasure Ω w] fun x => ((g x * h x : ℝ) : ℂ) :=
    (hgM.coeFn_toLp.and hhM.coeFn_toLp).mono fun x ⟨h1, h2⟩ => by
      dsimp only; rw [h1, h2, RCLike.inner_apply]; simp [mul_comm]
  rw [integral_congr_ae hae]
  have hwm : Measurable (fun x : R2 => ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw_meas
  change ∫ x, ((g x * h x : ℝ) : ℂ)
      ∂((volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (w x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hwm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hs : ∫ x in Ω, (ENNReal.ofReal (w x)).toReal • ((g x * h x : ℝ) : ℂ) =
      ∫ x : R2, ((g x * (w x * h x) : ℝ) : ℂ) := by
    have hcompl : ∫ x in Ω, ((g x * (w x * h x) : ℝ) : ℂ) =
        ∫ x : R2, ((g x * (w x * h x) : ℝ) : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hUΩ (hg_sub hm))
        simp [this]
    rw [← hcompl]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    rw [ENNReal.toReal_ofReal (hw_nn x hx), Complex.real_smul]; push_cast; ring
  rw [hs]
  exact integral_complex_ofReal

private lemma adjoint_eigen_of_onb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*}
    (T : H →L[ℂ] H) (e : HilbertBasis ι ℂ H) (μ : ι → ℂ)
    (hT : ∀ k : ι, T (e k) = μ k • e k) (k : ι) :
    ContinuousLinearMap.adjoint T (e k) = conj (μ k) • e k := by
  apply e.repr.injective
  ext j
  rw [e.repr_apply_apply, e.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    hT j, inner_smul_left, inner_smul_right]
  by_cases hjk : j = k
  · subst hjk; simp [e.orthonormal.1 j]
  · simp [e.orthonormal.2 hjk]

private lemma inner_eq_of_hasONB {Ω U : Set R2} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) {w : R2 → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x ∈ Ω, 0 ≤ w x)
    (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U) (hw_pos : ∀ x ∈ U, 0 < w x)
    (honb : OMA.S_mo_59448.HasWeightedLaplacianONB.{u} Ω w)
    {u v : R2 → ℝ}
    (hu_cd : ContDiff ℝ (⊤ : ℕ∞) u) (hu_cs : HasCompactSupport u) (hu_sub : tsupport u ⊆ U)
    (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v) (hv_cs : HasCompactSupport v) (hv_sub : tsupport v ⊆ U) :
    ∫ x : R2, lapR u x * (w x * lapR v x) =
      ∫ x : R2, adjR w u x * (w x * adjR w v x) := by
  obtain ⟨T, ι, e, lam, hTinv, hTeig⟩ := honb
  have hTadj_eig : ∀ k : ι, ContinuousLinearMap.adjoint T (e k) = conj (lam k)⁻¹ • e k := fun k =>
    adjoint_eigen_of_onb T e (fun j => (lam j)⁻¹) (fun j => (hTeig j).2.1) k
  have mkMem : ∀ {g : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → tsupport g ⊆ U →
      MemLp (fun x => (g x : ℂ)) 2 (OMA.S_mo_59448.weightedMeasure Ω w) :=
    fun hg_cd hg_cs hg_sub => memLp_of_compact_in_open hw_meas hw_cd.continuousOn hU hUΩ
      (Complex.ofRealCLM.contDiff.comp hg_cd).continuous (hg_cs.comp_left Complex.ofReal_zero)
      ((tsupport_ofReal_subset _).trans hg_sub)
  have hwu_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x * u x) :=
    contDiff_mul_of_tsupport_subset hU hw_cd hu_cd hu_sub
  have hwv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x * v x) :=
    contDiff_mul_of_tsupport_subset hU hw_cd hv_cd hv_sub
  have hwu_sub : tsupport (fun x => w x * u x) ⊆ U := (tsupport_smul_right_subset w u).trans hu_sub
  have hwv_sub : tsupport (fun x => w x * v x) ⊆ U := (tsupport_smul_right_subset w v).trans hv_sub
  have hadj_u_cd : ContDiff ℝ (⊤ : ℕ∞) (adjR w u) :=
    contDiff_inv_mul_of_tsupport_subset hU hw_cd hw_pos (contDiff_lapR hwu_cd)
      ((tsupport_lapR_subset _).trans hwu_sub)
  have hadj_v_cd : ContDiff ℝ (⊤ : ℕ∞) (adjR w v) :=
    contDiff_inv_mul_of_tsupport_subset hU hw_cd hw_pos (contDiff_lapR hwv_cd)
      ((tsupport_lapR_subset _).trans hwv_sub)
  have hadj_u_cs : HasCompactSupport (adjR w u) :=
    hasCompactSupport_smul_right (fun x => (w x)⁻¹)
      (hasCompactSupport_lapR (hasCompactSupport_smul_right w hu_cs))
  have hadj_v_cs : HasCompactSupport (adjR w v) :=
    hasCompactSupport_smul_right (fun x => (w x)⁻¹)
      (hasCompactSupport_lapR (hasCompactSupport_smul_right w hv_cs))
  have hadj_u_sub : tsupport (adjR w u) ⊆ U :=
    (tsupport_smul_right_subset _ _).trans ((tsupport_lapR_subset _).trans hwu_sub)
  have hadj_v_sub : tsupport (adjR w v) ⊆ U :=
    (tsupport_smul_right_subset _ _).trans ((tsupport_lapR_subset _).trans hwv_sub)
  have hlu_sub : tsupport (lapR u) ⊆ U := (tsupport_lapR_subset u).trans hu_sub
  have hlv_sub : tsupport (lapR v) ⊆ U := (tsupport_lapR_subset v).trans hv_sub
  have huM := mkMem hu_cd hu_cs hu_sub
  have hvM := mkMem hv_cd hv_cs hv_sub
  have hluM := mkMem (contDiff_lapR hu_cd) (hasCompactSupport_lapR hu_cs) hlu_sub
  have hlvM := mkMem (contDiff_lapR hv_cd) (hasCompactSupport_lapR hv_cs) hlv_sub
  have hauM := mkMem hadj_u_cd hadj_u_cs hadj_u_sub
  have havM := mkMem hadj_v_cd hadj_v_cs hadj_v_sub
  have hcoeff_lap : ∀ {g : R2 → ℝ}
      (hgM : MemLp (fun x => (g x : ℂ)) 2 (OMA.S_mo_59448.weightedMeasure Ω w))
      (hlgM : MemLp (fun x => (lapR g x : ℂ)) 2 (OMA.S_mo_59448.weightedMeasure Ω w)),
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → tsupport g ⊆ U →
      ∀ k : ι, ⟪hlgM.toLp (fun x => (lapR g x : ℂ)), e k⟫_ℂ =
        conj (lam k) * ⟪hgM.toLp (fun x => (g x : ℂ)), e k⟫_ℂ := by
    intro g hgM hlgM hg_cd hg_cs hg_sub k
    have heq_f : OMA.S_mo_59448.laplacian (fun x => (g x : ℂ)) = fun x => (lapR g x : ℂ) :=
      funext (laplacian_ofReal hg_cd)
    have hlgM' : MemLp (OMA.S_mo_59448.laplacian (fun x => (g x : ℂ))) 2
        (OMA.S_mo_59448.weightedMeasure Ω w) := heq_f ▸ hlgM
    have hinv := hTinv (fun x => (g x : ℂ)) hgM hlgM'
      (Complex.ofRealCLM.contDiff.comp hg_cd) (hg_cs.comp_left Complex.ofReal_zero)
      ((tsupport_ofReal_subset g).trans (hg_sub.trans hUΩ))
    have htoLp : hlgM'.toLp (OMA.S_mo_59448.laplacian (fun x => (g x : ℂ))) =
        hlgM.toLp (fun x => (lapR g x : ℂ)) := by
      congr 1
    rw [htoLp] at hinv
    have h1 : ⟪hgM.toLp (fun x => (g x : ℂ)), e k⟫_ℂ =
        conj (lam k)⁻¹ * ⟪hlgM.toLp (fun x => (lapR g x : ℂ)), e k⟫_ℂ := by
      rw [← hinv, ← ContinuousLinearMap.adjoint_inner_right, hTadj_eig k, inner_smul_right]
    have hnz : conj (lam k) ≠ 0 := by simp [(hTeig k).1]
    rw [h1, map_inv₀]; field_simp [hnz]
  have hcoeff_adj : ∀ {g : R2 → ℝ}
      (hgM : MemLp (fun x => (g x : ℂ)) 2 (OMA.S_mo_59448.weightedMeasure Ω w))
      (hagM : MemLp (fun x => (adjR w g x : ℂ)) 2 (OMA.S_mo_59448.weightedMeasure Ω w)),
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → tsupport g ⊆ U →
      tsupport (adjR w g) ⊆ U →
      ∀ k : ι, ⟪hagM.toLp (fun x => (adjR w g x : ℂ)), e k⟫_ℂ =
        lam k * ⟪hgM.toLp (fun x => (g x : ℂ)), e k⟫_ℂ := by
    intro g hgM hagM hg_cd hg_cs hg_sub hag_sub k
    rw [inner_toLp_weighted hΩ hU hUΩ hw_meas hw_nn hagM
        ((tsupport_ofReal_subset _).trans hag_sub),
      inner_toLp_weighted hΩ hU hUΩ hw_meas hw_nn hgM
        ((tsupport_ofReal_subset _).trans hg_sub)]
    let φ : R2 → ℂ := fun x => ((w x * g x : ℝ) : ℂ)
    have hwg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x * g x) :=
      contDiff_mul_of_tsupport_subset hU hw_cd hg_cd hg_sub
    have hwg_sub : tsupport (fun x => w x * g x) ⊆ U :=
      (tsupport_smul_right_subset w g).trans hg_sub
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp hwg_cd
    have hφ_cs : HasCompactSupport φ :=
      (hasCompactSupport_smul_right w hg_cs).comp_left Complex.ofReal_zero
    have hφ_sub : tsupport φ ⊆ Ω := (tsupport_ofReal_subset _).trans (hwg_sub.trans hUΩ)
    have heig := (hTeig k).2.2 φ hφ_cd hφ_cs hφ_sub
    have hL : ∫ x in Ω, (e k : R2 → ℂ) x * (conj (adjR w g x : ℂ) * (w x : ℂ)) =
        ∫ x in Ω, (e k : R2 → ℂ) x * OMA.S_mo_59448.laplacian φ x := by
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
      rw [Complex.conj_ofReal, laplacian_ofReal hwg_cd x]
      by_cases hxU : x ∈ U
      · unfold adjR
        have hwnz : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw_pos x hxU).ne'
        simp only [Complex.ofReal_mul, Complex.ofReal_inv]; field_simp [hwnz]
      · have h1 : adjR w g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxU (hag_sub h)
        have h2 : lapR (fun y => w y * g y) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hxU ((tsupport_lapR_subset _).trans hwg_sub h)
        simp [h1, h2]
    have hR : ∫ x in Ω, (e k : R2 → ℂ) x * (conj (g x : ℂ) * (w x : ℂ)) =
        ∫ x in Ω, (e k : R2 → ℂ) x * φ x := by
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
      simp [φ, mul_comm]
    rw [hL, hR, heig]
  have hparse_eq : ⟪hluM.toLp (fun x => (lapR u x : ℂ)),
        hlvM.toLp (fun x => (lapR v x : ℂ))⟫_ℂ =
      ⟪hauM.toLp (fun x => (adjR w u x : ℂ)),
        havM.toLp (fun x => (adjR w v x : ℂ))⟫_ℂ := by
    have hs1 := e.hasSum_inner_mul_inner
      (hluM.toLp (fun x => (lapR u x : ℂ))) (hlvM.toLp (fun x => (lapR v x : ℂ)))
    have hs2 := e.hasSum_inner_mul_inner
      (hauM.toLp (fun x => (adjR w u x : ℂ))) (havM.toLp (fun x => (adjR w v x : ℂ)))
    have hterm : ∀ k : ι,
        ⟪hluM.toLp _, e k⟫_ℂ * ⟪e k, hlvM.toLp _⟫_ℂ =
          ⟪hauM.toLp _, e k⟫_ℂ * ⟪e k, havM.toLp _⟫_ℂ := fun k => by
      have hu1 := hcoeff_lap huM hluM hu_cd hu_cs hu_sub k
      have hv1 := congrArg conj (hcoeff_lap hvM hlvM hv_cd hv_cs hv_sub k)
      have hu2 := hcoeff_adj huM hauM hu_cd hu_cs hu_sub hadj_u_sub k
      have hv2 := congrArg conj (hcoeff_adj hvM havM hv_cd hv_cs hv_sub hadj_v_sub k)
      simp only [inner_conj_symm, map_mul, Complex.conj_conj] at hv1 hv2
      rw [hu1, hv1, hu2, hv2]; ring
    exact hs1.unique (by simpa only [hterm] using hs2)
  rw [inner_toLp_real_pair hΩ hUΩ hw_meas hw_nn hluM hlvM hlu_sub,
    inner_toLp_real_pair hΩ hUΩ hw_meas hw_nn hauM havM hadj_u_sub] at hparse_eq
  exact Complex.ofReal_injective hparse_eq

private lemma contDiffAt_eventually_diffAt {f : R2 → ℝ} {x : R2}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
  filter_upwards [h1.eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

private lemma lapR_prod_at {f g : R2 → ℝ} {x₀ : R2}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x₀) :
    lapR (fun y => f y * g y) x₀ =
      lapR f x₀ * g x₀ + 2 * (pd 0 f x₀ * pd 0 g x₀ + pd 1 f x₀ * pd 1 g x₀) +
        f x₀ * lapR g x₀ := by
  have hterm : ∀ i : Fin 2, pd i (pd i (fun y => f y * g y)) x₀ =
      pd i (pd i f) x₀ * g x₀ + 2 * pd i f x₀ * pd i g x₀ + f x₀ * pd i (pd i g) x₀ := fun i => by
    have hev : pd i (fun y => f y * g y) =ᶠ[𝓝 x₀] fun y => pd i f y * g y + f y * pd i g y := by
      filter_upwards [contDiffAt_eventually_diffAt hf,
        contDiffAt_eventually_diffAt hg] with y hfy hgy
      exact pd_mul_real i hfy hgy
    have hfd : DifferentiableAt ℝ f x₀ := hf.differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ g x₀ := hg.differentiableAt (by simp)
    have hpfd : DifferentiableAt ℝ (pd i f) x₀ :=
      (contDiffAt_pd (n := (⊤ : ℕ∞)) i hf).differentiableAt (by simp)
    have hpgd : DifferentiableAt ℝ (pd i g) x₀ :=
      (contDiffAt_pd (n := (⊤ : ℕ∞)) i hg).differentiableAt (by simp)
    have h1 : DifferentiableAt ℝ (fun y => pd i f y * g y) x₀ := hpfd.mul hgd
    have h2 : DifferentiableAt ℝ (fun y => f y * pd i g y) x₀ := hfd.mul hpgd
    rw [pd_congr_of_ev i hev, pd_add i h1 h2, pd_mul_real i hpfd hgd, pd_mul_real i hfd hpgd]
    ring
  unfold lapR; rw [hterm 0, hterm 1]; ring

private lemma lapR_add_at {f g : R2 → ℝ} {x₀ : R2}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x₀) :
    lapR (fun y => f y + g y) x₀ = lapR f x₀ + lapR g x₀ := by
  have hterm : ∀ i : Fin 2, pd i (pd i (fun y => f y + g y)) x₀ =
      pd i (pd i f) x₀ + pd i (pd i g) x₀ := fun i => by
    have hev : pd i (fun y => f y + g y) =ᶠ[𝓝 x₀] fun y => pd i f y + pd i g y := by
      filter_upwards [contDiffAt_eventually_diffAt hf,
        contDiffAt_eventually_diffAt hg] with y hfy hgy
      exact pd_add i hfy hgy
    rw [pd_congr_of_ev i hev,
      pd_add i ((contDiffAt_pd (n := (⊤ : ℕ∞)) i hf).differentiableAt (by simp))
        ((contDiffAt_pd (n := (⊤ : ℕ∞)) i hg).differentiableAt (by simp))]
  unfold lapR; rw [hterm 0, hterm 1]; ring

private lemma lapR_cmul_at {f : R2 → ℝ} {x₀ : R2} (a : ℝ)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) :
    lapR (fun y => a * f y) x₀ = a * lapR f x₀ := by
  have hterm : ∀ i : Fin 2, pd i (pd i (fun y => a * f y)) x₀ = a * pd i (pd i f) x₀ := fun i => by
    have hev : pd i (fun y => a * f y) =ᶠ[𝓝 x₀] fun y => a * pd i f y := by
      filter_upwards [contDiffAt_eventually_diffAt hf] with y hfy
      exact pd_const_mul i a hfy
    rw [pd_congr_of_ev i hev,
      pd_const_mul i a ((contDiffAt_pd (n := (⊤ : ℕ∞)) i hf).differentiableAt (by simp))]
  unfold lapR; rw [hterm 0, hterm 1]; ring

private lemma commutator_eq_zero_of_hasONB {Ω U : Set R2} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) {w : R2 → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x ∈ Ω, 0 ≤ w x)
    (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U) (hw_pos : ∀ x ∈ U, 0 < w x)
    (honb : OMA.S_mo_59448.HasWeightedLaplacianONB.{u} Ω w) :
    ∀ x ∈ U, ∀ i j : Fin 2, pd i (pd j (fun y => Real.log (w y))) x = 0 := by
  have hinner_eq : ∀ u v : R2 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ U →
      ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ U →
      ∫ x : R2, lapR u x * (w x * lapR v x) =
        ∫ x : R2, adjR w u x * (w x * adjR w v x) :=
    fun _ _ hu_cd hu_cs hu_sub hv_cd hv_cs hv_sub =>
      inner_eq_of_hasONB hΩ hU hUΩ hw_meas hw_nn hw_cd hw_pos honb
        hu_cd hu_cs hu_sub hv_cd hv_cs hv_sub
  -- Integrate by parts to get pointwise commutator [lapR, adjR w] v = 0 on U
  have hcomm : ∀ v : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ U →
      ∀ x ∈ U, lapR (adjR w v) x - adjR w (lapR v) x = 0 := by
    intro v hv_cd hv_cs hv_sub
    have hwv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x * v x) :=
      contDiff_mul_of_tsupport_subset hU hw_cd hv_cd hv_sub
    have hwv_sub : tsupport (fun x => w x * v x) ⊆ U :=
      (tsupport_smul_right_subset w v).trans hv_sub
    have hlv_sub : tsupport (lapR v) ⊆ U :=
      (tsupport_add _ _).trans (Set.union_subset
        ((tsupport_pd_subset 0 _).trans ((tsupport_pd_subset 0 _).trans hv_sub))
        ((tsupport_pd_subset 1 _).trans ((tsupport_pd_subset 1 _).trans hv_sub)))
    have hadj_v_sub : tsupport (adjR w v) ⊆ U :=
      (tsupport_smul_right_subset _ _).trans ((tsupport_add _ _).trans (Set.union_subset
        ((tsupport_pd_subset 0 _).trans ((tsupport_pd_subset 0 _).trans hwv_sub))
        ((tsupport_pd_subset 1 _).trans ((tsupport_pd_subset 1 _).trans hwv_sub))))
    have hadj_v_cd : ContDiff ℝ (⊤ : ℕ∞) (adjR w v) :=
      contDiff_inv_mul_of_tsupport_subset hU hw_cd hw_pos (contDiff_lapR hwv_cd)
        ((tsupport_add _ _).trans (Set.union_subset
          ((tsupport_pd_subset 0 _).trans ((tsupport_pd_subset 0 _).trans hwv_sub))
          ((tsupport_pd_subset 1 _).trans ((tsupport_pd_subset 1 _).trans hwv_sub))))
    have hw_lv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x * lapR v x) :=
      contDiff_mul_of_tsupport_subset hU hw_cd (contDiff_lapR hv_cd) hlv_sub
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => w x * (lapR (adjR w v) x - adjR w (lapR v) x)) U := by
      refine hw_cd.mul ((contDiff_lapR hadj_v_cd).contDiffOn.sub ?_)
      exact (hw_cd.inv fun x hx => (hw_pos x hx).ne').mul (contDiff_lapR hw_lv_cd).contDiffOn
    have hvan : ∀ x ∈ U, w x * (lapR (adjR w v) x - adjR w (lapR v) x) = 0 := by
      refine eq_zero_of_forall_bump_integral_zero hU hF_cd.continuousOn
        fun u hu_cd hu_cs hu_sub => ?_
      have heq := hinner_eq u v hu_cd hu_cs hu_sub hv_cd hv_cs hv_sub
      have hwu_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x * u x) :=
        contDiff_mul_of_tsupport_subset hU hw_cd hu_cd hu_sub
      have hwu_cs : HasCompactSupport (fun x => w x * u x) := hasCompactSupport_smul_right w hu_cs
      have h1 : ∫ x : R2, lapR u x * (w x * lapR v x) =
          ∫ x : R2, u x * (w x * adjR w (lapR v) x) := by
        apply Complex.ofReal_injective
        rw [← integral_complex_ofReal, ← integral_complex_ofReal]
        have hibp := ibp_laplacian (f := fun x => (u x : ℂ))
          (g := fun x => ((w x * lapR v x : ℝ) : ℂ))
          (Complex.ofRealCLM.contDiff.comp hu_cd) (Complex.ofRealCLM.contDiff.comp hw_lv_cd)
          (hu_cs.comp_left Complex.ofReal_zero)
        refine Eq.trans ?_ (hibp.symm.trans ?_)
        · congr 1; ext x; rw [laplacian_ofReal hu_cd x]; push_cast; ring
        · congr 1; ext x
          rw [laplacian_ofReal hw_lv_cd x]
          by_cases hxU : x ∈ U
          · unfold adjR; have hwnz : w x ≠ 0 := (hw_pos x hxU).ne'
            push_cast; field_simp [Complex.ofReal_ne_zero.2 hwnz]
          · have : u x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxU (hu_sub h)
            simp [this]
      have h2 : ∫ x : R2, adjR w u x * (w x * adjR w v x) =
          ∫ x : R2, u x * (w x * lapR (adjR w v) x) := by
        apply Complex.ofReal_injective
        rw [← integral_complex_ofReal, ← integral_complex_ofReal]
        have hibp := ibp_laplacian (f := fun x => ((w x * u x : ℝ) : ℂ))
          (g := fun x => (adjR w v x : ℂ))
          (Complex.ofRealCLM.contDiff.comp hwu_cd) (Complex.ofRealCLM.contDiff.comp hadj_v_cd)
          (hwu_cs.comp_left Complex.ofReal_zero)
        refine Eq.trans ?_ (hibp.symm.trans ?_)
        · congr 1; ext x
          rw [laplacian_ofReal hwu_cd x]
          by_cases hxU : x ∈ U
          · unfold adjR; have hwnz : w x ≠ 0 := (hw_pos x hxU).ne'
            push_cast; field_simp [Complex.ofReal_ne_zero.2 hwnz]
          · have h2u : adjR w v x = 0 :=
              image_eq_zero_of_notMem_tsupport fun h => hxU (hadj_v_sub h)
            simp [h2u]
        · congr 1; ext x; rw [laplacian_ofReal hadj_v_cd x]; push_cast; ring
      have hint1 : Integrable (fun x : R2 => u x * (w x * lapR (adjR w v) x)) volume :=
        (hu_cd.continuous.mul (contDiff_mul_of_tsupport_subset hU hw_cd (contDiff_lapR hadj_v_cd)
          ((tsupport_add _ _).trans (Set.union_subset
            ((tsupport_pd_subset 0 _).trans ((tsupport_pd_subset 0 _).trans hadj_v_sub))
            ((tsupport_pd_subset 1 _).trans
              ((tsupport_pd_subset 1 _).trans hadj_v_sub))))).continuous)
          |>.integrable_of_hasCompactSupport hu_cs.mul_right
      have hint2 : Integrable (fun x : R2 => u x * (w x * adjR w (lapR v) x)) volume := by
        have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x * adjR w (lapR v) x) := by
          have heq_fn : (fun x => w x * adjR w (lapR v) x) = lapR (fun y => w y * lapR v y) := by
            ext x
            by_cases hxU : x ∈ U
            · unfold adjR; have hwnz : w x ≠ 0 := (hw_pos x hxU).ne'; field_simp [hwnz]
            · have h2v : lapR (fun y => w y * lapR v y) x = 0 :=
                image_eq_zero_of_notMem_tsupport fun h =>
                  hxU ((tsupport_lapR_subset _).trans
                    ((tsupport_smul_right_subset w _).trans hlv_sub) h)
              unfold adjR; simp [h2v]
          rw [heq_fn]
          exact contDiff_lapR hw_lv_cd
        exact (hu_cd.continuous.mul hcd.continuous).integrable_of_hasCompactSupport hu_cs.mul_right
      have hsub_eq : (fun x => u x * (w x * (lapR (adjR w v) x - adjR w (lapR v) x))) =
          fun x => u x * (w x * lapR (adjR w v) x) - u x * (w x * adjR w (lapR v) x) := by
        ext x; ring
      rw [hsub_eq, integral_sub hint1 hint2, ← h1, ← h2, heq, sub_self]
    intro x hx
    exact (mul_eq_zero.1 (hvan x hx)).resolve_left (hw_pos x hx).ne'
  -- Test [lapR, adjR w] v = 0 against local quadratic jets at each x₀ ∈ U
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_sub, _, hχ_one⟩ := exists_bump_R2 x₀ hρ
  let b : Fin 2 → R2 → ℝ := fun i y => pd i (fun z => Real.log (w z)) y
  let c : R2 → ℝ := fun y => lapR w y / w y
  have hlog_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.log (w z)) U :=
    hw_cd.log fun y hy => (hw_pos y hy).ne'
  have hb_cd : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (b i) U := fun i => contDiffOn_pd hU i hlog_cd
  have hc_cd : ContDiffOn ℝ (⊤ : ℕ∞) c U :=
    ((contDiffOn_pd hU 0 (contDiffOn_pd hU 0 hw_cd)).add
      (contDiffOn_pd hU 1 (contDiffOn_pd hU 1 hw_cd))).div hw_cd fun y hy => (hw_pos y hy).ne'
  have hjet : ∀ (p : R2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) p →
      p x₀ = 0 → pd 0 p x₀ = 0 → pd 1 p x₀ = 0 →
      pd 0 (b 0) x₀ * pd 0 (pd 0 p) x₀ + pd 1 (b 0) x₀ * pd 1 (pd 0 p) x₀ +
        pd 0 (b 1) x₀ * pd 0 (pd 1 p) x₀ + pd 1 (b 1) x₀ * pd 1 (pd 1 p) x₀ = 0 := by
    intro p hp_cd hp0 hpx0 hpy0
    let v : R2 → ℝ := fun y => χ y * p y
    have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := hχ_cd.mul hp_cd
    have hv_cs : HasCompactSupport v := hχ_cs.mul_right
    have hv_sub : tsupport v ⊆ U :=
      (closure_minimal (fun y hy => subset_tsupport χ fun h => by simp [v, h] at hy)
        (isClosed_tsupport _)).trans (hχ_sub.trans hball)
    have hvp : v =ᶠ[𝓝 x₀] p := hχ_one.mono fun y hy => by simp [v, hy]
    have hcm := hcomm v hv_cd hv_cs hv_sub x₀ hx₀
    have hadj_ev : adjR w v =ᶠ[𝓝 x₀]
        fun y => lapR p y + 2 * (b 0 y * pd 0 p y + b 1 y * pd 1 p y) + c y * p y := by
      filter_upwards [hU.mem_nhds hx₀, hvp, pd_congr_ev 0 hvp, pd_congr_ev 1 hvp,
        pd_congr_ev 0 (pd_congr_ev 0 hvp),
        pd_congr_ev 1 (pd_congr_ev 1 hvp)] with y hy h0 h1 h2 h3 h4
      rw [adjR_formula hU hw_cd hw_pos hv_cd hy]
      dsimp only [b, c]
      rw [h0, h1, h2]
      simp only [lapR, h3, h4]
    have hlap_ev : adjR w (lapR v) x₀ =
        lapR (lapR p) x₀ +
          2 * (b 0 x₀ * pd 0 (lapR p) x₀ + b 1 x₀ * pd 1 (lapR p) x₀) +
          c x₀ * lapR p x₀ := by
      rw [adjR_formula hU hw_cd hw_pos (contDiff_lapR hv_cd) hx₀]
      have hl_ev : lapR v =ᶠ[𝓝 x₀] lapR p :=
        (pd_congr_ev 0 (pd_congr_ev 0 hvp)).add (pd_congr_ev 1 (pd_congr_ev 1 hvp))
      have h0 := hl_ev.eq_of_nhds
      have h1 := pd_congr_of_ev 0 hl_ev
      have h2 := pd_congr_of_ev 1 hl_ev
      have h3 := pd_congr_of_ev 0 (pd_congr_ev 0 hl_ev)
      have h4 := pd_congr_of_ev 1 (pd_congr_ev 1 hl_ev)
      dsimp only [b, c]
      rw [h0, h1, h2]
      simp only [lapR, h3, h4]
    have hL1 : lapR (adjR w v) x₀ =
        lapR (fun y => lapR p y + 2 * (b 0 y * pd 0 p y + b 1 y * pd 1 p y) + c y * p y) x₀ := by
      change pd 0 (pd 0 (adjR w v)) x₀ + pd 1 (pd 1 (adjR w v)) x₀ =
        pd 0 (pd 0 _) x₀ + pd 1 (pd 1 _) x₀
      rw [pd_congr_of_ev 0 (pd_congr_ev 0 hadj_ev), pd_congr_of_ev 1 (pd_congr_ev 1 hadj_ev)]
    have hlp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (lapR p) x₀ := (contDiff_lapR hp_cd).contDiffAt
    have hb0 : ContDiffAt ℝ (⊤ : ℕ∞) (b 0) x₀ := (hb_cd 0).contDiffAt (hU.mem_nhds hx₀)
    have hb1 : ContDiffAt ℝ (⊤ : ℕ∞) (b 1) x₀ := (hb_cd 1).contDiffAt (hU.mem_nhds hx₀)
    have hcp : ContDiffAt ℝ (⊤ : ℕ∞) c x₀ := hc_cd.contDiffAt (hU.mem_nhds hx₀)
    have hp0_cd : ContDiffAt ℝ (⊤ : ℕ∞) (pd 0 p) x₀ := (contDiff_pd 0 hp_cd).contDiffAt
    have hp1_cd : ContDiffAt ℝ (⊤ : ℕ∞) (pd 1 p) x₀ := (contDiff_pd 1 hp_cd).contDiffAt
    have hterm0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => b 0 y * pd 0 p y) x₀ := hb0.mul hp0_cd
    have hterm1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => b 1 y * pd 1 p y) x₀ := hb1.mul hp1_cd
    have hsum01 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => b 0 y * pd 0 p y + b 1 y * pd 1 p y) x₀ :=
      hterm0.add hterm1
    have h2sum : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => 2 * (b 0 y * pd 0 p y + b 1 y * pd 1 p y)) x₀ := contDiffAt_const.mul hsum01
    have hfirst : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => lapR p y + 2 * (b 0 y * pd 0 p y + b 1 y * pd 1 p y)) x₀ := hlp_cd.add h2sum
    have hlast : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => c y * p y) x₀ := hcp.mul hp_cd.contDiffAt
    rw [lapR_add_at hfirst hlast, lapR_add_at hlp_cd h2sum, lapR_cmul_at 2 hsum01,
      lapR_add_at hterm0 hterm1, lapR_prod_at hb0 hp0_cd, lapR_prod_at hb1 hp1_cd,
      lapR_prod_at hcp hp_cd.contDiffAt] at hL1
    have hcomm_p : ∀ i : Fin 2, lapR (pd i p) x₀ = pd i (lapR p) x₀ := fun i => by
      have hterm : ∀ m : Fin 2, pd m (pd m (pd i p)) x₀ = pd i (pd m (pd m p)) x₀ := fun m => by
        have hev : pd m (pd i p) =ᶠ[𝓝 x₀] pd i (pd m p) :=
          Filter.Eventually.of_forall fun y =>
            pd_comm m i (hp_cd.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
        rw [pd_congr_of_ev m hev,
          pd_comm m i ((contDiff_pd m hp_cd).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
      unfold lapR
      rw [pd_add i ((contDiff_pd 0 (contDiff_pd 0 hp_cd)).differentiable (by simp) x₀)
        ((contDiff_pd 1 (contDiff_pd 1 hp_cd)).differentiable (by simp) x₀), hterm 0, hterm 1]
    rw [hL1, hlap_ev, hp0, hpx0, hpy0, hcomm_p 0, hcomm_p 1] at hcm
    linarith
  -- Compute pd of p_{ij}(y) = (y i - x₀ i) * (y j - x₀ j)
  have hlin : ∀ (a : Fin 2), ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => y a - x₀ a) := fun a =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) a).contDiff.sub contDiff_const
  have hpd_lin : ∀ (m a : Fin 2) (y : R2),
      pd m (fun z : R2 => z a - x₀ a) y = if a = m then 1 else 0 := fun m a y => by
    rw [pd_sub m (diffAt_coord a y) (differentiableAt_const _), pd_coord, pd_const, sub_zero]
  have hquad_pd : ∀ (a b' m : Fin 2) (y : R2),
      pd m (fun z : R2 => (z a - x₀ a) * (z b' - x₀ b')) y =
        (if a = m then 1 else 0) * (y b' - x₀ b') +
          (y a - x₀ a) * (if b' = m then 1 else 0) := fun a b' m y => by
    rw [pd_mul_real m ((hlin a).differentiable (by simp) y) ((hlin b').differentiable (by simp) y),
      hpd_lin, hpd_lin]
  have hquad_pd2 : ∀ (a b' n m : Fin 2),
      pd n (pd m (fun z : R2 => (z a - x₀ a) * (z b' - x₀ b'))) x₀ =
        (if a = m then 1 else 0) * (if b' = n then 1 else 0) +
          (if a = n then 1 else 0) * (if b' = m then 1 else 0) := fun a b' n m => by
    have heq : pd m (fun z : R2 => (z a - x₀ a) * (z b' - x₀ b')) =
        fun y => (if a = m then 1 else 0) * (y b' - x₀ b') +
          (if b' = m then 1 else 0) * (y a - x₀ a) := by
      ext y; rw [hquad_pd]; ring
    have ha_d : DifferentiableAt ℝ (fun y : R2 => y a - x₀ a) x₀ :=
      (hlin a).differentiable (by simp) x₀
    have hb_d : DifferentiableAt ℝ (fun y : R2 => y b' - x₀ b') x₀ :=
      (hlin b').differentiable (by simp) x₀
    have ht1 : DifferentiableAt ℝ
        (fun y : R2 => (if a = m then (1 : ℝ) else 0) * (y b' - x₀ b')) x₀ :=
      (differentiableAt_const _).mul hb_d
    have ht2 : DifferentiableAt ℝ
        (fun y : R2 => (if b' = m then (1 : ℝ) else 0) * (y a - x₀ a)) x₀ :=
      (differentiableAt_const _).mul ha_d
    rw [heq, pd_add n ht1 ht2, pd_const_mul n _ hb_d, pd_const_mul n _ ha_d,
      hpd_lin, hpd_lin]
    ring
  have hsym_b : pd 1 (b 0) x₀ = pd 0 (b 1) x₀ :=
    pd_comm 1 0 ((hlog_cd.contDiffAt (hU.mem_nhds hx₀)).of_le (WithTop.coe_le_coe.2 le_top))
  have h00 : pd 0 (b 0) x₀ = 0 := by
    have h := hjet (fun y => (y 0 - x₀ 0) * (y 0 - x₀ 0)) ((hlin 0).mul (hlin 0))
      (by simp) (by rw [hquad_pd]; simp) (by rw [hquad_pd]; simp)
    simp only [hquad_pd2] at h; norm_num at h; linarith
  have h11 : pd 1 (b 1) x₀ = 0 := by
    have h := hjet (fun y => (y 1 - x₀ 1) * (y 1 - x₀ 1)) ((hlin 1).mul (hlin 1))
      (by simp) (by rw [hquad_pd]; simp) (by rw [hquad_pd]; simp)
    simp only [hquad_pd2] at h; norm_num at h; linarith
  have h01 : pd 0 (b 1) x₀ = 0 := by
    have h := hjet (fun y => (y 0 - x₀ 0) * (y 1 - x₀ 1)) ((hlin 0).mul (hlin 1))
      (by simp) (by rw [hquad_pd]; simp) (by rw [hquad_pd]; simp)
    simp only [hquad_pd2] at h; norm_num at h; linarith [hsym_b]
  intro i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact hsym_b.trans h01
  · exact h11

-- Real eigenvalue version: ∇w = 0 directly on U
private lemma sym_eq_of_hasRealONB {Ω U : Set R2} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) {w : R2 → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x ∈ Ω, 0 ≤ w x)
    (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U) (hw_pos : ∀ x ∈ U, 0 < w x)
    (honb : OMA.S_mo_59448.HasRealWeightedLaplacianONB.{u} Ω w)
    {u v : R2 → ℝ}
    (hu_cd : ContDiff ℝ (⊤ : ℕ∞) u) (hu_cs : HasCompactSupport u) (hu_sub : tsupport u ⊆ U)
    (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v) (hv_cs : HasCompactSupport v) (hv_sub : tsupport v ⊆ U) :
    ∫ x : R2, lapR u x * (w x * v x) = ∫ x : R2, adjR w u x * (w x * v x) := by
  obtain ⟨T, ι, e, lam, hTinv, hTeig⟩ := honb
  have hTadj_eig : ∀ k : ι,
      ContinuousLinearMap.adjoint T (e k) = ((lam k : ℂ)⁻¹) • e k := fun k => by
    have h := adjoint_eigen_of_onb T e (fun j => (lam j : ℂ)⁻¹) (fun j => (hTeig j).2.1) k
    simpa [map_inv₀, Complex.conj_ofReal] using h
  have mkMem : ∀ {g : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → tsupport g ⊆ U →
      MemLp (fun x => (g x : ℂ)) 2 (OMA.S_mo_59448.weightedMeasure Ω w) :=
    fun hg_cd hg_cs hg_sub => memLp_of_compact_in_open hw_meas hw_cd.continuousOn hU hUΩ
      (Complex.ofRealCLM.contDiff.comp hg_cd).continuous (hg_cs.comp_left Complex.ofReal_zero)
      ((tsupport_ofReal_subset _).trans hg_sub)
  have hwu_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => w x * u x) :=
    contDiff_mul_of_tsupport_subset hU hw_cd hu_cd hu_sub
  have hwu_sub : tsupport (fun x => w x * u x) ⊆ U := (tsupport_smul_right_subset w u).trans hu_sub
  have hadj_u_cd : ContDiff ℝ (⊤ : ℕ∞) (adjR w u) :=
    contDiff_inv_mul_of_tsupport_subset hU hw_cd hw_pos (contDiff_lapR hwu_cd)
      ((tsupport_lapR_subset _).trans hwu_sub)
  have hadj_u_cs : HasCompactSupport (adjR w u) :=
    hasCompactSupport_smul_right (fun x => (w x)⁻¹)
      (hasCompactSupport_lapR (hasCompactSupport_smul_right w hu_cs))
  have hadj_u_sub : tsupport (adjR w u) ⊆ U :=
    (tsupport_smul_right_subset _ _).trans ((tsupport_lapR_subset _).trans hwu_sub)
  have hlu_sub : tsupport (lapR u) ⊆ U := (tsupport_lapR_subset u).trans hu_sub
  have huM := mkMem hu_cd hu_cs hu_sub
  have hvM := mkMem hv_cd hv_cs hv_sub
  have hluM := mkMem (contDiff_lapR hu_cd) (hasCompactSupport_lapR hu_cs) hlu_sub
  have hauM := mkMem hadj_u_cd hadj_u_cs hadj_u_sub
  have hsame : hluM.toLp (fun x => (lapR u x : ℂ)) =
      hauM.toLp (fun x => (adjR w u x : ℂ)) := by
    apply e.repr.injective
    ext k
    rw [e.repr_apply_apply, e.repr_apply_apply]
    apply (starRingEnd ℂ).injective
    rw [inner_conj_symm, inner_conj_symm]
    have h1 : ⟪hluM.toLp (fun x => (lapR u x : ℂ)), e k⟫_ℂ =
        (lam k : ℂ) * ⟪huM.toLp (fun x => (u x : ℂ)), e k⟫_ℂ := by
      have heq_f : OMA.S_mo_59448.laplacian (fun x => (u x : ℂ)) = fun x => (lapR u x : ℂ) :=
        funext (laplacian_ofReal hu_cd)
      have hluM' : MemLp (OMA.S_mo_59448.laplacian (fun x => (u x : ℂ))) 2
          (OMA.S_mo_59448.weightedMeasure Ω w) := heq_f ▸ hluM
      have hinv := hTinv (fun x => (u x : ℂ)) huM hluM'
        (Complex.ofRealCLM.contDiff.comp hu_cd) (hu_cs.comp_left Complex.ofReal_zero)
        ((tsupport_ofReal_subset u).trans (hu_sub.trans hUΩ))
      have htoLp : hluM'.toLp (OMA.S_mo_59448.laplacian (fun x => (u x : ℂ))) =
          hluM.toLp (fun x => (lapR u x : ℂ)) := by congr 1
      rw [htoLp] at hinv
      have ha : ⟪huM.toLp (fun x => (u x : ℂ)), e k⟫_ℂ =
          ((lam k : ℂ)⁻¹) * ⟪hluM.toLp (fun x => (lapR u x : ℂ)), e k⟫_ℂ := by
        rw [← hinv, ← ContinuousLinearMap.adjoint_inner_right, hTadj_eig k, inner_smul_right]
      have hnz : (lam k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hTeig k).1
      rw [ha]; field_simp [hnz]
    have h2 : ⟪hauM.toLp (fun x => (adjR w u x : ℂ)), e k⟫_ℂ =
        (lam k : ℂ) * ⟪huM.toLp (fun x => (u x : ℂ)), e k⟫_ℂ := by
      rw [inner_toLp_weighted hΩ hU hUΩ hw_meas hw_nn hauM
          ((tsupport_ofReal_subset _).trans hadj_u_sub),
        inner_toLp_weighted hΩ hU hUΩ hw_meas hw_nn huM
          ((tsupport_ofReal_subset _).trans hu_sub)]
      let φ : R2 → ℂ := fun x => ((w x * u x : ℝ) : ℂ)
      have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp hwu_cd
      have hφ_cs : HasCompactSupport φ :=
        (hasCompactSupport_smul_right w hu_cs).comp_left Complex.ofReal_zero
      have hφ_sub : tsupport φ ⊆ Ω := (tsupport_ofReal_subset _).trans (hwu_sub.trans hUΩ)
      have heig := (hTeig k).2.2 φ hφ_cd hφ_cs hφ_sub
      have hL : ∫ x in Ω, (e k : R2 → ℂ) x * (conj (adjR w u x : ℂ) * (w x : ℂ)) =
          ∫ x in Ω, (e k : R2 → ℂ) x * OMA.S_mo_59448.laplacian φ x := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
        rw [Complex.conj_ofReal, laplacian_ofReal hwu_cd x]
        by_cases hxU : x ∈ U
        · unfold adjR
          have hwnz : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw_pos x hxU).ne'
          simp only [Complex.ofReal_mul, Complex.ofReal_inv]; field_simp [hwnz]
        · have h1u : adjR w u x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxU (hadj_u_sub h)
          have h2u : lapR (fun y => w y * u y) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => hxU ((tsupport_lapR_subset _).trans hwu_sub h)
          simp [h1u, h2u]
      have hR : ∫ x in Ω, (e k : R2 → ℂ) x * (conj (u x : ℂ) * (w x : ℂ)) =
          ∫ x in Ω, (e k : R2 → ℂ) x * φ x := by
        refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
        simp [φ, mul_comm]
      rw [hL, hR, heig]
    rw [h1, h2]
  have hi := congrArg (fun z => ⟪z, hvM.toLp (fun x => (v x : ℂ))⟫_ℂ) hsame
  rw [inner_toLp_real_pair hΩ hUΩ hw_meas hw_nn hluM hvM hlu_sub,
    inner_toLp_real_pair hΩ hUΩ hw_meas hw_nn hauM hvM hadj_u_sub] at hi
  exact Complex.ofReal_injective hi

private lemma grad_eq_zero_of_hasRealONB {Ω U : Set R2} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hUΩ : U ⊆ Ω) {w : R2 → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x ∈ Ω, 0 ≤ w x)
    (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U) (hw_pos : ∀ x ∈ U, 0 < w x)
    (honb : OMA.S_mo_59448.HasRealWeightedLaplacianONB.{u} Ω w) :
    ∀ x ∈ U, ∀ i : Fin 2, pd i w x = 0 := by
  have hsym_eq : ∀ u v : R2 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ U →
      ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ U →
      ∫ x : R2, lapR u x * (w x * v x) = ∫ x : R2, adjR w u x * (w x * v x) :=
    fun _ _ hu_cd hu_cs hu_sub hv_cd hv_cs hv_sub =>
      sym_eq_of_hasRealONB hΩ hU hUΩ hw_meas hw_nn hw_cd hw_pos honb
        hu_cd hu_cs hu_sub hv_cd hv_cs hv_sub
  intro x₀ hx₀ i
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_sub, _, hχ_one⟩ := exists_bump_R2 x₀ hρ
  let u : R2 → ℝ := fun y => χ y * (y i - x₀ i)
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => y i - x₀ i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff.sub contDiff_const
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := hχ_cd.mul hlin
  have hu_cs : HasCompactSupport u := hχ_cs.mul_right
  have hu_sub : tsupport u ⊆ U :=
    (closure_minimal (fun y hy => subset_tsupport χ fun h => by simp [u, h] at hy)
      (isClosed_tsupport _)).trans (hχ_sub.trans hball)
  have hwu_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y => w y * u y) :=
    contDiff_mul_of_tsupport_subset hU hw_cd hu_cd hu_sub
  have hwu_sub : tsupport (fun y => w y * u y) ⊆ U :=
    (tsupport_smul_right_subset w u).trans hu_sub
  have hadj_u_cd : ContDiff ℝ (⊤ : ℕ∞) (adjR w u) :=
    contDiff_inv_mul_of_tsupport_subset hU hw_cd hw_pos (contDiff_lapR hwu_cd)
      ((tsupport_add _ _).trans (Set.union_subset
        ((tsupport_pd_subset 0 _).trans ((tsupport_pd_subset 0 _).trans hwu_sub))
        ((tsupport_pd_subset 1 _).trans ((tsupport_pd_subset 1 _).trans hwu_sub))))
  have hF_cont : ContinuousOn (fun y => (adjR w u y - lapR u y) * w y) U :=
    ((hadj_u_cd.contDiffOn.sub (contDiff_lapR hu_cd).contDiffOn).mul hw_cd).continuousOn
  have hpt : (adjR w u x₀ - lapR u x₀) * w x₀ = 0 := by
    refine eq_zero_of_forall_bump_integral_zero hU hF_cont (fun v hv_cd hv_cs hv_sub => ?_) x₀ hx₀
    have heq := hsym_eq u v hu_cd hu_cs hu_sub hv_cd hv_cs hv_sub
    have h1 : Integrable (fun x : R2 => adjR w u x * (w x * v x)) volume :=
      (hadj_u_cd.continuous.mul
        (contDiff_mul_of_tsupport_subset hU hw_cd hv_cd hv_sub).continuous)
        |>.integrable_of_hasCompactSupport (hasCompactSupport_smul_right w hv_cs).mul_left
    have h2 : Integrable (fun x : R2 => lapR u x * (w x * v x)) volume :=
      ((contDiff_lapR hu_cd).continuous.mul
        (contDiff_mul_of_tsupport_subset hU hw_cd hv_cd hv_sub).continuous)
        |>.integrable_of_hasCompactSupport (hasCompactSupport_smul_right w hv_cs).mul_left
    have hrw : (fun x => v x * ((adjR w u x - lapR u x) * w x)) =
        fun x => adjR w u x * (w x * v x) - lapR u x * (w x * v x) := by ext x; ring
    rw [hrw, integral_sub h1 h2, ← heq, sub_self]
  have hdiff : adjR w u x₀ = lapR u x₀ :=
    sub_eq_zero.1 ((mul_eq_zero.1 hpt).resolve_right (hw_pos x₀ hx₀).ne')
  rw [adjR_formula hU hw_cd hw_pos hu_cd hx₀] at hdiff
  have huv : u =ᶠ[𝓝 x₀] fun y => y i - x₀ i := hχ_one.mono fun y hy => by simp [u, hy]
  have hu0 : u x₀ = 0 := by rw [huv.eq_of_nhds, sub_self]
  have hpd_u : ∀ m : Fin 2, pd m u x₀ = if i = m then 1 else 0 := fun m => by
    rw [pd_congr_of_ev m huv,
      pd_sub m (diffAt_coord i x₀) (differentiableAt_const _), pd_coord, pd_const, sub_zero]
  rw [hu0, hpd_u 0, hpd_u 1, mul_zero, add_zero] at hdiff
  have hlog_i : pd i (fun y => Real.log (w y)) x₀ = 0 := by
    match i with
    | 0 => simp at hdiff; linarith
    | 1 => simp at hdiff; linarith
  rw [pd_log_comp i ((hw_cd.contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by simp))
    (hw_pos x₀ hx₀).ne'] at hlog_i
  exact (div_eq_zero_iff.1 hlog_i).resolve_right (hw_pos x₀ hx₀).ne'

-- 5. Corner-distance weights and smooth vanishing weights contradict ∇²(log w) = 0

private lemma exists_nonempty_open_unique_nearest {Ω : Set R2} (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty)
    {S : Finset R2} (hSne : S.Nonempty) :
    ∃ (p : R2) (U : Set R2), p ∈ S ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧
      ∀ x ∈ U, ∀ q ∈ S, q ≠ p → OMA.S_mo_59448.euclidDist x p < OMA.S_mo_59448.euclidDist x q := by
  let pairs : Finset (R2 × R2) := (S ×ˢ S).filter fun pq => pq.1 ≠ pq.2
  have hstep : ∀ (T : Finset (R2 × R2)), (∀ pq ∈ T, pq.1 ≠ pq.2) →
      ∃ V : Set R2, IsOpen V ∧ V.Nonempty ∧ V ⊆ Ω ∧
        ∀ pq ∈ T, ∀ x ∈ V, OMA.S_mo_59448.euclidDist x pq.1 ≠ OMA.S_mo_59448.euclidDist x pq.2 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨Ω, hΩ, hΩne, Set.Subset.rfl, fun _ h => by simp at h⟩
    | @insert pq T hpq ih =>
      intro hne
      obtain ⟨V, hVo, ⟨x, hx⟩, hVΩ, hVT⟩ := ih fun r hr => hne r (Finset.mem_insert_of_mem hr)
      have hneq : pq.1 ≠ pq.2 := hne pq (Finset.mem_insert_self _ _)
      let W : Set R2 :=
        V ∩ {y | OMA.S_mo_59448.euclidDist y pq.1 ≠ OMA.S_mo_59448.euclidDist y pq.2}
      have hc_d : ∀ c : R2, Continuous fun y : R2 => OMA.S_mo_59448.euclidDist y c := fun c =>
        Real.continuous_sqrt.comp (((continuous_apply 0).sub continuous_const |>.pow 2).add
          ((continuous_apply 1).sub continuous_const |>.pow 2))
      have hWo : IsOpen W := hVo.inter (isOpen_ne_fun (hc_d pq.1) (hc_d pq.2))
      have hWne : W.Nonempty := by
        by_cases hx_neq : OMA.S_mo_59448.euclidDist x pq.1 ≠ OMA.S_mo_59448.euclidDist x pq.2
        · exact ⟨x, hx, hx_neq⟩
        · have heq : OMA.S_mo_59448.euclidDist x pq.1 = OMA.S_mo_59448.euclidDist x pq.2 :=
            Classical.not_not.1 hx_neq
          obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.1 hVo x hx
          let d : R2 := pq.2 - pq.1
          have hd_sq : 0 < d 0 ^ 2 + d 1 ^ 2 := by
            by_contra hle
            have h0 : d 0 = 0 ∧ d 1 = 0 :=
              ⟨by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)],
               by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]⟩
            apply hneq; ext i; fin_cases i
            · exact (sub_eq_zero.1 h0.1).symm
            · exact (sub_eq_zero.1 h0.2).symm
          let t : ℝ := r / (2 * (‖d‖ + 1))
          have ht_pos : 0 < t := by positivity
          let y : R2 := x + t • d
          have hyV : y ∈ V := by
            apply hrball
            rw [Metric.mem_ball, dist_eq_norm]
            have : y - x = t • d := by simp [y]
            rw [this, norm_smul, Real.norm_of_nonneg ht_pos.le]
            have h1 : t * ‖d‖ < t * (‖d‖ + 1) := by nlinarith
            have h2 : t * (‖d‖ + 1) = r / 2 := by
              unfold t; field_simp [(show (0 : ℝ) < ‖d‖ + 1 by positivity).ne']
            linarith
          refine ⟨y, hyV, fun heqy => ?_⟩
          have hsq1 : (OMA.S_mo_59448.euclidDist x pq.1) ^ 2 =
              (OMA.S_mo_59448.euclidDist x pq.2) ^ 2 := by rw [heq]
          have hsq2 : (OMA.S_mo_59448.euclidDist y pq.1) ^ 2 =
              (OMA.S_mo_59448.euclidDist y pq.2) ^ 2 := by rw [heqy]
          unfold OMA.S_mo_59448.euclidDist at hsq1 hsq2
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq1 hsq2
          have hy0 : y 0 = x 0 + t * d 0 := rfl
          have hy1 : y 1 = x 1 + t * d 1 := rfl
          have hd0 : d 0 = pq.2 0 - pq.1 0 := rfl
          have hd1 : d 1 = pq.2 1 - pq.1 1 := rfl
          rw [hy0, hy1] at hsq2
          have hdiff : 2 * t * (d 0 ^ 2 + d 1 ^ 2) = 0 := by
            rw [hd0, hd1] at hsq2 ⊢; linarith
          nlinarith
      refine ⟨W, hWo, hWne, Set.inter_subset_left.trans hVΩ, fun r hr y hy => ?_⟩
      rcases Finset.mem_insert.1 hr with rfl | hrT
      · exact hy.2
      · exact hVT r hrT y hy.1
  obtain ⟨V, hVo, ⟨x₀, hx₀⟩, hVΩ, hVneq⟩ := hstep pairs fun pq hpq =>
    (Finset.mem_filter.1 hpq).2
  obtain ⟨p, hpS, hpmin⟩ := S.exists_min_image (fun q => OMA.S_mo_59448.euclidDist x₀ q) hSne
  have hlt_all : ∀ q ∈ S, q ≠ p →
      OMA.S_mo_59448.euclidDist x₀ p < OMA.S_mo_59448.euclidDist x₀ q := fun q hq hqp =>
    lt_of_le_of_ne (hpmin q hq) (fun heq => hVneq (p, q)
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hpS, hq⟩, hqp.symm⟩) x₀ hx₀ heq)
  have hc_d : ∀ c : R2, Continuous fun y : R2 => OMA.S_mo_59448.euclidDist y c := fun c =>
    Real.continuous_sqrt.comp (((continuous_apply 0).sub continuous_const |>.pow 2).add
      ((continuous_apply 1).sub continuous_const |>.pow 2))
  let U : Set R2 := V ∩ ⋂ q ∈ S.erase p,
    {y | OMA.S_mo_59448.euclidDist y p < OMA.S_mo_59448.euclidDist y q}
  have hUo : IsOpen U := hVo.inter (isOpen_biInter_finset fun q _ =>
    isOpen_lt (hc_d p) (hc_d q))
  have hx₀U : x₀ ∈ U := ⟨hx₀, Set.mem_iInter₂.2 fun q hq =>
    hlt_all q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)⟩
  refine ⟨p, U, hpS, hUo, ⟨x₀, hx₀U⟩, Set.inter_subset_left.trans hVΩ, fun x hx q hq hqp => ?_⟩
  exact Set.mem_iInter₂.1 hx.2 q (Finset.mem_erase.2 ⟨hqp, hq⟩)

private lemma log_euclid_sq_hess_ne_zero {p x₀ : R2} (hxp : x₀ ≠ p) {β : ℝ} (hβ : β ≠ 0) :
    ¬ (∀ i j : Fin 2,
      pd i (pd j (fun y => Real.log (((y 0 - p 0) ^ 2 + (y 1 - p 1) ^ 2) ^ β))) x₀ = 0) := by
  let r2 : R2 → ℝ := fun y => (y 0 - p 0) ^ 2 + (y 1 - p 1) ^ 2
  have hr2_pos : 0 < r2 x₀ := by
    by_contra hle
    have h0 : x₀ 0 - p 0 = 0 ∧ x₀ 1 - p 1 = 0 :=
      ⟨by nlinarith [sq_nonneg (x₀ 0 - p 0), sq_nonneg (x₀ 1 - p 1)],
       by nlinarith [sq_nonneg (x₀ 0 - p 0), sq_nonneg (x₀ 1 - p 1)]⟩
    apply hxp; ext i; fin_cases i
    · exact sub_eq_zero.1 h0.1
    · exact sub_eq_zero.1 h0.2
  have hr2_cd : ContDiff ℝ (⊤ : ℕ∞) r2 :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.sub
      contDiff_const).pow 2).add
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.sub
      contDiff_const).pow 2)
  have hopen : IsOpen {y : R2 | 0 < r2 y} := isOpen_lt continuous_const hr2_cd.continuous
  have hpd_r2 : ∀ (i : Fin 2) (y : R2), pd i r2 y = 2 * (y i - p i) := fun i y => by
    have hsq : ∀ (a : Fin 2), pd i (fun z : R2 => (z a - p a) ^ 2) y =
        2 * (y a - p a) * (if a = i then 1 else 0) := fun a => by
      have hl : ContDiff ℝ (⊤ : ℕ∞) (fun z : R2 => z a - p a) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) a).contDiff.sub contDiff_const
      have h1 : (fun z : R2 => (z a - p a) ^ 2) = fun z => (z a - p a) * (z a - p a) := by
        ext z; ring
      rw [h1, pd_mul_real i (hl.differentiable (by simp) y) (hl.differentiable (by simp) y),
        pd_sub i (diffAt_coord a y) (differentiableAt_const _), pd_coord, pd_const, sub_zero]
      ring
    unfold r2
    have hd0 : DifferentiableAt ℝ (fun z : R2 => (z 0 - p 0) ^ 2) y :=
      (((contDiff_coord 0).sub contDiff_const).pow 2).differentiable (by simp) y
    have hd1 : DifferentiableAt ℝ (fun z : R2 => (z 1 - p 1) ^ 2) y :=
      (((contDiff_coord 1).sub contDiff_const).pow 2).differentiable (by simp) y
    rw [pd_add i hd0 hd1, hsq 0, hsq 1]
    fin_cases i <;> simp
  have hev_log : (fun y => Real.log ((r2 y) ^ β)) =ᶠ[𝓝 x₀] fun y => β * Real.log (r2 y) := by
    filter_upwards [hopen.mem_nhds hr2_pos] with y hy
    exact Real.log_rpow hy β
  have hev_pd0 : pd 0 (fun y => Real.log ((r2 y) ^ β)) =ᶠ[𝓝 x₀]
      fun y => 2 * β * (y 0 - p 0) / r2 y := by
    refine (pd_congr_ev 0 hev_log).trans ?_
    filter_upwards [hopen.mem_nhds hr2_pos] with y hy
    have hlogd : DifferentiableAt ℝ (fun z => Real.log (r2 z)) y :=
      (hr2_cd.differentiable (by simp) y).log hy.ne'
    rw [pd_const_mul 0 β hlogd,
      pd_log_comp 0 (hr2_cd.differentiable (by simp) y) hy.ne', hpd_r2 0 y]
    ring
  have hdiv_pd : ∀ (i : Fin 2),
      pd i (fun y => 2 * β * (y 0 - p 0) / r2 y) x₀ =
        (2 * β * (if (0 : Fin 2) = i then 1 else 0) * r2 x₀ -
          2 * β * (x₀ 0 - p 0) * (2 * (x₀ i - p i))) / (r2 x₀) ^ 2 := fun i => by
    have hnum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => 2 * β * (y 0 - p 0)) :=
      contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.sub
        contDiff_const)
    have hinv_d : DifferentiableAt ℝ (fun y => (r2 y)⁻¹) x₀ :=
      (hr2_cd.differentiable (by simp) x₀).inv hr2_pos.ne'
    have hpd_inv : pd i (fun y => (r2 y)⁻¹) x₀ = -(2 * (x₀ i - p i)) / (r2 x₀) ^ 2 := by
      unfold pd
      have h := ((hasDerivAt_inv hr2_pos.ne').hasFDerivAt.comp x₀
        (hr2_cd.differentiable (by simp) x₀).hasFDerivAt).fderiv
      change fderiv ℝ (Inv.inv ∘ r2) x₀ (Pi.single i 1) = _
      rw [h]
      have : fderiv ℝ r2 x₀ (Pi.single i 1) = 2 * (x₀ i - p i) := hpd_r2 i x₀
      simp [this, div_eq_inv_mul]; ring
    have heq : (fun y => 2 * β * (y 0 - p 0) / r2 y) =
        fun y => (2 * β * (y 0 - p 0)) * (r2 y)⁻¹ := by ext y; rw [div_eq_mul_inv]
    have hsub_d : DifferentiableAt ℝ (fun y : R2 => y 0 - p 0) x₀ :=
      (diffAt_coord 0 x₀).sub (differentiableAt_const _)
    rw [heq, pd_mul_real i (hnum_cd.differentiable (by simp) x₀) hinv_d, hpd_inv,
      pd_const_mul i (2 * β) hsub_d,
      pd_sub i (diffAt_coord 0 x₀) (differentiableAt_const _), pd_coord, pd_const, sub_zero]
    field_simp [hr2_pos.ne']
    ring
  intro hall
  have h00 : pd 0 (pd 0 (fun y => Real.log ((r2 y) ^ β))) x₀ = 0 := hall 0 0
  have h10 : pd 1 (pd 0 (fun y => Real.log ((r2 y) ^ β))) x₀ = 0 := hall 1 0
  rw [pd_congr_of_ev 0 hev_pd0, hdiv_pd 0] at h00
  rw [pd_congr_of_ev 1 hev_pd0, hdiv_pd 1] at h10
  simp only [ite_true] at h00
  have hne01 : ¬ ((0 : Fin 2) = 1) := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  simp only [hne01, ite_false] at h10
  have hn0 : 2 * β * ((x₀ 1 - p 1) ^ 2 - (x₀ 0 - p 0) ^ 2) = 0 := by
    have := (div_eq_zero_iff.1 h00).resolve_right (pow_ne_zero 2 hr2_pos.ne')
    unfold r2 at this; linarith
  have hn1 : -4 * β * (x₀ 0 - p 0) * (x₀ 1 - p 1) = 0 := by
    have := (div_eq_zero_iff.1 h10).resolve_right (pow_ne_zero 2 hr2_pos.ne')
    linarith
  have hd0 : (x₀ 1 - p 1) ^ 2 - (x₀ 0 - p 0) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hn0 with h | h
    · exfalso; exact hβ (by linarith)
    · exact h
  have hd1 : (x₀ 0 - p 0) * (x₀ 1 - p 1) = 0 := by
    have : β * ((x₀ 0 - p 0) * (x₀ 1 - p 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hβ
  have hsum : (r2 x₀) ^ 2 = ((x₀ 1 - p 1) ^ 2 - (x₀ 0 - p 0) ^ 2) ^ 2 +
      4 * ((x₀ 0 - p 0) * (x₀ 1 - p 1)) ^ 2 := by unfold r2; ring
  rw [hd0, hd1] at hsum
  nlinarith

private lemma fderiv_eq_zero_of_pd_eq_zero {f : R2 → ℝ} {x : R2}
    (h0 : pd 0 f x = 0) (h1 : pd 1 f x = 0) :
    fderiv ℝ f x = 0 := by
  ext v
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul]
  change v 0 * pd 0 f x + v 1 * pd 1 f x = 0
  rw [h0, h1]; ring

private lemma continuous_finset_inf' {α : Type*} [DecidableEq α] {f : α → R2 → ℝ}
    (hf : ∀ a, Continuous (f a)) :
    ∀ (S : Finset α) (hS : S.Nonempty), Continuous fun x : R2 => S.inf' hS (fun a => f a x) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
  | @insert a T ha ih =>
    intro hS
    by_cases hT : T.Nonempty
    · have heq : (fun x : R2 => (insert a T).inf' hS (fun q => f q x)) =
          fun x => min (f a x) (T.inf' hT (fun q => f q x)) := by
        ext x; exact Finset.inf'_insert hT _
      rw [heq]
      exact (hf a).min (ih hT)
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hT
      have heq : (fun x : R2 => (insert a T).inf' hS (fun q => f q x)) = f a := by
        ext x; subst hTe; simp
      rw [heq]
      exact hf a

private lemma no_onb_cornerWeight {Ω : Set R2} {S : Finset R2} {β : ℝ}
    (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) (hSne : S.Nonempty) (hS : (S : Set R2) ⊆ Ωᶜ)
    (hβ : β ≠ 0) : ¬ OMA.S_mo_59448.HasWeightedLaplacianONB.{u} Ω
      (OMA.S_mo_59448.cornerWeight S β) := by
  intro honb
  obtain ⟨p, U, hpS, hUo, ⟨x₀, hx₀⟩, hUΩ, hUnear⟩ :=
    exists_nonempty_open_unique_nearest hΩ hΩne hSne
  have hcw_eq : ∀ x ∈ U, OMA.S_mo_59448.cornerWeight S β x =
      ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) ^ β := fun x hx => by
    unfold OMA.S_mo_59448.cornerWeight
    have himg : sInf (OMA.S_mo_59448.euclidDist x '' (S : Set R2)) =
        OMA.S_mo_59448.euclidDist x p := by
      refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨q, _, rfl⟩; exact Real.sqrt_nonneg _⟩
          ⟨p, hpS, rfl⟩)
        (le_csInf ⟨_, p, hpS, rfl⟩ ?_)
      rintro _ ⟨q, hq, rfl⟩
      by_cases hqp : q = p
      · subst hqp; exact le_rfl
      · exact (hUnear x hx q hq hqp).le
    rw [himg]
    unfold OMA.S_mo_59448.euclidDist
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hr2_pos_U : ∀ x ∈ U, 0 < (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 := fun x hx => by
    have hxp : x ≠ p := fun h => hS hpS (h ▸ hUΩ hx)
    by_contra hle
    have h0 : x 0 - p 0 = 0 ∧ x 1 - p 1 = 0 :=
      ⟨by nlinarith [sq_nonneg (x 0 - p 0), sq_nonneg (x 1 - p 1)],
       by nlinarith [sq_nonneg (x 0 - p 0), sq_nonneg (x 1 - p 1)]⟩
    apply hxp; ext i; fin_cases i
    · exact sub_eq_zero.1 h0.1
    · exact sub_eq_zero.1 h0.2
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (OMA.S_mo_59448.cornerWeight S β) U := by
    have hr2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.sub
        contDiff_const).pow 2).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.sub
        contDiff_const).pow 2)
    refine (hr2_cd.contDiffOn.rpow_const_of_ne fun x hx => (hr2_pos_U x hx).ne').congr
      fun x hx => hcw_eq x hx
  have hw_pos : ∀ x ∈ U, 0 < OMA.S_mo_59448.cornerWeight S β x := fun x hx => by
    rw [hcw_eq x hx]; exact Real.rpow_pos_of_pos (hr2_pos_U x hx) β
  have hw_nn : ∀ x ∈ Ω, 0 ≤ OMA.S_mo_59448.cornerWeight S β x := fun x _ =>
    Real.rpow_nonneg (Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)) _
  have hw_meas : Measurable (OMA.S_mo_59448.cornerWeight S β) := by
    have hc_d : ∀ q : R2, Continuous fun x : R2 => OMA.S_mo_59448.euclidDist x q := fun q =>
      Real.continuous_sqrt.comp (((continuous_apply 0).sub continuous_const |>.pow 2).add
        ((continuous_apply 1).sub continuous_const |>.pow 2))
    have hc_inf : Continuous fun x : R2 => sInf (OMA.S_mo_59448.euclidDist x '' (S : Set R2)) := by
      have heq : (fun x : R2 => sInf (OMA.S_mo_59448.euclidDist x '' (S : Set R2))) =
          fun x => S.inf' hSne fun q => OMA.S_mo_59448.euclidDist x q := by
        ext x
        apply le_antisymm
        · obtain ⟨q, hq, hqm⟩ := S.exists_mem_eq_inf' hSne (fun q => OMA.S_mo_59448.euclidDist x q)
          rw [hqm]
          exact csInf_le ⟨0, by rintro _ ⟨r, _, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨q, hq, rfl⟩
        · exact le_csInf ⟨_, hSne.choose, hSne.choose_spec, rfl⟩ fun _ ⟨q, hq, hy⟩ =>
            hy ▸ Finset.inf'_le _ hq
      rw [heq]
      exact continuous_finset_inf' hc_d S hSne
    exact hc_inf.measurable.pow_const (2 * β)
  have hhess := commutator_eq_zero_of_hasONB hΩ hUo hUΩ hw_meas hw_nn hw_cd hw_pos honb x₀ hx₀
  have hxp : x₀ ≠ p := fun h => hS hpS (h ▸ hUΩ hx₀)
  refine log_euclid_sq_hess_ne_zero hxp hβ fun i j => ?_
  have hev : (fun y => Real.log (OMA.S_mo_59448.cornerWeight S β y)) =ᶠ[𝓝 x₀]
      fun y => Real.log (((y 0 - p 0) ^ 2 + (y 1 - p 1) ^ 2) ^ β) :=
    Filter.mem_of_superset (hUo.mem_nhds hx₀) fun y hy => congrArg Real.log (hcw_eq y hy)
  rw [← pd_congr_of_ev i (pd_congr_ev j hev)]
  exact hhess i j

private lemma no_onb_smooth_vanishing {Ω : Set R2} {w : R2 → ℝ}
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hw_meas : Measurable w) (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w Ω)
    (hw_pos : ∀ x ∈ Ω, 0 < w x) (hvan : ∀ ε > 0, ∃ x ∈ Ω, w x < ε) :
    ¬ OMA.S_mo_59448.HasWeightedLaplacianONB.{u} Ω w := by
  intro honb
  have hhess := commutator_eq_zero_of_hasONB hΩ hΩ Set.Subset.rfl hw_meas
    (fun x hx => (hw_pos x hx).le) hw_cd hw_pos honb
  let g : R2 → ℝ := fun x => Real.log (w x)
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g Ω := hw_cd.log fun x hx => (hw_pos x hx).ne'
  have hpd_const : ∀ j : Fin 2, ∃ a : ℝ, ∀ x ∈ Ω, pd j g x = a := fun j => by
    have hpd_cd := contDiffOn_pd hΩ j hg_cd
    exact hΩ.exists_is_const_of_fderiv_eq_zero hΩc.isPreconnected
      (fun x hx =>
        ((hpd_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).differentiableWithinAt)
      fun x hx => fderiv_eq_zero_of_pd_eq_zero (hhess x hx 0 j) (hhess x hx 1 j)
  obtain ⟨a0, ha0⟩ := hpd_const 0
  obtain ⟨a1, ha1⟩ := hpd_const 1
  let h : R2 → ℝ := fun x => g x - (a0 * x 0 + a1 * x 1)
  have hlin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => a0 * x 0 + a1 * x 1) :=
    (contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).add
    (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff)
  have hh_const : ∃ c : ℝ, ∀ x ∈ Ω, h x = c := by
    refine hΩ.exists_is_const_of_fderiv_eq_zero hΩc.isPreconnected
      (fun x hx => (((hg_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).sub
        (hlin_cd.differentiable (by simp) x)).differentiableWithinAt)
      fun x hx => fderiv_eq_zero_of_pd_eq_zero ?_ ?_
    · have h0d : DifferentiableAt ℝ (fun y : R2 => a0 * y 0) x :=
        (differentiableAt_const a0).mul (diffAt_coord 0 x)
      have h1d : DifferentiableAt ℝ (fun y : R2 => a1 * y 1) x :=
        (differentiableAt_const a1).mul (diffAt_coord 1 x)
      rw [pd_sub 0 ((hg_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
          (hlin_cd.differentiable (by simp) x),
        pd_add 0 h0d h1d,
        pd_const_mul 0 a0 (diffAt_coord 0 x),
        pd_const_mul 0 a1 (diffAt_coord 1 x),
        pd_coord, pd_coord, ha0 x hx]
      simp
    · have h0d : DifferentiableAt ℝ (fun y : R2 => a0 * y 0) x :=
        (differentiableAt_const a0).mul (diffAt_coord 0 x)
      have h1d : DifferentiableAt ℝ (fun y : R2 => a1 * y 1) x :=
        (differentiableAt_const a1).mul (diffAt_coord 1 x)
      rw [pd_sub 1 ((hg_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
          (hlin_cd.differentiable (by simp) x),
        pd_add 1 h0d h1d,
        pd_const_mul 1 a0 (diffAt_coord 0 x),
        pd_const_mul 1 a1 (diffAt_coord 1 x),
        pd_coord, pd_coord, ha1 x hx]
      simp
  obtain ⟨c, hc⟩ := hh_const
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : R2)
  let R' := max R 0
  let ε : ℝ := Real.exp (c - (|a0| + |a1|) * R')
  obtain ⟨x, hx, hwx⟩ := hvan ε (Real.exp_pos _)
  have hxd : ‖x‖ ≤ R' := by
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hx0 : |x 0| ≤ R' := (norm_le_pi_norm x 0).trans hxd |> fun h => by
    simpa [Real.norm_eq_abs] using h
  have hx1 : |x 1| ≤ R' := (norm_le_pi_norm x 1).trans hxd |> fun h => by
    simpa [Real.norm_eq_abs] using h
  have hge : c - (|a0| + |a1|) * R' ≤ g x := by
    have hcx : g x = c + a0 * x 0 + a1 * x 1 := by have := hc x hx; simp only [h] at this; linarith
    have h1 : -( |a0| * R' ) ≤ a0 * x 0 := by
      have := neg_abs_le (a0 * x 0); rw [abs_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left hx0 (abs_nonneg a0)]
    have h2 : -( |a1| * R' ) ≤ a1 * x 1 := by
      have := neg_abs_le (a1 * x 1); rw [abs_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left hx1 (abs_nonneg a1)]
    linarith
  have hw_ge : ε ≤ w x := by
    have := Real.exp_le_exp.2 hge
    rwa [Real.exp_log (hw_pos x hx)] at this
  linarith

private lemma no_real_onb_nonconst {Ω : Set R2} {w : R2 → ℝ}
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hw_meas : Measurable w)
    (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w Ω) (hw_pos : ∀ x ∈ Ω, 0 < w x)
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, w x ≠ w y) :
    ¬ OMA.S_mo_59448.HasRealWeightedLaplacianONB.{u} Ω w := by
  intro honb
  have hgrad := grad_eq_zero_of_hasRealONB hΩ hΩ Set.Subset.rfl hw_meas
    (fun x hx => (hw_pos x hx).le) hw_cd hw_pos honb
  obtain ⟨c, hc⟩ := hΩ.exists_is_const_of_fderiv_eq_zero hΩc.isPreconnected
    (fun x hx =>
      ((hw_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).differentiableWithinAt)
    fun x hx => fderiv_eq_zero_of_pd_eq_zero (hgrad x hx 0) (hgrad x hx 1)
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc
  exact hxy ((hc x hx).trans (hc y hy).symm)

private lemma solve_mo_59448.{u} :
    ¬ ((∃ (Ω : Set R2) (S : Finset R2) (β : ℝ),
          IsOpen Ω ∧ Ω.Nonempty ∧ S.Nonempty ∧ (S : Set R2) ⊆ Ωᶜ ∧ β ≠ 0 ∧
          OMA.S_mo_59448.HasWeightedLaplacianONB.{u} Ω (OMA.S_mo_59448.cornerWeight S β)) ∨
        (∃ (Ω : Set R2) (w : R2 → ℝ),
          IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
          Measurable w ∧ ContDiffOn ℝ (⊤ : ℕ∞) w Ω ∧
          (∀ x ∈ Ω, 0 < w x) ∧ (∀ ε > 0, ∃ x ∈ Ω, w x < ε) ∧
          OMA.S_mo_59448.HasWeightedLaplacianONB.{u} Ω w) ∨
        (∃ (Ω : Set R2) (w : R2 → ℝ),
          IsOpen Ω ∧ IsConnected Ω ∧ Measurable w ∧ ContDiffOn ℝ (⊤ : ℕ∞) w Ω ∧
          (∀ x ∈ Ω, 0 < w x) ∧ (∃ x ∈ Ω, ∃ y ∈ Ω, w x ≠ w y) ∧
          OMA.S_mo_59448.HasRealWeightedLaplacianONB.{u} Ω w)) := by
  rintro (⟨Ω, S, β, hΩ, hΩne, hSne, hS, hβ, honb⟩ |
    ⟨Ω, w, hΩ, hΩc, hΩb, hwm, hwcd, hwpos, hvan, honb⟩ |
    ⟨Ω, w, hΩ, hΩc, hwm, hwcd, hwpos, hnc, honb⟩)
  · exact no_onb_cornerWeight hΩ hΩne hSne hS hβ honb
  · exact no_onb_smooth_vanishing hΩ hΩc hΩb hwm hwcd hwpos hvan honb
  · exact no_real_onb_nonconst hΩ hΩc hwm hwcd hwpos hnc honb

end ProofHelpers

/-- Disproof of MathOverflow 59448: `Δ` admits no orthonormal eigenbasis in `L²_w(Ω; ℂ)` for
any corner-distance weight `dist(x, S)^(2β)` (`β ≠ 0`), any smooth positive weight vanishing
at the boundary of a bounded connected domain, or (with real eigenvalues) any non-constant
smooth positive weight on a connected domain. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59448.main) :=
  solve_mo_59448
