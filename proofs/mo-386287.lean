import OMAStatements.S_mo_386287

-- Problem: Is this Beppo-Levi curl space a Banach space?
-- Upstream: formal-conjectures statements/mo-386287.lean:0 (declaration OMA.S_mo_386287.main)
-- Credit: @hooplajoop

open MeasureTheory Filter Topology
open scoped BigOperators ContDiff

namespace OMA.P_mo_386287

open OMA.S_mo_386287

/-! Part 1: LocallySquareIntegrable, TestFunction derivatives, and Weak Curl plumbing -/

private lemma lsi_zero {F : Type*} [NormedAddCommGroup F] :
    LocallySquareIntegrable (0 : Space → F) :=
  fun _ _ => MemLp.zero

private lemma lsi_add {F : Type*} [NormedAddCommGroup F] {f g : Space → F}
    (hf : LocallySquareIntegrable f) (hg : LocallySquareIntegrable g) :
    LocallySquareIntegrable (f + g) :=
  fun K hK => (hf K hK).add (hg K hK)

private lemma lsi_sub {F : Type*} [NormedAddCommGroup F] {f g : Space → F}
    (hf : LocallySquareIntegrable f) (hg : LocallySquareIntegrable g) :
    LocallySquareIntegrable (f - g) :=
  fun K hK => (hf K hK).sub (hg K hK)

private lemma lsi_neg {F : Type*} [NormedAddCommGroup F] {f : Space → F}
    (hf : LocallySquareIntegrable f) :
    LocallySquareIntegrable (-f) :=
  fun K hK => (hf K hK).neg

private lemma lsi_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : Space → F} (hf : LocallySquareIntegrable f) :
    LocallySquareIntegrable (c • f) :=
  fun K hK => (hf K hK).const_smul c

private lemma lsi_of_memLp {F : Type*} [NormedAddCommGroup F] {f : Space → F}
    (hf : MemLp f 2 (volume : Measure Space)) :
    LocallySquareIntegrable f :=
  fun _ _ => hf.restrict _

private lemma lsi_of_continuous {F : Type*} [NormedAddCommGroup F] {f : Space → F}
    (hf : Continuous f) :
    LocallySquareIntegrable f := by
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_restrict_of_forall_mem hK.isClosed.measurableSet hC)

private lemma lsi_coord {u : Space → Space} (hu : LocallySquareIntegrable u) (i : Fin 3) :
    LocallySquareIntegrable (fun x => u x i) := by
  intro K hK
  exact (hu K hK).norm.mono' ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable (hu K hK).1)
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u x) i)

private lemma memLp_coord (g : Lp Space 2 (volume : Measure Space)) (i : Fin 3) :
    MemLp (fun x => (g x) i) 2 (volume : Measure Space) :=
  (Lp.memLp g).norm.mono' ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable (Lp.memLp g).1)
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g x) i)

private lemma lsi_locallyIntegrable {F : Type*} [NormedAddCommGroup F] {f : Space → F}
    (hf : LocallySquareIntegrable f) :
    LocallyIntegrable f volume := by
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hK : IsCompact (Metric.closedBall x 1) := isCompact_closedBall x 1
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
    ⟨by simp⟩
  exact ((hf _ hK).mono_exponent (by norm_num : (1 : ENNReal) ≤ 2)).integrable (by norm_num)

private lemma integrable_mul_test_of_lsi {f : Space → ℝ} (hf : LocallySquareIntegrable f)
    (φ : Test) : Integrable (fun x => f x * φ x) volume := by
  have hcomp : IsCompact (tsupport (⇑φ)) := φ.hasCompactSupport
  have hmemf : MemLp f 2 (volume.restrict (tsupport (⇑φ))) := hf _ hcomp
  have hmemφ : MemLp (⇑φ) 2 (volume.restrict (tsupport (⇑φ))) :=
    lsi_of_continuous φ.continuous _ hcomp
  have hint_on : IntegrableOn (fun x => f x * φ x) (tsupport (⇑φ)) volume :=
    hmemf.integrable_mul hmemφ
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (⇑φ)) ?_).mp hint_on
  intro x hx
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
  exact subset_tsupport (⇑φ) hx.2

private lemma integrable_mul_test_of_memLp {f : Space → ℝ} (hf : MemLp f 2 (volume : Measure Space))
    (φ : Test) : Integrable (fun x => f x * φ x) volume :=
  integrable_mul_test_of_lsi (lsi_of_memLp hf) φ

private noncomputable def partialTest (i : Fin 3) (φ : Test) : Test :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ

private lemma partialTest_apply (i : Fin 3) (φ : Test) (x : Space) :
    partialTest i φ x = testPartial i φ x := by
  dsimp [partialTest, testPartial]
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv

private lemma testPartial_comm (i j : Fin 3) (φ : Test) (x : Space) :
    testPartial i (partialTest j φ) x = testPartial j (partialTest i φ) x := by
  have hcont2 : ContDiff ℝ (2 : ℕ) (⇑φ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiff1 : ∀ y, HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) y) y :=
    fun y => (hcont2.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hdiff2 : HasFDerivAt (fderiv ℝ (⇑φ)) (fderiv ℝ (fderiv ℝ (⇑φ)) x) x :=
    ((hcont2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have h_eq : ∀ k l : Fin 3,
      testPartial k (partialTest l φ) x =
        fderiv ℝ (fderiv ℝ (⇑φ)) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    intro k l
    have hfun : (⇑(partialTest l φ) : Space → ℝ) = fun y => fderiv ℝ (⇑φ) y (EuclideanSpace.single l 1) := by
      ext y; exact partialTest_apply l φ y
    dsimp [testPartial]
    rw [hfun]
    have hd : HasFDerivAt (fun y => fderiv ℝ (⇑φ) y (EuclideanSpace.single l 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).comp
          (fderiv ℝ (fderiv ℝ (⇑φ)) x)) x :=
      hdiff2.clm_apply (hasFDerivAt_const (EuclideanSpace.single l 1) x) |>.congr_fderiv (by ext v; simp)
    rw [hd.fderiv]
    rfl
  rw [h_eq i j, h_eq j i]
  exact second_derivative_symmetric hdiff1 hdiff2 _ _

private lemma hasWeakCurl_unique {u : Space → Space}
    {g₁ g₂ : Lp Space 2 (volume : Measure Space)}
    (h1 : HasWeakCurl u g₁) (h2 : HasWeakCurl u g₂) : g₁ = g₂ := by
  apply Lp.ext
  have hcoord : ∀ i : Fin 3, ∀ᵐ x ∂volume, (g₁ x) i = (g₂ x) i := by
    intro i
    have hdiff : ∀ᵐ x ∂volume, (g₁ x) i - (g₂ x) i = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ ?_
      · exact lsi_locallyIntegrable (lsi_sub (lsi_coord (lsi_of_memLp (Lp.memLp g₁)) i)
          (lsi_coord (lsi_of_memLp (Lp.memLp g₂)) i))
      · intro ψ hψ_diff hψ_supp
        let φ : Test := TestFunction.mk ψ (by simpa using hψ_diff) hψ_supp (Set.subset_univ _)
        have h1i := h1 φ i
        have h2i := h2 φ i
        have hi1 : Integrable (fun x => (g₁ x) i * φ x) volume :=
          integrable_mul_test_of_memLp (memLp_coord g₁ i) φ
        have hi2 : Integrable (fun x => (g₂ x) i * φ x) volume :=
          integrable_mul_test_of_memLp (memLp_coord g₂ i) φ
        have hsub : ∫ x, ψ x • ((g₁ x) i - (g₂ x) i) =
            (∫ x, (g₁ x) i * φ x) - (∫ x, (g₂ x) i * φ x) := by
          rw [← integral_sub hi1 hi2]
          congr 1; ext x; simp [φ, smul_eq_mul]; ring
        rw [hsub, h1i, h2i, sub_self]
    filter_upwards [hdiff] with x hx
    exact sub_eq_zero.mp hx
  have hall : ∀ᵐ x ∂volume, ∀ i : Fin 3, (g₁ x) i = (g₂ x) i := ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx
  ext i; exact hx i

private lemma hasWeakCurl_zero_of_grad {p : Space → ℝ} {v : Space → Space}
    (hpv : IsLocalSobolevGradient p v) : HasWeakCurl v 0 := by
  intro φ i
  have hzero : (∫ x, ((0 : Lp Space 2 (volume : Measure Space)) x) i * φ x) = 0 := by
    have h0 : ∀ᵐ x ∂volume, ((0 : Lp Space 2 (volume : Measure Space)) x) i * φ x = 0 := by
      filter_upwards [Lp.coeFn_zero Space 2 (volume : Measure Space)] with x hx
      rw [hx]; simp
    rw [integral_congr_ae h0, integral_zero]
  rw [hzero]
  have hi1 : Integrable (fun x => (v x) (i + 1) * testPartial (i + 2) φ x) volume := by
    simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hpv.2.1 (i + 1)) (partialTest (i + 2) φ)
  have hi2 : Integrable (fun x => (v x) (i + 2) * testPartial (i + 1) φ x) volume := by
    simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hpv.2.1 (i + 2)) (partialTest (i + 1) φ)
  rw [integral_sub hi1 hi2]
  have heq1 : (∫ x, (v x) (i + 1) * testPartial (i + 2) φ x) =
      -(∫ x, p x * testPartial (i + 1) (partialTest (i + 2) φ) x) := by
    simpa [partialTest_apply] using hpv.2.2 (partialTest (i + 2) φ) (i + 1)
  have heq2 : (∫ x, (v x) (i + 2) * testPartial (i + 1) φ x) =
      -(∫ x, p x * testPartial (i + 2) (partialTest (i + 1) φ) x) := by
    simpa [partialTest_apply] using hpv.2.2 (partialTest (i + 1) φ) (i + 2)
  rw [heq1, heq2]
  have hcomm : (fun x => p x * testPartial (i + 1) (partialTest (i + 2) φ) x) =
      (fun x => p x * testPartial (i + 2) (partialTest (i + 1) φ) x) := by
    ext x; rw [testPartial_comm]
  rw [hcomm, sub_self]

private lemma hasWeakCurl_zero : HasWeakCurl (0 : Space → Space) 0 :=
  hasWeakCurl_zero_of_grad ⟨lsi_zero, lsi_zero, fun _ _ => by simp⟩

private lemma hasWeakCurl_add {u v : Space → Space}
    {gu gv : Lp Space 2 (volume : Measure Space)}
    (hu : LocallySquareIntegrable u) (hv : LocallySquareIntegrable v)
    (hcu : HasWeakCurl u gu) (hcv : HasWeakCurl v gv) :
    HasWeakCurl (u + v) (gu + gv) := by
  intro φ i
  have hadd_ae : ∀ᵐ x ∂volume, ((gu + gv) x) i * φ x = (gu x) i * φ x + (gv x) i * φ x := by
    filter_upwards [Lp.coeFn_add gu gv] with x hx
    rw [hx, Pi.add_apply]; simp [add_mul]
  rw [integral_congr_ae hadd_ae,
    integral_add (integrable_mul_test_of_memLp (memLp_coord gu i) φ)
      (integrable_mul_test_of_memLp (memLp_coord gv i) φ),
    hcu φ i, hcv φ i]
  have hu1 : Integrable (fun x => (u x) (i + 1) * testPartial (i + 2) φ x -
      (u x) (i + 2) * testPartial (i + 1) φ x) volume :=
    Integrable.sub
      (by simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hu (i + 1)) (partialTest (i + 2) φ))
      (by simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hu (i + 2)) (partialTest (i + 1) φ))
  have hv1 : Integrable (fun x => (v x) (i + 1) * testPartial (i + 2) φ x -
      (v x) (i + 2) * testPartial (i + 1) φ x) volume :=
    Integrable.sub
      (by simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hv (i + 1)) (partialTest (i + 2) φ))
      (by simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hv (i + 2)) (partialTest (i + 1) φ))
  rw [← integral_add hu1 hv1]
  congr 1; ext x; simp; ring

private lemma hasWeakCurl_sub {u v : Space → Space}
    {gu gv : Lp Space 2 (volume : Measure Space)}
    (hu : LocallySquareIntegrable u) (hv : LocallySquareIntegrable v)
    (hcu : HasWeakCurl u gu) (hcv : HasWeakCurl v gv) :
    HasWeakCurl (u - v) (gu - gv) := by
  intro φ i
  have hsub_ae : ∀ᵐ x ∂volume, ((gu - gv) x) i * φ x = (gu x) i * φ x - (gv x) i * φ x := by
    filter_upwards [Lp.coeFn_sub gu gv] with x hx
    rw [hx, Pi.sub_apply]; simp [sub_mul]
  rw [integral_congr_ae hsub_ae,
    integral_sub (integrable_mul_test_of_memLp (memLp_coord gu i) φ)
      (integrable_mul_test_of_memLp (memLp_coord gv i) φ),
    hcu φ i, hcv φ i]
  have hu1 : Integrable (fun x => (u x) (i + 1) * testPartial (i + 2) φ x -
      (u x) (i + 2) * testPartial (i + 1) φ x) volume :=
    Integrable.sub
      (by simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hu (i + 1)) (partialTest (i + 2) φ))
      (by simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hu (i + 2)) (partialTest (i + 1) φ))
  have hv1 : Integrable (fun x => (v x) (i + 1) * testPartial (i + 2) φ x -
      (v x) (i + 2) * testPartial (i + 1) φ x) volume :=
    Integrable.sub
      (by simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hv (i + 1)) (partialTest (i + 2) φ))
      (by simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hv (i + 2)) (partialTest (i + 1) φ))
  rw [← integral_sub hu1 hv1]
  congr 1; ext x; simp; ring

private lemma hasWeakCurl_smul (c : ℝ) {u : Space → Space}
    {gu : Lp Space 2 (volume : Measure Space)}
    (hcu : HasWeakCurl u gu) :
    HasWeakCurl (c • u) (c • gu) := by
  intro φ i
  have hsm_ae : ∀ᵐ x ∂volume, ((c • gu) x) i * φ x = c * ((gu x) i * φ x) := by
    filter_upwards [Lp.coeFn_smul c gu] with x hx
    simp [hx, mul_assoc]
  rw [integral_congr_ae hsm_ae, integral_const_mul, hcu φ i, ← integral_const_mul]
  congr 1; ext x; simp; ring

private lemma isLocalSobolevGradient_zero : IsLocalSobolevGradient (0 : Space → ℝ) 0 :=
  ⟨lsi_zero, lsi_zero, fun _ _ => by simp⟩

private lemma isLocalSobolevGradient_add {p q : Space → ℝ} {u v : Space → Space}
    (hp : IsLocalSobolevGradient p u) (hq : IsLocalSobolevGradient q v) :
    IsLocalSobolevGradient (p + q) (u + v) := by
  refine ⟨lsi_add hp.1 hq.1, lsi_add hp.2.1 hq.2.1, fun φ i => ?_⟩
  have hu := integrable_mul_test_of_lsi (lsi_coord hp.2.1 i) φ
  have hv := integrable_mul_test_of_lsi (lsi_coord hq.2.1 i) φ
  have hp' : Integrable (fun x => p x * testPartial i φ x) volume := by
    simpa [partialTest_apply] using integrable_mul_test_of_lsi hp.1 (partialTest i φ)
  have hq' : Integrable (fun x => q x * testPartial i φ x) volume := by
    simpa [partialTest_apply] using integrable_mul_test_of_lsi hq.1 (partialTest i φ)
  have hl : (∫ x, ((u + v) x) i * φ x) = (∫ x, (u x) i * φ x) + (∫ x, (v x) i * φ x) := by
    rw [← integral_add hu hv]; congr 1; ext x; simp [add_mul]
  have hr : (∫ x, (p + q) x * testPartial i φ x) =
      (∫ x, p x * testPartial i φ x) + (∫ x, q x * testPartial i φ x) := by
    rw [← integral_add hp' hq']; congr 1; ext x; simp [add_mul]
  rw [hl, hr, hp.2.2 φ i, hq.2.2 φ i]; ring

private lemma isLocalSobolevGradient_neg {p : Space → ℝ} {u : Space → Space}
    (hp : IsLocalSobolevGradient p u) : IsLocalSobolevGradient (-p) (-u) := by
  refine ⟨lsi_neg hp.1, lsi_neg hp.2.1, fun φ i => ?_⟩
  have hl : (∫ x, ((-u) x) i * φ x) = -(∫ x, (u x) i * φ x) := by
    rw [← integral_neg]; congr 1; ext x; simp
  have hr : (∫ x, (-p) x * testPartial i φ x) = -(∫ x, p x * testPartial i φ x) := by
    rw [← integral_neg]; congr 1; ext x; simp
  rw [hl, hr, hp.2.2 φ i]

private lemma isLocalSobolevGradient_smul (c : ℝ) {p : Space → ℝ} {u : Space → Space}
    (hp : IsLocalSobolevGradient p u) : IsLocalSobolevGradient (c • p) (c • u) := by
  refine ⟨lsi_smul c hp.1, lsi_smul c hp.2.1, fun φ i => ?_⟩
  have hl : (∫ x, ((c • u) x) i * φ x) = c * (∫ x, (u x) i * φ x) := by
    rw [← integral_const_mul]; congr 1; ext x; simp [mul_assoc]
  have hr : (∫ x, (c • p) x * testPartial i φ x) = c * (∫ x, p x * testPartial i φ x) := by
    rw [← integral_const_mul]; congr 1; ext x; simp [mul_assoc]
  rw [hl, hr, hp.2.2 φ i]; ring

private lemma mem_gradientCoset_self (u : Space → Space) : u ∈ gradientCoset u :=
  ⟨0, by simpa using isLocalSobolevGradient_zero⟩

private lemma gradientCoset_eq_iff {u v : Space → Space} :
    gradientCoset u = gradientCoset v ↔ ∃ p : Space → ℝ, IsLocalSobolevGradient p (u - v) := by
  constructor
  · intro h
    have hu : u ∈ gradientCoset v := h ▸ mem_gradientCoset_self u
    exact hu
  · rintro ⟨p, hp⟩
    ext w
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q + p, ?_⟩
      have heq : w - v = (w - u) + (u - v) := by abel
      rw [heq]
      exact isLocalSobolevGradient_add hq hp
    · rintro ⟨q, hq⟩
      refine ⟨q + (-p), ?_⟩
      have heq : w - u = (w - v) + (-(u - v)) := by abel
      rw [heq]
      exact isLocalSobolevGradient_add hq (isLocalSobolevGradient_neg hp)

private lemma curl_eq_of_gradientCoset_eq {u v : CurlField}
    (h : gradientCoset u.field = gradientCoset v.field) : u.curl = v.curl := by
  obtain ⟨p, hp⟩ := gradientCoset_eq_iff.mp h
  have h1 : HasWeakCurl (u.field - v.field) (u.curl - v.curl) :=
    hasWeakCurl_sub u.localField v.localField u.weakCurl v.weakCurl
  have h2 : HasWeakCurl (u.field - v.field) 0 := hasWeakCurl_zero_of_grad hp
  exact sub_eq_zero.mp (hasWeakCurl_unique h1 h2)

private lemma weakDiv_zero_of_hasWeakCurl {u : Space → Space}
    {g : Lp Space 2 (volume : Measure Space)}
    (hu : LocallySquareIntegrable u) (hg : HasWeakCurl u g) (φ : Test) :
    ∫ x, ∑ i : Fin 3, (g x) i * testPartial i φ x = 0 := by
  have hint_g : ∀ i : Fin 3, Integrable (fun x => (g x) i * testPartial i φ x) volume := fun i => by
    simpa [partialTest_apply] using
      integrable_mul_test_of_memLp (memLp_coord g i) (partialTest i φ)
  rw [integral_finsetSum _ (fun i _ => hint_g i)]
  have hterm : ∀ i : Fin 3, (∫ x, (g x) i * testPartial i φ x) =
      (∫ x, (u x) (i + 1) * testPartial (i + 2) (partialTest i φ) x) -
      (∫ x, (u x) (i + 2) * testPartial (i + 1) (partialTest i φ) x) := by
    intro i
    have h1 := hg (partialTest i φ) i
    have hi1 : Integrable (fun x => (u x) (i + 1) * testPartial (i + 2) (partialTest i φ) x) volume := by
      simpa [partialTest_apply] using
        integrable_mul_test_of_lsi (lsi_coord hu (i + 1)) (partialTest (i + 2) (partialTest i φ))
    have hi2 : Integrable (fun x => (u x) (i + 2) * testPartial (i + 1) (partialTest i φ) x) volume := by
      simpa [partialTest_apply] using
        integrable_mul_test_of_lsi (lsi_coord hu (i + 2)) (partialTest (i + 1) (partialTest i φ))
    simpa [partialTest_apply, integral_sub hi1 hi2] using h1
  simp_rw [hterm, Fin.sum_univ_three]
  have hc01 : (fun x => (u x) 2 * testPartial 1 (partialTest 0 φ) x) =
      (fun x => (u x) 2 * testPartial 0 (partialTest 1 φ) x) := by
    ext x; rw [testPartial_comm]
  have hc02 : (fun x => (u x) 1 * testPartial 2 (partialTest 0 φ) x) =
      (fun x => (u x) 1 * testPartial 0 (partialTest 2 φ) x) := by
    ext x; rw [testPartial_comm]
  have hc12 : (fun x => (u x) 0 * testPartial 2 (partialTest 1 φ) x) =
      (fun x => (u x) 0 * testPartial 1 (partialTest 2 φ) x) := by
    ext x; rw [testPartial_comm]
  change ((∫ x, (u x) 1 * testPartial 2 (partialTest 0 φ) x) -
      (∫ x, (u x) 2 * testPartial 1 (partialTest 0 φ) x)) +
    ((∫ x, (u x) 2 * testPartial 0 (partialTest 1 φ) x) -
      (∫ x, (u x) 0 * testPartial 2 (partialTest 1 φ) x)) +
    ((∫ x, (u x) 0 * testPartial 1 (partialTest 2 φ) x) -
      (∫ x, (u x) 1 * testPartial 0 (partialTest 2 φ) x)) = 0
  rw [hc01, hc02, hc12]
  ring

private def DivFree : Submodule ℝ (Lp Space 2 (volume : Measure Space)) where
  carrier := {g | ∀ φ : Test, ∫ x, ∑ i : Fin 3, (g x) i * testPartial i φ x = 0}
  add_mem' {g₁ g₂} h1 h2 φ := by
    have hadd : ∀ᵐ x ∂volume, ∑ i : Fin 3, ((g₁ + g₂) x) i * testPartial i φ x =
        (∑ i : Fin 3, (g₁ x) i * testPartial i φ x) +
        (∑ i : Fin 3, (g₂ x) i * testPartial i φ x) := by
      filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hx, Pi.add_apply]; simp [add_mul]
    have hi1 : Integrable (fun x => ∑ i : Fin 3, (g₁ x) i * testPartial i φ x) volume :=
      integrable_finsetSum _ fun i _ => by
        simpa [partialTest_apply] using
          integrable_mul_test_of_memLp (memLp_coord g₁ i) (partialTest i φ)
    have hi2 : Integrable (fun x => ∑ i : Fin 3, (g₂ x) i * testPartial i φ x) volume :=
      integrable_finsetSum _ fun i _ => by
        simpa [partialTest_apply] using
          integrable_mul_test_of_memLp (memLp_coord g₂ i) (partialTest i φ)
    rw [integral_congr_ae hadd, integral_add hi1 hi2, h1 φ, h2 φ, add_zero]
  zero_mem' φ := by
    have h0 : ∀ᵐ x ∂volume, ∑ i : Fin 3, ((0 : Lp Space 2 (volume : Measure Space)) x) i *
        testPartial i φ x = 0 := by
      filter_upwards [Lp.coeFn_zero Space 2 (volume : Measure Space)] with x hx
      rw [hx]; simp
    rw [integral_congr_ae h0, integral_zero]
  smul_mem' c {g} hg φ := by
    have hsm : ∀ᵐ x ∂volume, ∑ i : Fin 3, ((c • g) x) i * testPartial i φ x =
        c * ∑ i : Fin 3, (g x) i * testPartial i φ x := by
      filter_upwards [Lp.coeFn_smul c g] with x hx
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; simp [hx, mul_assoc]
    rw [integral_congr_ae hsm, integral_const_mul, hg φ, mul_zero]

private lemma DivFree_isClosed : IsClosed (DivFree : Set (Lp Space 2 (volume : Measure Space))) := by
  have hEq : (DivFree : Set (Lp Space 2 (volume : Measure Space))) =
      ⋂ φ : Test, {g | ∫ x, ∑ i : Fin 3, (g x) i * testPartial i φ x = 0} := by
    ext g; simp [DivFree]
  rw [hEq]
  refine isClosed_iInter fun φ => ?_
  let gradφ_fn : Space → Space := fun x => WithLp.toLp 2 (fun i => testPartial i φ x)
  have hgrad_mem : MemLp gradφ_fn 2 (volume : Measure Space) := by
    have hcont : Continuous gradφ_fn := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      have : (fun x => testPartial i φ x) = ⇑(partialTest i φ) := by ext x; exact (partialTest_apply i φ x).symm
      rw [this]; exact (partialTest i φ).continuous
    have hsupp : HasCompactSupport gradφ_fn := by
      refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport ?_
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      by_contra hnot
      apply hx
      ext i
      have h0 : partialTest i φ x = 0 := by
        by_contra hne
        have hsub : tsupport (⇑(partialTest i φ)) ⊆ tsupport (⇑φ) := by
          have h1 : Function.support (⇑(partialTest i φ)) ⊆ tsupport (⇑φ) := by
            intro y hy
            have hy' : fderiv ℝ (⇑φ) y (EuclideanSpace.single i 1) ≠ 0 := by
              rwa [Function.mem_support, partialTest_apply] at hy
            have hfne : fderiv ℝ (⇑φ) y ≠ 0 := fun h0 => hy' (by simp [h0])
            exact support_fderiv_subset ℝ hfne
          exact closure_minimal h1 isClosed_closure
        exact hnot (hsub (subset_tsupport _ hne))
      simpa [gradφ_fn, partialTest_apply] using h0
    exact hcont.memLp_of_hasCompactSupport hsupp
  let gradφ : Lp Space 2 (volume : Measure Space) := hgrad_mem.toLp gradφ_fn
  have hinner : ∀ g : Lp Space 2 (volume : Measure Space),
      (∫ x, ∑ i : Fin 3, (g x) i * testPartial i φ x) = @inner ℝ _ _ g gradφ := by
    intro g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_mem.coeFn_toLp] with x hx
    rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, gradφ_fn]
    apply Finset.sum_congr rfl; intro i _; ring
  have hcont_fn : Continuous (fun g : Lp Space 2 (volume : Measure Space) =>
      ∫ x, ∑ i : Fin 3, (g x) i * testPartial i φ x) := by
    simp_rw [hinner]
    exact continuous_id.inner continuous_const
  exact isClosed_eq hcont_fn continuous_const

private lemma norm_Lp_eq_sqrt_integral (g : Lp Space 2 (volume : Measure Space)) :
    ‖g‖ = Real.sqrt (∫ x, ‖g x‖ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, L2.inner_def]
  congr 1; congr 1; ext x
  exact real_inner_self_eq_norm_sq (g x)

/-! Part 3: Surjectivity onto DivFree via Fourier transform low/high frequency split -/

open scoped FourierTransform ComplexInnerProductSpace

private noncomputable def eVec (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

private noncomputable def testToSchwartzC (φ : Test) : SchwartzMap Space ℂ :=
  (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

private lemma testToSchwartzC_apply (φ : Test) (x : Space) :
    testToSchwartzC φ x = (φ x : ℂ) := rfl

private lemma testToSchwartzC_lineDeriv (i : Fin 3) (φ : Test) (x : Space) :
    LineDeriv.lineDerivOp (eVec i) (testToSchwartzC φ) x =
      (testPartial i φ x : ℂ) := by
  change fderiv ℝ (fun y => Complex.ofRealCLM (φ y)) x (eVec i) = _
  have hd : HasFDerivAt (fun y => Complex.ofRealCLM (φ y))
      (Complex.ofRealCLM.comp (fderiv ℝ (⇑φ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  rw [hd.fderiv]
  rfl

private lemma fourier_star_real_schwartz (φ : Test) (ξ : Space) :
    star (𝓕 (testToSchwartzC φ) ξ) = 𝓕⁻ (testToSchwartzC φ) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq, Real.fourierInv_eq]
  rw [Complex.star_def, ← integral_conj]
  congr 1; ext x
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
    testToSchwartzC_apply, Complex.conj_ofReal]
  congr 1
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, map_ofNat]

private lemma fourier_pairing_L2_real (h : Lp ℂ 2 (volume : Measure Space)) (φ : Test) :
    (∫ x, h x * (φ x : ℂ)) = ∫ ξ, (𝓕 h) ξ * 𝓕⁻ (testToSchwartzC φ) ξ := by
  let ψ := testToSchwartzC φ
  have h1 : (∫ x, h x * (φ x : ℂ)) = ⟪ψ.toLp 2, h⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
    rw [hx, RCLike.inner_apply']
    simp [ψ, testToSchwartzC_apply, Complex.conj_ofReal, mul_comm]
  rw [h1, ← Lp.inner_fourier_eq, SchwartzMap.toLp_fourier_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume] with ξ hξ
  rw [hξ, RCLike.inner_apply']
  change star (𝓕 (testToSchwartzC φ) ξ) * (𝓕 h) ξ = _
  rw [fourier_star_real_schwartz, mul_comm]

private lemma fourierInv_pairing_L2_real (hHat : Lp ℂ 2 (volume : Measure Space)) (φ : Test) :
    (∫ x, (𝓕⁻ hHat) x * (φ x : ℂ)) = ∫ ξ, hHat ξ * 𝓕⁻ (testToSchwartzC φ) ξ := by
  have h := fourier_pairing_L2_real (𝓕⁻ hHat) φ
  rwa [FourierTransform.fourier_fourierInv_eq] at h

private lemma fourierInv_pairing_L1_real {f : Space → ℂ} (hf : Integrable f volume) (φ : Test) :
    (∫ x, (𝓕⁻ f x) * (φ x : ℂ)) = ∫ ξ, f ξ * 𝓕⁻ (testToSchwartzC φ) ξ := by
  have hφ : Integrable (fun x => (φ x : ℂ)) volume := (testToSchwartzC φ).integrable (μ := volume)
  have hL : Continuous (fun p : Space × Space => (-innerₗ Space) p.1 p.2) := by
    change Continuous (fun p : Space × Space => -@inner ℝ Space _ p.1 p.2)
    exact continuous_inner.neg
  have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip (V := Space) (W := Space)
    (e := Real.fourierChar) (μ := volume) (ν := volume) (L := -innerₗ Space)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hL hf hφ
  have hlhs : (∫ x, (𝓕⁻ f x) * (φ x : ℂ)) =
      ∫ x, ContinuousLinearMap.mul ℂ ℂ
        (VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Space) f x) (φ x : ℂ) := by
    rfl
  have hrhs : (∫ ξ, f ξ * 𝓕⁻ (testToSchwartzC φ) ξ) =
      ∫ ξ, ContinuousLinearMap.mul ℂ ℂ (f ξ)
        (VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Space).flip
          (fun x => (φ x : ℂ)) ξ) := by
    congr 1; funext ξ
    simp [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, VectorFourier.fourierIntegral,
      testToSchwartzC_apply, real_inner_comm]
  rw [hlhs, hrhs]
  exact hflip

private lemma weakDiv_zero_complex_test {g : Lp Space 2 (volume : Measure Space)} (hg : g ∈ DivFree)
    (f : Space → ℂ) (hf_diff : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    (∫ x, ∑ i : Fin 3, ((g x) i : ℂ) * fderiv ℝ f x (eVec i)) = 0 := by
  let fRe : Test := TestFunction.mk (⇑Complex.reCLM ∘ f)
    (Complex.reCLM.contDiff.comp hf_diff) (hf_supp.comp_left Complex.zero_re) (Set.subset_univ _)
  let fIm : Test := TestFunction.mk (⇑Complex.imCLM ∘ f)
    (Complex.imCLM.contDiff.comp hf_diff) (hf_supp.comp_left Complex.zero_im) (Set.subset_univ _)
  have hre_deriv : ∀ (i : Fin 3) (x : Space),
      (fderiv ℝ f x (eVec i)).re = testPartial i fRe x := by
    intro i x
    have hd := Complex.reCLM.hasFDerivAt.comp x (hf_diff.differentiable (by simp)).differentiableAt.hasFDerivAt
    change (Complex.reCLM.comp (fderiv ℝ f x)) (eVec i) = fderiv ℝ (⇑Complex.reCLM ∘ f) x (eVec i)
    rw [hd.fderiv]
  have him_deriv : ∀ (i : Fin 3) (x : Space),
      (fderiv ℝ f x (eVec i)).im = testPartial i fIm x := by
    intro i x
    have hd := Complex.imCLM.hasFDerivAt.comp x (hf_diff.differentiable (by simp)).differentiableAt.hasFDerivAt
    change (Complex.imCLM.comp (fderiv ℝ f x)) (eVec i) = fderiv ℝ (⇑Complex.imCLM ∘ f) x (eVec i)
    rw [hd.fderiv]
  have hint_fn : ∀ i : Fin 3, Integrable (fun x => ((g x) i : ℂ) * fderiv ℝ f x (eVec i)) volume := by
    intro i
    have hsplit : (fun x => ((g x) i : ℂ) * fderiv ℝ f x (eVec i)) =
        fun x => (((g x) i * testPartial i fRe x : ℝ) : ℂ) +
          Complex.I * (((g x) i * testPartial i fIm x : ℝ) : ℂ) := by
      ext x
      apply Complex.ext
      · simp [hre_deriv i x]
      · simp [him_deriv i x]
    rw [hsplit]
    have h1 : Integrable (fun x => (g x) i * testPartial i fRe x) volume := by
      simpa [partialTest_apply] using integrable_mul_test_of_memLp (memLp_coord g i) (partialTest i fRe)
    have h2 : Integrable (fun x => (g x) i * testPartial i fIm x) volume := by
      simpa [partialTest_apply] using integrable_mul_test_of_memLp (memLp_coord g i) (partialTest i fIm)
    exact (Complex.ofRealCLM.integrable_comp h1).add
      ((Complex.ofRealCLM.integrable_comp h2).const_mul Complex.I)
  have hint_sum : Integrable (fun x => ∑ i : Fin 3, ((g x) i : ℂ) * fderiv ℝ f x (eVec i)) volume :=
    integrable_finsetSum _ fun i _ => hint_fn i
  apply Complex.ext
  · rw [Complex.zero_re]
    have hre_eq : (∫ x, (∑ i : Fin 3, ((g x) i : ℂ) * fderiv ℝ f x (eVec i)).re) =
        (∫ x, ∑ i : Fin 3, ((g x) i : ℂ) * fderiv ℝ f x (eVec i)).re :=
      Complex.reCLM.integral_comp_comm hint_sum
    rw [← hre_eq]
    have hfun : (fun x => (∑ i : Fin 3, ((g x) i : ℂ) * fderiv ℝ f x (eVec i)).re) =
        fun x => ∑ i : Fin 3, (g x) i * testPartial i fRe x := by
      ext x; rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _; simp [hre_deriv i x]
    rw [hfun]; exact hg fRe
  · rw [Complex.zero_im]
    have him_eq : (∫ x, (∑ i : Fin 3, ((g x) i : ℂ) * fderiv ℝ f x (eVec i)).im) =
        (∫ x, ∑ i : Fin 3, ((g x) i : ℂ) * fderiv ℝ f x (eVec i)).im :=
      Complex.imCLM.integral_comp_comm hint_sum
    rw [← him_eq]
    have hfun : (fun x => (∑ i : Fin 3, ((g x) i : ℂ) * fderiv ℝ f x (eVec i)).im) =
        fun x => ∑ i : Fin 3, (g x) i * testPartial i fIm x := by
      ext x; rw [Complex.im_sum]
      apply Finset.sum_congr rfl; intro i _; simp [him_deriv i x]
    rw [hfun]; exact hg fIm

private lemma weakDiv_zero_schwartz {g : Lp Space 2 (volume : Measure Space)} (hg : g ∈ DivFree)
    (η : SchwartzMap Space ℂ) :
    (∫ x, ∑ i : Fin 3, ((g x) i : ℂ) * LineDeriv.lineDerivOp (eVec i) η x) = 0 := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb_diff : ContDiff ℝ ∞ (⇑b) := b.contDiff
  have hb_supp : HasCompactSupport (⇑b) := b.hasCompactSupport
  have hfb_cont : Continuous (fun y => ‖fderiv ℝ (⇑b) y‖) :=
    continuous_norm.comp (hb_diff.continuous_fderiv (by simp))
  have hfb_supp : HasCompactSupport (fun y => ‖fderiv ℝ (⇑b) y‖) :=
    (hb_supp.fderiv ℝ).norm
  obtain ⟨Mb, hMb⟩ := hfb_cont.bounded_above_of_compact_support hfb_supp
  have hMb_nn : 0 ≤ Mb := le_trans (norm_nonneg _) (hMb 0)
  let χ : ℕ → Space → ℝ := fun n x => b (((n : ℝ) + 1)⁻¹ • x)
  have hχ_diff : ∀ n, ContDiff ℝ ∞ (χ n) := fun n =>
    hb_diff.comp (contDiff_id.const_smul (((n : ℝ) + 1)⁻¹))
  have hχ_supp : ∀ n, HasCompactSupport (χ n) := fun n => by
    have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact hb_supp.comp_smul hne
  have hχ_fderiv : ∀ n x, HasFDerivAt (χ n)
      (((n : ℝ) + 1)⁻¹ • fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x)) x := by
    intro n x
    have h1 := (hb_diff.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := ((n : ℝ) + 1)⁻¹ • x)
    have h2 : HasFDerivAt (fun y : Space => ((n : ℝ) + 1)⁻¹ • y)
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
      (hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹)
    have hcomp := h1.comp x h2
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  let F : ℕ → Space → ℂ := fun n x =>
    ∑ i : Fin 3, ((g x) i : ℂ) * fderiv ℝ (fun y => (χ n y : ℂ) * η y) x (eVec i)
  have hF_zero : ∀ n, ∫ x, F n x = 0 := by
    intro n
    refine weakDiv_zero_complex_test hg (fun y => (χ n y : ℂ) * η y) ?_ ?_
    · exact (Complex.ofRealCLM.contDiff.comp (hχ_diff n)).mul (η.smooth ⊤)
    · exact ((hχ_supp n).comp_left Complex.ofReal_zero).mul_right
  have hF_deriv_eq : ∀ n x (i : Fin 3),
      fderiv ℝ (fun y => (χ n y : ℂ) * η y) x (eVec i) =
        (χ n x : ℂ) * LineDeriv.lineDerivOp (eVec i) η x +
        ((((n : ℝ) + 1)⁻¹ * fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x) (eVec i) : ℝ) : ℂ) * η x := by
    intro n x i
    have hd1 : HasFDerivAt (fun y => (χ n y : ℂ))
        (Complex.ofRealCLM.comp (((n : ℝ) + 1)⁻¹ • fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hχ_fderiv n x)
    have hd2 : HasFDerivAt (⇑η) (fderiv ℝ (⇑η) x) x := η.differentiableAt.hasFDerivAt
    have hmul := hd1.mul hd2
    change (fderiv ℝ ((fun y => (χ n y : ℂ)) * ⇑η) x) (eVec i) = _
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    change (χ n x : ℂ) * LineDeriv.lineDerivOp (eVec i) η x +
      η x * ((((n : ℝ) + 1)⁻¹ * fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x) (eVec i) : ℝ) : ℂ) = _
    ring
  let bound : Space → ℝ := fun x =>
    ∑ i : Fin 3, ‖(g x) i‖ * (‖LineDeriv.lineDerivOp (eVec i) η x‖ + Mb * ‖η x‖)
  have hbound_int : Integrable bound volume := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hgi : MemLp (fun x => ‖(g x) i‖) 2 volume := (memLp_coord g i).norm
    have hdη : MemLp (fun x => ‖LineDeriv.lineDerivOp (eVec i) η x‖) 2 volume :=
      (LineDeriv.lineDerivOp (eVec i) η).memLp 2 volume |>.norm
    have hη2 : MemLp (fun x => Mb * ‖η x‖) 2 volume := ((η.memLp 2 volume).norm).const_mul Mb
    exact hgi.integrable_mul (hdη.add hη2)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    have h1 := Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (memLp_coord g i).1
    have h2 : Continuous (fun x => fderiv ℝ (fun y => (χ n y : ℂ) * η y) x (eVec i)) := by
      have hcd : ContDiff ℝ ∞ (fun y => (χ n y : ℂ) * η y) :=
        (Complex.ofRealCLM.contDiff.comp (hχ_diff n)).mul (η.smooth ⊤)
      exact (ContinuousLinearMap.apply ℝ ℂ (eVec i)).continuous.comp
        (hcd.continuous_fderiv (by simp))
    exact h1.mul h2.aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := by
    intro n
    refine Filter.Eventually.of_forall fun x => ?_
    calc ‖F n x‖ ≤ ∑ i : Fin 3, ‖((g x) i : ℂ) *
            fderiv ℝ (fun y => (χ n y : ℂ) * η y) x (eVec i)‖ := norm_sum_le _ _
      _ ≤ bound x := by
          apply Finset.sum_le_sum; intro i _
          rw [norm_mul, Complex.norm_real, hF_deriv_eq n x i]
          gcongr
          calc ‖(χ n x : ℂ) * LineDeriv.lineDerivOp (eVec i) η x +
                ((((n : ℝ) + 1)⁻¹ * fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x)
                  (eVec i) : ℝ) : ℂ) * η x‖
              ≤ ‖(χ n x : ℂ) * LineDeriv.lineDerivOp (eVec i) η x‖ +
                ‖((((n : ℝ) + 1)⁻¹ * fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x)
                  (eVec i) : ℝ) : ℂ) * η x‖ := norm_add_le _ _
            _ ≤ ‖LineDeriv.lineDerivOp (eVec i) η x‖ + Mb * ‖η x‖ := by
                apply add_le_add
                · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.nonneg' _)]
                  exact mul_le_of_le_one_left (norm_nonneg _) (b.le_one)
                · rw [norm_mul, Complex.norm_real]
                  gcongr
                  have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
                  have h1 : ‖fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x) (eVec i)‖ ≤
                      ‖fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x)‖ := by
                    have := (fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x)).le_opNorm (eVec i)
                    simpa [eVec, PiLp.norm_single] using this
                  have h2 : ‖fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x)‖ ≤ Mb := by simpa using hMb _
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
                  calc ((n : ℝ) + 1)⁻¹ * |fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x) (eVec i)|
                      ≤ 1 * Mb := mul_le_mul hinv (le_trans h1 h2) (abs_nonneg _) zero_le_one
                    _ = Mb := one_mul _
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop
      (𝓝 (∑ i : Fin 3, ((g x) i : ℂ) * LineDeriv.lineDerivOp (eVec i) η x)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hlt : ‖((n : ℝ) + 1)⁻¹ • x‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity), mul_one]
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hχ1 : χ n x = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hlt)
    have hχ_ev : χ n =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {y : Space | ‖((n : ℝ) + 1)⁻¹ • y‖ < 1} :=
        isOpen_lt (continuous_norm.comp (continuous_id.const_smul (((n : ℝ) + 1)⁻¹))) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hy)
    have hder0 : fderiv ℝ (χ n) x = 0 := by
      rw [hχ_ev.fderiv_eq]; simp
    have hfb0 : fderiv ℝ (⇑b) (((n : ℝ) + 1)⁻¹ • x) = 0 := by
      have h1 := (hχ_fderiv n x).fderiv
      rw [hder0] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero (by positivity))
    dsimp [F]
    apply Finset.sum_congr rfl; intro i _
    rw [hF_deriv_eq n x i, hχ1, hfb0]
    simp
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  simp_rw [hF_zero] at htend
  exact (tendsto_nhds_unique tendsto_const_nhds htend).symm

private lemma fourier_div_zero_ae {g : Lp Space 2 (volume : Measure Space)} (hg : g ∈ DivFree) :
    let gC : Fin 3 → Lp ℂ 2 (volume : Measure Space) :=
      fun i => (Complex.ofRealCLM.comp_memLp' (memLp_coord g i)).toLp _
    let gHat : Fin 3 → Lp ℂ 2 (volume : Measure Space) := fun i => 𝓕 (gC i)
    ∀ᵐ ξ ∂volume, ∑ i : Fin 3, (ξ i : ℂ) * gHat i ξ = 0 := by
  intro gC gHat
  have hstar_ae : ∀ᵐ ξ ∂volume, ∑ i : Fin 3, (ξ i : ℂ) * star (gHat i ξ) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ ?_
    · refine locallyIntegrable_finsetSum _ fun i _ => ?_
      have h1 : LocallySquareIntegrable (fun ξ : Space => (ξ i : ℂ)) :=
        lsi_of_continuous (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
      have h2 : LocallySquareIntegrable (fun ξ : Space => star (gHat i ξ)) :=
        fun K hK => (Lp.memLp (gHat i)).restrict K |>.star
      intro x
      refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
      exact (h1 _ (isCompact_closedBall x 1)).integrable_mul (h2 _ (isCompact_closedBall x 1))
    · intro ψ hψ_diff hψ_supp
      let φ : Test := TestFunction.mk ψ (by simpa using hψ_diff) hψ_supp (Set.subset_univ _)
      let φS : SchwartzMap Space ℂ := testToSchwartzC φ
      let η : SchwartzMap Space ℂ := 𝓕⁻ φS
      have h0 := weakDiv_zero_schwartz hg η
      have hterm : ∀ i : Fin 3,
          (∫ x, ((g x) i : ℂ) * LineDeriv.lineDerivOp (eVec i) η x) =
            (2 * Real.pi * Complex.I) * ∫ ξ, (ψ ξ : ℂ) * ((ξ i : ℂ) * star (gHat i ξ)) := by
        intro i
        let dη : SchwartzMap Space ℂ := LineDeriv.lineDerivOp (eVec i) η
        have h1 : (∫ x, ((g x) i : ℂ) * dη x) = ⟪gC i, dη.toLp 2⟫ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(Complex.ofRealCLM.comp_memLp' (memLp_coord g i)).coeFn_toLp,
            dη.coeFn_toLp 2 volume] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply']
          simp [Complex.conj_ofReal]
        rw [h1, ← Lp.inner_fourier_eq, SchwartzMap.toLp_fourier_eq, L2.inner_def]
        have hf_dη : 𝓕 dη = (2 * Real.pi * Complex.I) •
            SchwartzMap.smulLeftCLM ℂ (fun ξ => @inner ℝ Space _ ξ (eVec i)) φS := by
          dsimp [dη, η]
          rw [SchwartzMap.fourier_lineDerivOp_eq, FourierTransform.fourier_fourierInv_eq]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(𝓕 dη).coeFn_toLp 2 volume] with ξ hξ
        rw [hξ, hf_dη, RCLike.inner_apply']
        have htemp : Function.HasTemperateGrowth (fun ξ : Space => @inner ℝ Space _ ξ (eVec i)) := by
          fun_prop
        rw [smul_apply, SchwartzMap.smulLeftCLM_apply htemp]
        simp only [smul_eq_mul, eVec, EuclideanSpace.inner_single_right, one_mul,
          φS, testToSchwartzC_apply, φ]
        change star (gHat i ξ) * ((2 * ↑Real.pi * Complex.I) * ((ξ i : ℂ) * (ψ ξ : ℂ))) = _
        ring
      have hint_i : ∀ i : Fin 3, Integrable (fun x => ((g x) i : ℂ) *
          LineDeriv.lineDerivOp (eVec i) η x) volume := fun i =>
        (Complex.ofRealCLM.comp_memLp' (memLp_coord g i)).integrable_mul
          ((LineDeriv.lineDerivOp (eVec i) η).memLp 2 volume)
      have hint_ξ : ∀ i : Fin 3, Integrable (fun ξ => (ψ ξ : ℂ) * ((ξ i : ℂ) * star (gHat i ξ))) volume := by
        intro i
        have h1 : MemLp (fun ξ : Space => (ψ ξ : ℂ) * (ξ i : ℂ)) 2 volume := by
          have hcont : Continuous (fun ξ : Space => (ψ ξ : ℂ) * (ξ i : ℂ)) :=
            (Complex.continuous_ofReal.comp hψ_diff.continuous).mul
              (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
          exact hcont.memLp_of_hasCompactSupport ((hψ_supp.comp_left Complex.ofReal_zero).mul_right)
        have h2 : MemLp (fun ξ : Space => star (gHat i ξ)) 2 volume := (Lp.memLp (gHat i)).star
        exact (h1.integrable_mul h2).congr (Filter.Eventually.of_forall fun ξ => by
          change ((ψ ξ : ℂ) * (ξ i : ℂ)) * star (gHat i ξ) = _
          rw [mul_assoc])
      rw [integral_finsetSum _ fun i _ => hint_i i] at h0
      simp_rw [hterm, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hint_ξ i] at h0
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hzero_int : (∫ ξ, ∑ i : Fin 3, (ψ ξ : ℂ) * ((ξ i : ℂ) * star (gHat i ξ))) = 0 :=
        (mul_eq_zero.mp h0).resolve_left h2pi
      rw [← hzero_int]
      congr 1; ext ξ
      rw [← Finset.mul_sum]
      simp [Complex.real_smul]
  filter_upwards [hstar_ae] with ξ hξ
  have hconj := congrArg (starRingEnd ℂ) hξ
  simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.star_def, starRingEnd_self_apply, map_zero] at hconj
  exact hconj

private lemma exists_curl_of_weakDiv_zero (g : Lp Space 2 (volume : Measure Space))
    (hg : g ∈ DivFree) : ∃ u : CurlField, u.curl = g := by
  let gC : Fin 3 → Lp ℂ 2 (volume : Measure Space) :=
    fun i => (Complex.ofRealCLM.comp_memLp' (memLp_coord g i)).toLp _
  let gHat : Fin 3 → Lp ℂ 2 (volume : Measure Space) := fun i => 𝓕 (gC i)
  have hdiv : ∀ᵐ ξ ∂volume, ∑ i : Fin 3, (ξ i : ℂ) * gHat i ξ = 0 := fourier_div_zero_ae hg
  let uHat : Fin 3 → Space → ℂ := fun i ξ =>
    if ξ = 0 then 0
    else (Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) *
      ((ξ (i + 1) : ℂ) * gHat (i + 2) ξ - (ξ (i + 2) : ℂ) * gHat (i + 1) ξ)
  let uHatLow : Fin 3 → Space → ℂ := fun i ξ => if ‖ξ‖ < 1 then uHat i ξ else 0
  let uHatHigh : Fin 3 → Space → ℂ := fun i ξ => if 1 ≤ ‖ξ‖ then uHat i ξ else 0
  have huHat_meas : ∀ i : Fin 3, AEStronglyMeasurable (uHat i) volume := by
    intro i
    have hcoeff : Measurable (fun ξ : Space => Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
      fun_prop
    have hcross : AEStronglyMeasurable (fun ξ : Space =>
        (ξ (i + 1) : ℂ) * gHat (i + 2) ξ - (ξ (i + 2) : ℂ) * gHat (i + 1) ξ) volume :=
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (i + 1)).continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (gHat (i + 2)))).sub
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (i + 2)).continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (gHat (i + 1))))
    have hprod : AEStronglyMeasurable (fun ξ : Space =>
        (Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) *
          ((ξ (i + 1) : ℂ) * gHat (i + 2) ξ - (ξ (i + 2) : ℂ) * gHat (i + 1) ξ)) volume :=
      hcoeff.aestronglyMeasurable.mul hcross
    have heq : uHat i = Set.indicator ({0} : Set Space)ᶜ (fun ξ : Space =>
        (Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) *
          ((ξ (i + 1) : ℂ) * gHat (i + 2) ξ - (ξ (i + 2) : ℂ) * gHat (i + 1) ξ)) := by
      ext ξ; by_cases h0 : ξ = 0 <;> simp [uHat, h0]
    rw [heq]
    exact hprod.indicator (measurableSet_singleton 0).compl
  have huHat_norm : ∀ (i : Fin 3) (ξ : Space),
      ‖uHat i ξ‖ ≤ (2 * Real.pi)⁻¹ * ‖ξ‖⁻¹ * (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖) := by
    intro i ξ
    dsimp [uHat]
    split_ifs with h0
    · subst h0; simp
    · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
      have hden : ‖2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)‖ = 2 * Real.pi * ‖ξ‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (sq_nonneg ‖ξ‖)]
      rw [norm_mul, norm_div, Complex.norm_I, hden]
      have hcross : ‖(ξ (i + 1) : ℂ) * gHat (i + 2) ξ - (ξ (i + 2) : ℂ) * gHat (i + 1) ξ‖ ≤
          ‖ξ‖ * (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖) := by
        calc _ ≤ ‖(ξ (i + 1) : ℂ) * gHat (i + 2) ξ‖ + ‖(ξ (i + 2) : ℂ) * gHat (i + 1) ξ‖ := norm_sub_le _ _
          _ = |ξ (i + 1)| * ‖gHat (i + 2) ξ‖ + |ξ (i + 2)| * ‖gHat (i + 1) ξ‖ := by
              simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖ξ‖ * ‖gHat (i + 2) ξ‖ + ‖ξ‖ * ‖gHat (i + 1) ξ‖ := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (i + 1)) (norm_nonneg _)
              · exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (i + 2)) (norm_nonneg _)
          _ = ‖ξ‖ * (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖) := by ring
      calc 1 / (2 * Real.pi * ‖ξ‖ ^ 2) *
            ‖(ξ (i + 1) : ℂ) * gHat (i + 2) ξ - (ξ (i + 2) : ℂ) * gHat (i + 1) ξ‖
          ≤ 1 / (2 * Real.pi * ‖ξ‖ ^ 2) * (‖ξ‖ * (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖)) :=
            mul_le_mul_of_nonneg_left hcross (by positivity)
        _ = (2 * Real.pi)⁻¹ * ‖ξ‖⁻¹ * (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖) := by
            field_simp [Real.pi_ne_zero, hpos.ne']
  -- Low frequency: uHatLow i is integrable via integrableOn_ball_of_norm_le_rpow (2 < 3 = dim R^3)!
  have hinv_memLp : MemLp (Set.indicator (Metric.ball (0 : Space) 1) (fun ξ : Space => ‖ξ‖⁻¹)) 2 volume := by
    have hball_int : IntegrableOn (fun ξ : Space => ‖ξ‖⁻¹ ^ 2) (Metric.ball (0 : Space) 1) volume := by
      have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
      refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by omega) (by norm_num [hdim]) ?_ ?_
      · refine ae_restrict_of_forall_mem measurableSet_ball fun ξ _ => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
        by_cases h0 : ξ = 0
        · subst h0; simp
        · rw [Real.rpow_neg (norm_nonneg ξ), inv_pow]
          exact le_of_eq (by rw [Real.rpow_two])
      · fun_prop
    have hmeas : AEStronglyMeasurable (Set.indicator (Metric.ball (0 : Space) 1) (fun ξ : Space => ‖ξ‖⁻¹)) volume :=
      (continuous_norm.measurable.inv.aestronglyMeasurable).indicator measurableSet_ball
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hsq : (fun ξ : Space => ‖Set.indicator (Metric.ball (0 : Space) 1) (fun ξ : Space => ‖ξ‖⁻¹) ξ‖ ^ 2) =
        Set.indicator (Metric.ball (0 : Space) 1) (fun ξ : Space => ‖ξ‖⁻¹ ^ 2) := by
      ext ξ; by_cases h : ξ ∈ Metric.ball (0 : Space) 1 <;> simp [h]
    rw [hsq, integrable_indicator_iff measurableSet_ball]
    exact hball_int
  have huLow_meas : ∀ i : Fin 3, AEStronglyMeasurable (uHatLow i) volume := fun i => by
    have heq : uHatLow i = Set.indicator {ξ : Space | ‖ξ‖ < 1} (uHat i) := by
      ext ξ; by_cases h : ‖ξ‖ < 1 <;> simp [uHatLow, h]
    rw [heq]
    exact (huHat_meas i).indicator (isOpen_lt continuous_norm continuous_const).measurableSet
  have huHigh_meas : ∀ i : Fin 3, AEStronglyMeasurable (uHatHigh i) volume := fun i => by
    have heq : uHatHigh i = Set.indicator {ξ : Space | (1 : ℝ) ≤ ‖ξ‖} (uHat i) := by
      ext ξ; by_cases h : (1 : ℝ) ≤ ‖ξ‖ <;> simp [uHatHigh, h]
    rw [heq]
    exact (huHat_meas i).indicator (isClosed_le continuous_const continuous_norm).measurableSet
  have huLow_int : ∀ i : Fin 3, Integrable (uHatLow i) volume := by
    intro i
    have hdom : Integrable (fun ξ : Space =>
        (2 * Real.pi)⁻¹ * (Set.indicator (Metric.ball (0 : Space) 1) (fun ξ : Space => ‖ξ‖⁻¹) ξ *
          (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖))) volume :=
      (hinv_memLp.integrable_mul ((Lp.memLp (gHat (i + 1))).norm.add (Lp.memLp (gHat (i + 2))).norm)).const_mul _
    refine hdom.mono' (huLow_meas i) ?_
    refine Filter.Eventually.of_forall fun ξ => ?_
    dsimp [uHatLow]
    split_ifs with hlt
    · have hmem : ξ ∈ Metric.ball (0 : Space) 1 := by rwa [Metric.mem_ball, dist_zero_right]
      rw [Set.indicator_of_mem hmem, ← mul_assoc]
      exact huHat_norm i ξ
    · rw [norm_zero]
      have : 0 ≤ Set.indicator (Metric.ball (0 : Space) 1) (fun ξ : Space => ‖ξ‖⁻¹) ξ :=
        Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) _
      positivity
  -- High frequency: uHatHigh i is in L^2!
  have huHigh_mem : ∀ i : Fin 3, MemLp (uHatHigh i) 2 volume := by
    intro i
    have hdom : MemLp (fun ξ : Space => (2 * Real.pi)⁻¹ * (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖)) 2 volume :=
      ((Lp.memLp (gHat (i + 1))).norm.add (Lp.memLp (gHat (i + 2))).norm).const_mul _
    refine hdom.mono' (huHigh_meas i) ?_
    refine Filter.Eventually.of_forall fun ξ => ?_
    dsimp [uHatHigh]
    split_ifs with hge
    · have hinv : ‖ξ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      calc ‖uHat i ξ‖ ≤ (2 * Real.pi)⁻¹ * ‖ξ‖⁻¹ * (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖) := huHat_norm i ξ
        _ ≤ (2 * Real.pi)⁻¹ * 1 * (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖) := by
            have : 0 ≤ ‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
            gcongr
        _ = (2 * Real.pi)⁻¹ * (‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖) := by ring
    · rw [norm_zero]
      have : 0 ≤ ‖gHat (i + 1) ξ‖ + ‖gHat (i + 2) ξ‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      positivity
  -- Assemble u = Re(uLow + uHigh)
  let uLow : Fin 3 → Space → ℂ := fun i => 𝓕⁻ (uHatLow i)
  let uHighLp : Fin 3 → Lp ℂ 2 (volume : Measure Space) := fun i => 𝓕⁻ ((huHigh_mem i).toLp (uHatHigh i))
  let u : Space → Space := fun x => WithLp.toLp 2 (fun i => (uLow i x + uHighLp i x).re)
  have huLow_cont : ∀ i : Fin 3, Continuous (uLow i) := fun i => by
    have hL : Continuous (fun p : Space × Space => (-innerₗ Space) p.1 p.2) := by
      change Continuous (fun p : Space × Space => -@inner ℝ Space _ p.1 p.2)
      exact continuous_inner.neg
    have hc := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL (huLow_int i)
    refine hc.congr fun x => ?_
    simp [uLow, Real.fourierInv_eq, VectorFourier.fourierIntegral]
  have hu_lsi : LocallySquareIntegrable u := by
    intro K hK
    have hcoord : ∀ i : Fin 3, MemLp (fun x => (uLow i x + uHighLp i x).re) 2 (volume.restrict K) := fun i =>
      Complex.reCLM.comp_memLp' ((lsi_of_continuous (huLow_cont i) K hK).add ((Lp.memLp (uHighLp i)).restrict K))
    have hmeas : AEStronglyMeasurable u (volume.restrict K) := by
      have hu_eq : u = fun x => ∑ i : Fin 3, (uLow i x + uHighLp i x).re • eVec i := by
        ext x j
        simp [u, eVec, Pi.single_apply]
      rw [hu_eq]
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hcoord i).1.smul_const (eVec i)
    have hsum : MemLp (fun x => ∑ i : Fin 3, ‖(uLow i x + uHighLp i x).re‖) 2 (volume.restrict K) :=
      memLp_finsetSum _ fun i _ => (hcoord i).norm
    refine hsum.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    have hle : ‖u x‖ ≤ ∑ i : Fin 3, ‖(uLow i x + uHighLp i x).re‖ := by
      calc ‖u x‖ = Real.sqrt (∑ i : Fin 3, ‖(uLow i x + uHighLp i x).re‖ ^ 2) := by
            rw [EuclideanSpace.norm_eq]
        _ ≤ ∑ i : Fin 3, ‖(uLow i x + uHighLp i x).re‖ := by
            refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
            rw [Fin.sum_univ_three, Fin.sum_univ_three]
            nlinarith [norm_nonneg ((uLow 0 x + uHighLp 0 x).re),
              norm_nonneg ((uLow 1 x + uHighLp 1 x).re),
              norm_nonneg ((uLow 2 x + uHighLp 2 x).re)]
    exact hle
  -- Verify HasWeakCurl u g!
  have hu_curl : HasWeakCurl u g := by
    intro φ i
    have hpair : ∀ j k : Fin 3,
        (∫ x, (uLow j x + uHighLp j x) * (testPartial k φ x : ℂ)) =
          ∫ ξ, uHat j ξ * (-(2 * (Real.pi : ℂ) * Complex.I * (ξ k : ℂ)) * 𝓕⁻ (testToSchwartzC φ) ξ) := by
      intro j k
      let dφ : Test := partialTest k φ
      have hlow := fourierInv_pairing_L1_real (huLow_int j) dφ
      have hhigh := fourierInv_pairing_L2_real ((huHigh_mem j).toLp (uHatHigh j)) dφ
      have hi_low : Integrable (fun x => uLow j x * (testPartial k φ x : ℂ)) volume := by
        have h1 : MemLp (uLow j) 2 (volume.restrict (tsupport (⇑dφ))) :=
          lsi_of_continuous (huLow_cont j) _ dφ.hasCompactSupport
        have h2 : MemLp (fun x => (dφ x : ℂ)) 2 (volume.restrict (tsupport (⇑dφ))) :=
          lsi_of_continuous (Complex.continuous_ofReal.comp dφ.continuous) _ dφ.hasCompactSupport
        have hon : IntegrableOn (fun x => uLow j x * (dφ x : ℂ)) (tsupport (⇑dφ)) volume :=
          h1.integrable_mul h2
        have hfull : Integrable (fun x => uLow j x * (dφ x : ℂ)) volume :=
          (integrableOn_iff_integrable_of_support_subset (s := tsupport (⇑dφ)) fun x hx => by
            simp only [Function.mem_support, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or] at hx
            exact subset_tsupport (⇑dφ) hx.2).mp hon
        simpa [dφ, partialTest_apply] using hfull
      have hi_high : Integrable (fun x => uHighLp j x * (testPartial k φ x : ℂ)) volume := by
        have hfull : Integrable (fun x => uHighLp j x * testToSchwartzC dφ x) volume :=
          (Lp.memLp (uHighLp j)).integrable_mul ((testToSchwartzC dφ).memLp 2 volume)
        simpa [dφ, testToSchwartzC_apply, partialTest_apply] using hfull
      have hadd_x : (∫ x, (uLow j x + uHighLp j x) * (testPartial k φ x : ℂ)) =
          (∫ x, uLow j x * (dφ x : ℂ)) + (∫ x, uHighLp j x * (dφ x : ℂ)) := by
        simp_rw [dφ, partialTest_apply, add_mul]
        exact integral_add hi_low hi_high
      rw [hadd_x, hlow, hhigh]
      have hhigh_ae : (∫ ξ, ((huHigh_mem j).toLp (uHatHigh j) ξ) * 𝓕⁻ (testToSchwartzC dφ) ξ) =
          ∫ ξ, uHatHigh j ξ * 𝓕⁻ (testToSchwartzC dφ) ξ := by
        refine integral_congr_ae ?_
        filter_upwards [(huHigh_mem j).coeFn_toLp] with ξ hξ
        rw [hξ]
      rw [hhigh_ae]
      have hint_low_ξ : Integrable (fun ξ => uHatLow j ξ * 𝓕⁻ (testToSchwartzC dφ) ξ) volume := by
        let C : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕⁻ (testToSchwartzC dφ))
        refine ((huLow_int j).norm.const_mul C).mono' ?_ ?_
        · exact (huLow_meas j).mul (𝓕⁻ (testToSchwartzC dφ)).continuous.aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun ξ => ?_
          rw [norm_mul, mul_comm C]
          have hle : ‖𝓕⁻ (testToSchwartzC dφ) ξ‖ ≤ C := by
            simpa [C] using SchwartzMap.le_seminorm ℝ 0 0 (𝓕⁻ (testToSchwartzC dφ)) ξ
          exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      have hint_high_ξ : Integrable (fun ξ => uHatHigh j ξ * 𝓕⁻ (testToSchwartzC dφ) ξ) volume :=
        (huHigh_mem j).integrable_mul ((𝓕⁻ (testToSchwartzC dφ)).memLp 2 volume)
      rw [← integral_add hint_low_ξ hint_high_ξ]
      have hsum_uHat : ∀ ξ : Space, uHatLow j ξ + uHatHigh j ξ = uHat j ξ := by
        intro ξ
        dsimp [uHatLow, uHatHigh]
        by_cases hlt : ‖ξ‖ < 1
        · have hnge : ¬ ((1 : ℝ) ≤ ‖ξ‖) := not_le.mpr hlt
          simp [hlt, hnge]
        · have hge : (1 : ℝ) ≤ ‖ξ‖ := not_lt.mp hlt
          simp [hlt, hge]
      have hdφ_eq : testToSchwartzC dφ = LineDeriv.lineDerivOp (eVec k) (testToSchwartzC φ) := by
        ext x
        rw [testToSchwartzC_lineDeriv, testToSchwartzC_apply, partialTest_apply]
      have hf_dφ : ∀ ξ : Space, 𝓕⁻ (testToSchwartzC dφ) ξ =
          -(2 * (Real.pi : ℂ) * Complex.I * (ξ k : ℂ)) * 𝓕⁻ (testToSchwartzC φ) ξ := by
        intro ξ
        rw [hdφ_eq, SchwartzMap.fourierInv_lineDerivOp_eq]
        have htemp : Function.HasTemperateGrowth (fun ξ : Space => @inner ℝ Space _ ξ (eVec k)) := by
          fun_prop
        rw [smul_apply, SchwartzMap.smulLeftCLM_apply htemp]
        simp only [smul_eq_mul, eVec, EuclideanSpace.inner_single_right, one_mul,
          conj_trivial, Complex.real_smul]
        ring
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← add_mul, hsum_uHat ξ, hf_dφ ξ]
    have hhi_int : ∀ j k : Fin 3, Integrable (fun x => (uLow j x + uHighLp j x) * (testPartial k φ x : ℂ)) volume := by
      intro j k
      let dφ : Test := partialTest k φ
      have h1 : Integrable (fun x => uLow j x * (testPartial k φ x : ℂ)) volume := by
        have hm1 : MemLp (uLow j) 2 (volume.restrict (tsupport (⇑dφ))) :=
          lsi_of_continuous (huLow_cont j) _ dφ.hasCompactSupport
        have hm2 : MemLp (fun x => (dφ x : ℂ)) 2 (volume.restrict (tsupport (⇑dφ))) :=
          lsi_of_continuous (Complex.continuous_ofReal.comp dφ.continuous) _ dφ.hasCompactSupport
        have hfull : Integrable (fun x => uLow j x * (dφ x : ℂ)) volume :=
          (integrableOn_iff_integrable_of_support_subset (s := tsupport (⇑dφ)) fun x hx => by
            simp only [Function.mem_support, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or] at hx
            exact subset_tsupport (⇑dφ) hx.2).mp (hm1.integrable_mul hm2)
        simpa [dφ, partialTest_apply] using hfull
      have h2 : Integrable (fun x => uHighLp j x * (testPartial k φ x : ℂ)) volume := by
        have hfull : Integrable (fun x => uHighLp j x * testToSchwartzC dφ x) volume :=
          (Lp.memLp (uHighLp j)).integrable_mul ((testToSchwartzC dφ).memLp 2 volume)
        simpa [dφ, testToSchwartzC_apply, partialTest_apply] using hfull
      exact (h1.add h2).congr (Filter.Eventually.of_forall fun x => (add_mul _ _ _).symm)
    have hξ_int : ∀ j k : Fin 3, Integrable (fun ξ =>
        uHat j ξ * (-(2 * (Real.pi : ℂ) * Complex.I * (ξ k : ℂ)) * 𝓕⁻ (testToSchwartzC φ) ξ)) volume := by
      intro j k
      let dφ : Test := partialTest k φ
      have hint_low_ξ : Integrable (fun ξ => uHatLow j ξ * 𝓕⁻ (testToSchwartzC dφ) ξ) volume := by
        let C : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕⁻ (testToSchwartzC dφ))
        refine ((huLow_int j).norm.const_mul C).mono' ?_ ?_
        · exact (huLow_meas j).mul (𝓕⁻ (testToSchwartzC dφ)).continuous.aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun ξ => ?_
          rw [norm_mul, mul_comm C]
          have hle : ‖𝓕⁻ (testToSchwartzC dφ) ξ‖ ≤ C := by
            simpa [C] using SchwartzMap.le_seminorm ℝ 0 0 (𝓕⁻ (testToSchwartzC dφ)) ξ
          exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      have hint_high_ξ : Integrable (fun ξ => uHatHigh j ξ * 𝓕⁻ (testToSchwartzC dφ) ξ) volume :=
        (huHigh_mem j).integrable_mul ((𝓕⁻ (testToSchwartzC dφ)).memLp 2 volume)
      have hsum_int : Integrable (fun ξ => (uHatLow j ξ + uHatHigh j ξ) * 𝓕⁻ (testToSchwartzC dφ) ξ) volume :=
        (hint_low_ξ.add hint_high_ξ).congr (Filter.Eventually.of_forall fun ξ => (add_mul _ _ _).symm)
      refine hsum_int.congr (Filter.Eventually.of_forall fun ξ => ?_)
      have hsum_uHat : uHatLow j ξ + uHatHigh j ξ = uHat j ξ := by
        dsimp [uHatLow, uHatHigh]
        by_cases hlt : ‖ξ‖ < 1
        · simp [hlt, not_le.mpr hlt]
        · simp [hlt, not_lt.mp hlt]
      have hdφ_eq : testToSchwartzC dφ = LineDeriv.lineDerivOp (eVec k) (testToSchwartzC φ) := by
        ext x
        rw [testToSchwartzC_lineDeriv, testToSchwartzC_apply, partialTest_apply]
      have hf_dφ : 𝓕⁻ (testToSchwartzC dφ) ξ =
          -(2 * (Real.pi : ℂ) * Complex.I * (ξ k : ℂ)) * 𝓕⁻ (testToSchwartzC φ) ξ := by
        rw [hdφ_eq, SchwartzMap.fourierInv_lineDerivOp_eq]
        have htemp : Function.HasTemperateGrowth (fun ξ : Space => @inner ℝ Space _ ξ (eVec k)) := by
          fun_prop
        rw [smul_apply, SchwartzMap.smulLeftCLM_apply htemp]
        simp only [smul_eq_mul, eVec, EuclideanSpace.inner_single_right, one_mul,
          conj_trivial, Complex.real_smul]
        ring
      dsimp only
      rw [hsum_uHat, hf_dφ]
    have hcomplex : (∫ x, gC i x * (φ x : ℂ)) =
        (∫ x, (uLow (i + 1) x + uHighLp (i + 1) x) * (testPartial (i + 2) φ x : ℂ) -
          (uLow (i + 2) x + uHighLp (i + 2) x) * (testPartial (i + 1) φ x : ℂ)) := by
      rw [integral_sub (hhi_int (i + 1) (i + 2)) (hhi_int (i + 2) (i + 1)),
        hpair (i + 1) (i + 2), hpair (i + 2) (i + 1),
        ← integral_sub (hξ_int (i + 1) (i + 2)) (hξ_int (i + 2) (i + 1)),
        fourier_pairing_L2_real (gC i) φ]
      refine integral_congr_ae ?_
      have hne0 : ∀ᵐ ξ ∂(volume : Measure Space), ξ ≠ 0 := by
        rw [ae_iff]
        have hset : {ξ : Space | ¬ ξ ≠ 0} = ({0} : Set Space) := by ext ξ; simp
        rw [hset]
        exact measure_singleton (0 : Space)
      filter_upwards [hdiv, hne0] with ξ hξ h0
      have hnorm_sq : ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
          (ξ i : ℂ) ^ 2 + (ξ (i + 1) : ℂ) ^ 2 + (ξ (i + 2) : ℂ) ^ 2 := by
        have hreal : ‖ξ‖ ^ 2 = ξ i ^ 2 + ξ (i + 1) ^ 2 + ξ (i + 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
        exact_mod_cast hreal
      have hdiv_i : (ξ i : ℂ) * gHat i ξ + (ξ (i + 1) : ℂ) * gHat (i + 1) ξ +
          (ξ (i + 2) : ℂ) * gHat (i + 2) ξ = 0 := by
        fin_cases i <;> simp [Fin.sum_univ_three] at hξ ⊢ <;> linear_combination hξ
      have hnorm_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hcyc1 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      have hcyc2 : (i + 1) + 2 = i := by fin_cases i <;> decide
      have hcyc3 : (i + 2) + 1 = i := by fin_cases i <;> decide
      have hcyc4 : (i + 2) + 2 = i + 1 := by fin_cases i <;> decide
      dsimp [uHat]
      rw [if_neg h0, if_neg h0, hcyc1, hcyc2, hcyc3, hcyc4]
      have halg : (Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) *
            ((ξ (i + 2) : ℂ) * gHat i ξ - (ξ i : ℂ) * gHat (i + 2) ξ) *
            -(2 * (Real.pi : ℂ) * Complex.I * (ξ (i + 2) : ℂ)) -
          (Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) *
            ((ξ i : ℂ) * gHat (i + 1) ξ - (ξ (i + 1) : ℂ) * gHat i ξ) *
            -(2 * (Real.pi : ℂ) * Complex.I * (ξ (i + 1) : ℂ)) = gHat i ξ := by
        field_simp [hpi_ne, hnorm_ne]
        rw [hnorm_sq]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -(ξ i : ℂ) * hdiv_i +
          ((ξ i : ℂ) * gHat (i + 1) ξ * (ξ (i + 1) : ℂ) +
            (ξ i : ℂ) * gHat (i + 2) ξ * (ξ (i + 2) : ℂ) -
            (ξ (i + 1) : ℂ) ^ 2 * gHat i ξ -
            (ξ (i + 2) : ℂ) ^ 2 * gHat i ξ) * hI2
      calc gHat i ξ * 𝓕⁻ (testToSchwartzC φ) ξ
          = ((Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) *
              ((ξ (i + 2) : ℂ) * gHat i ξ - (ξ i : ℂ) * gHat (i + 2) ξ) *
              -(2 * (Real.pi : ℂ) * Complex.I * (ξ (i + 2) : ℂ)) -
            (Complex.I / (2 * (Real.pi : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) *
              ((ξ i : ℂ) * gHat (i + 1) ξ - (ξ (i + 1) : ℂ) * gHat i ξ) *
              -(2 * (Real.pi : ℂ) * Complex.I * (ξ (i + 1) : ℂ))) *
              𝓕⁻ (testToSchwartzC φ) ξ := by rw [halg]
        _ = _ := by ring
    have hre_lhs : (∫ x, gC i x * (φ x : ℂ)).re = ∫ x, (g x) i * φ x := by
      have hint_g : Integrable (fun x => gC i x * (φ x : ℂ)) volume :=
        ((Lp.memLp (gC i)).integrable_mul ((testToSchwartzC φ).memLp 2 volume)).congr
          (Filter.Eventually.of_forall fun _ => rfl)
      have hcomm : (∫ x, (gC i x * (φ x : ℂ)).re) = (∫ x, gC i x * (φ x : ℂ)).re :=
        Complex.reCLM.integral_comp_comm hint_g
      rw [← hcomm]
      refine integral_congr_ae ?_
      filter_upwards [(Complex.ofRealCLM.comp_memLp' (memLp_coord g i)).coeFn_toLp] with x hx
      rw [hx]
      simp
    have hre_rhs : (∫ x, (uLow (i + 1) x + uHighLp (i + 1) x) * (testPartial (i + 2) φ x : ℂ) -
          (uLow (i + 2) x + uHighLp (i + 2) x) * (testPartial (i + 1) φ x : ℂ)).re =
        ∫ x, (u x) (i + 1) * testPartial (i + 2) φ x - (u x) (i + 2) * testPartial (i + 1) φ x := by
      have hint_sub : Integrable (fun x =>
          (uLow (i + 1) x + uHighLp (i + 1) x) * (testPartial (i + 2) φ x : ℂ) -
          (uLow (i + 2) x + uHighLp (i + 2) x) * (testPartial (i + 1) φ x : ℂ)) volume :=
        (hhi_int (i + 1) (i + 2)).sub (hhi_int (i + 2) (i + 1))
      have hcomm : (∫ x, ((uLow (i + 1) x + uHighLp (i + 1) x) * (testPartial (i + 2) φ x : ℂ) -
          (uLow (i + 2) x + uHighLp (i + 2) x) * (testPartial (i + 1) φ x : ℂ)).re) =
          (∫ x, (uLow (i + 1) x + uHighLp (i + 1) x) * (testPartial (i + 2) φ x : ℂ) -
          (uLow (i + 2) x + uHighLp (i + 2) x) * (testPartial (i + 1) φ x : ℂ)).re :=
        Complex.reCLM.integral_comp_comm hint_sub
      rw [← hcomm]
      congr 1; ext x
      simp [u]
    rw [← hre_lhs, ← hre_rhs, hcomplex]
  exact ⟨⟨u, g, hu_lsi, hu_curl⟩, rfl⟩

/-! Part 2: Weak curl zero implies locally H^1 gradient (mollification + averaged radial potential) -/

private noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : Space) :=
  ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity, by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact inv_strictAnti₀ h1 (by linarith)⟩

private noncomputable def moll (n : ℕ) : Space → ℝ := (mollBump n).normed volume

private noncomputable def mollify (u : Space → Space) (n : ℕ) (x : Space) : Space :=
  ∫ y, moll n (x - y) • u y

private lemma moll_eq_zero_of_one_lt {n : ℕ} {z : Space} (hz : 1 < ‖z‖) : moll n z = 0 := by
  by_contra hne
  have hmem : z ∈ Function.support (moll n) := hne
  rw [moll, ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
  have hle : (mollBump n).rOut ≤ 1 := by
    change ((n : ℝ) + 1)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

private lemma moll_fderiv_eq_zero_of_one_lt {n : ℕ} {z : Space} (hz : 1 < ‖z‖) :
    fderiv ℝ (moll n) z = 0 := by
  have hopen : IsOpen {w : Space | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hev : moll n =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact moll_eq_zero_of_one_lt hw
  rw [hev.fderiv_eq]
  simp

private lemma isFiniteMeasure_closedBall (R : ℝ) :
    IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space) R)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩

private lemma mollify_hasFDerivAt {u : Space → Space} (hu : LocallySquareIntegrable u) (n : ℕ)
    (x₀ : Space) :
    HasFDerivAt (mollify u n)
      (∫ y, (fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) x₀ := by
  let R : ℝ := ‖x₀‖ + 2
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space) R)) :=
    isFiniteMeasure_closedBall R
  have hR_comp : IsCompact (Metric.closedBall (0 : Space) R) := isCompact_closedBall 0 R
  have hu_int : IntegrableOn u (Metric.closedBall (0 : Space) R) volume :=
    (hu _ hR_comp).integrable one_le_two
  have hm_diff : ContDiff ℝ ∞ (moll n) := (mollBump n).contDiff_normed
  have hm_supp : HasCompactSupport (moll n) := (mollBump n).hasCompactSupport_normed
  have hfm_cont : Continuous (fun z => ‖fderiv ℝ (moll n) z‖) :=
    continuous_norm.comp (hm_diff.continuous_fderiv (by simp))
  have hfm_supp : HasCompactSupport (fun z => ‖fderiv ℝ (moll n) z‖) := (hm_supp.fderiv ℝ).norm
  obtain ⟨M, hM⟩ := hfm_cont.bounded_above_of_compact_support hfm_supp
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (by simpa using hM 0)
  let bound : Space → ℝ := fun y => M * Set.indicator (Metric.closedBall (0 : Space) R) (fun y => ‖u y‖) y
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (Set.indicator (Metric.closedBall (0 : Space) R) (fun y => ‖u y‖)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr hu_int.norm
    exact h1.const_mul M
  have hmeas_ball : ∀ x ∈ Metric.ball x₀ 1,
      AEStronglyMeasurable (fun y => moll n (x - y) • u y) volume := by
    intro x hx
    have hsupp : Function.support (fun y => moll n (x - y) • u y) ⊆ Metric.closedBall (0 : Space) R := by
      intro y hy
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hgt : 1 < ‖x - y‖ := by
        have h1 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
          have := norm_sub_norm_le y x
          rwa [norm_sub_rev] at this
        have h2 : ‖x‖ < ‖x₀‖ + 1 := by
          have := norm_sub_norm_le x x₀
          linarith
        linarith
      simp only [Function.mem_support, ne_eq] at hy
      exact hy (by rw [moll_eq_zero_of_one_lt hgt, zero_smul])
    have heq : (fun y => moll n (x - y) • u y) =
        Set.indicator (Metric.closedBall (0 : Space) R) (fun y => moll n (x - y) • u y) := by
      funext y; by_cases hy : y ∈ Metric.closedBall (0 : Space) R
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        by_contra hne
        exact hy (hsupp hne)
    rw [heq, aestronglyMeasurable_indicator_iff measurableSet_closedBall]
    have hm_c : Continuous (fun y => moll n (x - y)) :=
      (mollBump n).continuous_normed.comp (continuous_const.sub continuous_id)
    exact hm_c.aestronglyMeasurable.smul hu_int.1
  have hF_int : Integrable (fun y => moll n (x₀ - y) • u y) volume := by
    obtain ⟨C, hC⟩ := ((mollBump n).continuous_normed.norm).bounded_above_of_compact_support hm_supp.norm
    have hC_nn : 0 ≤ C := le_trans (norm_nonneg (moll n 0)) (by simpa [moll] using hC 0)
    have hdom : Integrable (fun y => C * Set.indicator (Metric.closedBall (0 : Space) R) (fun y => ‖u y‖) y) volume :=
      ((integrable_indicator_iff measurableSet_closedBall).mpr hu_int.norm).const_mul C
    refine hdom.mono' (hmeas_ball x₀ (Metric.mem_ball_self zero_lt_one)) (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : Space) R
    · rw [Set.indicator_of_mem hy, norm_smul]
      exact mul_le_mul_of_nonneg_right (by simpa [moll] using hC (x₀ - y)) (norm_nonneg _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have hgt : 1 < ‖x₀ - y‖ := by
        have := norm_sub_norm_le y x₀
        rw [norm_sub_rev] at this
        linarith
      rw [moll_eq_zero_of_one_lt hgt, zero_smul, norm_zero]
      have : 0 ≤ Set.indicator (Metric.closedBall (0 : Space) R) (fun y => ‖u y‖) y :=
        Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
      positivity
  have hF'_meas : AEStronglyMeasurable (fun y => (fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) volume := by
    have hsupp : Function.support (fun y => (fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) ⊆
        Metric.closedBall (0 : Space) R := by
      intro y hy
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hgt : 1 < ‖x₀ - y‖ := by
        have := norm_sub_norm_le y x₀
        rw [norm_sub_rev] at this
        linarith
      simp only [Function.mem_support, ne_eq] at hy
      exact hy (by rw [moll_fderiv_eq_zero_of_one_lt hgt]; ext v; simp)
    have heq : (fun y => (fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) =
        Set.indicator (Metric.closedBall (0 : Space) R) (fun y => (fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) := by
      funext y; by_cases hy : y ∈ Metric.closedBall (0 : Space) R
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        by_contra hne
        exact hy (hsupp hne)
    rw [heq, aestronglyMeasurable_indicator_iff measurableSet_closedBall]
    have h1 : Continuous (fun y => fderiv ℝ (moll n) (x₀ - y)) :=
      (hm_diff.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
    have hbil : Continuous (fun p : (Space →L[ℝ] ℝ) × Space => p.1.smulRight p.2) :=
      (ContinuousLinearMap.smulRightL ℝ Space Space).isBoundedBilinearMap.continuous
    exact hbil.comp_aestronglyMeasurable (h1.aestronglyMeasurable.prodMk hu_int.1)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => moll n (x - y) • u y)
    (F' := fun x y => (fderiv ℝ (moll n) (x - y)).smulRight (u y))
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    ?_ hF_int hF'_meas ?_ hbound_int ?_
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    exact hmeas_ball x hx
  · refine Filter.Eventually.of_forall fun y x hx => ?_
    dsimp only [bound]
    by_cases hy : y ∈ Metric.closedBall (0 : Space) R
    · rw [Set.indicator_of_mem hy, ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (by simpa using hM (x - y)) (norm_nonneg _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hgt : 1 < ‖x - y‖ := by
        have h1 := norm_sub_norm_le y x
        rw [norm_sub_rev] at h1
        have h2 := norm_sub_norm_le x x₀
        linarith
      rw [moll_fderiv_eq_zero_of_one_lt hgt]
      have hzero : ContinuousLinearMap.smulRight (0 : Space →L[ℝ] ℝ) (u y) = 0 := by ext v; simp
      rw [hzero, norm_zero]
      have : 0 ≤ Set.indicator (Metric.closedBall (0 : Space) R) (fun y => ‖u y‖) y :=
        Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
      positivity
  · refine Filter.Eventually.of_forall fun y x _ => ?_
    have hd1 : HasFDerivAt (fun z => moll n (z - y)) (fderiv ℝ (moll n) (x - y)) x := by
      have h1 := (hm_diff.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x - y)
      have h2 : HasFDerivAt (fun z : Space => z - y) (ContinuousLinearMap.id ℝ Space) x :=
        (hasFDerivAt_id x).sub_const y
      have hcomp := h1.comp x h2
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    exact hd1.smul_const (u y)

private lemma mollify_fderiv_coord {u : Space → Space} (hu : LocallySquareIntegrable u) (n : ℕ)
    (x₀ : Space) (k j : Fin 3) :
    (fderiv ℝ (mollify u n) x₀ (eVec k)) j =
      ∫ y, fderiv ℝ (moll n) (x₀ - y) (eVec k) * (u y) j := by
  have hd := mollify_hasFDerivAt hu n x₀
  rw [hd.fderiv]
  let R : ℝ := ‖x₀‖ + 2
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space) R)) :=
    isFiniteMeasure_closedBall R
  have hu_int : IntegrableOn u (Metric.closedBall (0 : Space) R) volume :=
    (hu _ (isCompact_closedBall 0 R)).integrable one_le_two
  have hm_diff : ContDiff ℝ ∞ (moll n) := (mollBump n).contDiff_normed
  have hm_supp : HasCompactSupport (moll n) := (mollBump n).hasCompactSupport_normed
  obtain ⟨M, hM⟩ := (continuous_norm.comp (hm_diff.continuous_fderiv (by simp))).bounded_above_of_compact_support
    (hm_supp.fderiv ℝ).norm
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (by simpa using hM 0)
  have hint : Integrable (fun y => (fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) volume := by
    have hdom : Integrable (fun y => M * Set.indicator (Metric.closedBall (0 : Space) R) (fun y => ‖u y‖) y) volume :=
      ((integrable_indicator_iff measurableSet_closedBall).mpr hu_int.norm).const_mul M
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hsupp : Function.support (fun y => (fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) ⊆
          Metric.closedBall (0 : Space) R := by
        intro y hy; by_contra hnot
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        have hgt : 1 < ‖x₀ - y‖ := by have := norm_sub_norm_le y x₀; rw [norm_sub_rev] at this; linarith
        simp only [Function.mem_support, ne_eq] at hy
        exact hy (by rw [moll_fderiv_eq_zero_of_one_lt hgt]; ext v; simp)
      have heq : (fun y => (fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) =
          Set.indicator (Metric.closedBall (0 : Space) R) (fun y => (fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) := by
        funext y; by_cases hy : y ∈ Metric.closedBall (0 : Space) R
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]; by_contra hne; exact hy (hsupp hne)
      rw [heq, aestronglyMeasurable_indicator_iff measurableSet_closedBall]
      have h1 : Continuous (fun y => fderiv ℝ (moll n) (x₀ - y)) :=
        (hm_diff.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
      have hbil : Continuous (fun p : (Space →L[ℝ] ℝ) × Space => p.1.smulRight p.2) :=
        (ContinuousLinearMap.smulRightL ℝ Space Space).isBoundedBilinearMap.continuous
      exact hbil.comp_aestronglyMeasurable (h1.aestronglyMeasurable.prodMk hu_int.1)
    · by_cases hy : y ∈ Metric.closedBall (0 : Space) R
      · rw [Set.indicator_of_mem hy, ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right (by simpa using hM (x₀ - y)) (norm_nonneg _)
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        have hgt : 1 < ‖x₀ - y‖ := by have := norm_sub_norm_le y x₀; rw [norm_sub_rev] at this; linarith
        rw [moll_fderiv_eq_zero_of_one_lt hgt]
        have hzero : ContinuousLinearMap.smulRight (0 : Space →L[ℝ] ℝ) (u y) = 0 := by ext v; simp
        rw [hzero, norm_zero]
        have : 0 ≤ Set.indicator (Metric.closedBall (0 : Space) R) (fun y => ‖u y‖) y :=
          Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
        positivity
  rw [ContinuousLinearMap.integral_apply hint (eVec k)]
  have hint_ev : Integrable (fun y => ((fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) (eVec k)) volume :=
    (ContinuousLinearMap.apply ℝ Space (eVec k)).integrable_comp hint
  have hproj : (∫ y, (((fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) (eVec k)) j) =
      (∫ y, ((fderiv ℝ (moll n) (x₀ - y)).smulRight (u y)) (eVec k)) j :=
    (EuclideanSpace.proj j).integral_comp_comm hint_ev
  rw [← hproj]
  rfl

private lemma exists_potential_mollify {u : Space → Space} (hu : LocallySquareIntegrable u)
    (hcurl : HasWeakCurl u 0) (n : ℕ) :
    ∃ p : Space → ℝ,
      (∀ x, HasFDerivAt p (innerSL ℝ (mollify u n x)) x) ∧
      (∀ x, p x = (volume.real (Metric.closedBall (0 : Space) 1))⁻¹ *
        ∫ a in Metric.closedBall (0 : Space) 1,
          ∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (mollify u n (a + t • (x - a))) (x - a)) := by
  have hm_diff : ContDiff ℝ ∞ (moll n) := (mollBump n).contDiff_normed
  have hm_supp : HasCompactSupport (moll n) := (mollBump n).hasCompactSupport_normed
  have hsymm_coord : ∀ (x₀ : Space) (j k : Fin 3),
      (fderiv ℝ (mollify u n) x₀ (eVec j)) k = (fderiv ℝ (mollify u n) x₀ (eVec k)) j := by
    intro x₀ j k
    have hcyc : ∀ i : Fin 3,
        (fderiv ℝ (mollify u n) x₀ (eVec (i + 1))) (i + 2) =
          (fderiv ℝ (mollify u n) x₀ (eVec (i + 2))) (i + 1) := by
      intro i
      let φ : Test := TestFunction.mk (fun y => moll n (x₀ - y))
        (hm_diff.comp (contDiff_const.sub contDiff_id))
        (hm_supp.comp_homeomorph (Homeomorph.subLeft x₀))
        (Set.subset_univ _)
      have htp : ∀ (m : Fin 3) (y : Space),
          testPartial m φ y = - fderiv ℝ (moll n) (x₀ - y) (eVec m) := by
        intro m y
        have h1 := (hm_diff.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x₀ - y)
        have h2 : HasFDerivAt (fun z : Space => x₀ - z) (-ContinuousLinearMap.id ℝ Space) y := by
          have hsub := (hasFDerivAt_const x₀ y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
          rwa [zero_sub] at hsub
        have hcomp := h1.comp y h2
        change fderiv ℝ (moll n ∘ fun z => x₀ - z) y (eVec m) = _
        rw [hcomp.fderiv]
        simp
      have h0 := hcurl φ i
      have hlhs : (∫ y, ((0 : Lp Space 2 (volume : Measure Space)) y) i * φ y) = 0 := by
        have hae : ∀ᵐ y ∂(volume : Measure Space), ((0 : Lp Space 2 (volume : Measure Space)) y) i * φ y = 0 := by
          filter_upwards [Lp.coeFn_zero Space 2 (volume : Measure Space)] with y hy
          rw [hy]; simp
        rw [integral_congr_ae hae, integral_zero]
      rw [hlhs] at h0
      have hint_term : ∀ m l : Fin 3,
          Integrable (fun y => (u y) l * testPartial m φ y) volume := fun m l => by
        simpa [partialTest_apply] using integrable_mul_test_of_lsi (lsi_coord hu l) (partialTest m φ)
      rw [integral_sub (hint_term (i + 2) (i + 1)) (hint_term (i + 1) (i + 2))] at h0
      rw [mollify_fderiv_coord hu n x₀ (i + 1) (i + 2), mollify_fderiv_coord hu n x₀ (i + 2) (i + 1)]
      have heq1 : (∫ y, (u y) (i + 1) * testPartial (i + 2) φ y) =
          -(∫ y, fderiv ℝ (moll n) (x₀ - y) (eVec (i + 2)) * (u y) (i + 1)) := by
        rw [← integral_neg]
        congr 1; ext y; rw [htp (i + 2) y]; ring
      have heq2 : (∫ y, (u y) (i + 2) * testPartial (i + 1) φ y) =
          -(∫ y, fderiv ℝ (moll n) (x₀ - y) (eVec (i + 1)) * (u y) (i + 2)) := by
        rw [← integral_neg]
        congr 1; ext y; rw [htp (i + 1) y]; ring
      rw [heq1, heq2] at h0
      linarith
    match j, k with
    | 0, 0 => rfl
    | 0, 1 => exact hcyc 2
    | 0, 2 => exact (hcyc 1).symm
    | 1, 0 => exact (hcyc 2).symm
    | 1, 1 => rfl
    | 1, 2 => exact hcyc 0
    | 2, 0 => exact hcyc 1
    | 2, 1 => exact (hcyc 0).symm
    | 2, 2 => rfl
  let form : Space → (Space →L[ℝ] ℝ) := fun x => innerSL ℝ (mollify u n x)
  have hform_diff : ∀ x, HasFDerivAt form ((innerSL ℝ).comp (fderiv ℝ (mollify u n) x)) x := fun x =>
    (innerSL ℝ).hasFDerivAt.comp x (mollify_hasFDerivAt hu n x).differentiableAt.hasFDerivAt
  have hform_symm : ∀ (a : Space) (_ : a ∈ (Set.univ : Set Space)) (v w : Space),
      fderiv ℝ form a v w = fderiv ℝ form a w v := by
    intro a _ v w
    rw [(hform_diff a).fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hexp : ∀ z : Space, z = ∑ j : Fin 3, z j • eVec j := by
      intro z; ext k; simp [eVec, Pi.single_apply]
    have hinner : ∀ x y : Space,
        @inner ℝ Space _ (fderiv ℝ (mollify u n) a x) y =
          ∑ j : Fin 3, ∑ k : Fin 3, x j * y k * (fderiv ℝ (mollify u n) a (eVec j)) k := by
      intro x y
      conv_lhs => rw [hexp x, map_sum]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_trivial]
      ring
    rw [hinner v w, hinner w v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsymm_coord a j k]; ring
  obtain ⟨q, hq⟩ := Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric convex_univ isOpen_univ
    (fun x _ => (hform_diff x).differentiableAt.differentiableWithinAt) hform_symm
  have hq_all : ∀ x, HasFDerivAt q (innerSL ℝ (mollify u n x)) x := fun x => hq x (Set.mem_univ x)
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun x => (hq_all x).continuousAt
  have hu_cont : Continuous (mollify u n) :=
    continuous_iff_continuousAt.mpr fun x => (mollify_hasFDerivAt hu n x).continuousAt
  let B₁ : Set Space := Metric.closedBall (0 : Space) 1
  have hvol_pos : 0 < volume.real B₁ := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(Metric.measure_ball_pos volume 0 zero_lt_one).trans_le (measure_mono Metric.ball_subset_closedBall),
      measure_closedBall_lt_top⟩
  let p : Space → ℝ := fun x => q x - (volume.real B₁)⁻¹ * ∫ a in B₁, q a
  refine ⟨p, fun x => (hq_all x).sub_const _, fun x => ?_⟩
  have hftc : ∀ a : Space,
      (∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (mollify u n (a + t • (x - a))) (x - a)) = q x - q a := by
    intro a
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => q (a + s • (x - a)))
          (@inner ℝ Space _ (mollify u n (a + t • (x - a))) (x - a)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => a + s • (x - a)) (x - a) t := by
        simpa using (hasDerivAt_id t).smul_const (x - a) |>.const_add a
      have h2 := (hq_all (a + t • (x - a))).comp_hasDerivAt t h1
      rw [innerSL_apply_apply] at h2
      exact h2
    have hint : IntervalIntegrable (fun t : ℝ => @inner ℝ Space _ (mollify u n (a + t • (x - a))) (x - a))
        volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact (hu_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa using hres
  simp_rw [hftc]
  have hq_int : IntegrableOn q B₁ volume := hq_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hc_int : IntegrableOn (fun _ : Space => q x) B₁ volume := integrableOn_const measure_closedBall_lt_top.ne
  rw [integral_sub hc_int hq_int, setIntegral_const, smul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ hvol_pos.ne']

private lemma lintegral_comp_smul_add {f : Space → ENNReal} (hf : Measurable f)
    {r : ℝ} (hr : r ≠ 0) (c : Space) :
    (∫⁻ x : Space, f (r • x + c) ∂volume) =
      ENNReal.ofReal |(r ^ 3)⁻¹| * ∫⁻ y : Space, f y ∂volume := by
  have h1 : (∫⁻ x : Space, f (r • x + c) ∂volume) =
      ∫⁻ y : Space, f (y + c) ∂(Measure.map (r • ·) (volume : Measure Space)) :=
    (lintegral_map (hf.comp (measurable_id.add_const c)) (measurable_const_smul r)).symm
  rw [h1, Measure.map_addHaar_smul volume hr, lintegral_smul_measure]
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [hdim, lintegral_add_right_eq_self f c, smul_eq_mul]

private lemma sq_integral_le_mul_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : μ s ≠ ⊤) {g : α → ℝ}
    (hg : IntegrableOn g s μ) (hg2 : IntegrableOn (fun a => g a ^ 2) s μ) :
    (∫ a in s, g a ∂μ) ^ 2 ≤ μ.real s * ∫ a in s, g a ^ 2 ∂μ := by
  by_cases h0 : μ.real s = 0
  · have hμ0 : μ s = 0 := by
      have : (μ s).toReal = 0 := h0
      exact (ENNReal.toReal_eq_zero_iff (μ s)).mp this |>.resolve_right hs
    have hrest : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr hμ0
    simp [hrest, h0]
  · have hpos : 0 < μ.real s := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    let m : ℝ := (μ.real s)⁻¹ * ∫ a in s, g a ∂μ
    have h1 : IntegrableOn (fun _ : α => m ^ 2) s μ := integrableOn_const hs
    have hsub : IntegrableOn (fun a => g a ^ 2 - (2 * m) * g a) s μ :=
      hg2.sub (hg.const_mul (2 * m))
    have hnn : 0 ≤ ∫ a in s, (g a - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (∫ a in s, (g a - m) ^ 2 ∂μ) =
        (∫ a in s, g a ^ 2 ∂μ) - 2 * m * (∫ a in s, g a ∂μ) + μ.real s * m ^ 2 := by
      have hfun : (fun a => (g a - m) ^ 2) = fun a => (g a ^ 2 - (2 * m) * g a) + m ^ 2 := by
        ext a; ring
      rw [hfun, integral_add hsub h1, integral_sub hg2 (hg.const_mul (2 * m)),
        integral_const_mul, setIntegral_const, smul_eq_mul]
    have hmid : (∫ a in s, g a ∂μ) = μ.real s * m := by
      dsimp [m]; field_simp [hpos.ne']
    nlinarith

private lemma radial_avg_pt_bound {w : Space → Space} (hw : Continuous w) {R : ℝ} {x : Space}
    (hx : x ∈ Metric.closedBall (0 : Space) R) :
    let B₁ : Set Space := Metric.closedBall (0 : Space) 1
    let P : Space → ℝ := fun x => (volume.real B₁)⁻¹ *
      ∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (w (a + t • (x - a))) (x - a)
    ‖P x‖ₑ ^ 2 ≤ ENNReal.ofReal ((volume.real B₁)⁻¹ * (R + 1) ^ 2) *
      ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume := by
  intro B₁ P
  have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hR_nn : 0 ≤ R := (norm_nonneg x).trans hx_le
  have hvol_pos : 0 < volume.real B₁ := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(Metric.measure_ball_pos volume 0 zero_lt_one).trans_le (measure_mono Metric.ball_subset_closedBall),
      measure_closedBall_lt_top⟩
  let C₀ : ℝ := (volume.real B₁)⁻¹ * (R + 1) ^ 2
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hseg : Continuous (fun p : Space × ℝ => p.1 + p.2 • (x - p.1)) :=
    continuous_fst.add (continuous_snd.smul (continuous_const.sub continuous_fst))
  have hcont_at : Continuous (fun p : Space × ℝ => ‖w (p.1 + p.2 • (x - p.1))‖) :=
    continuous_norm.comp (hw.comp hseg)
  have hcont_in : Continuous (fun p : Space × ℝ => @inner ℝ Space _ (w (p.1 + p.2 • (x - p.1))) (x - p.1)) :=
    (hw.comp hseg).inner (continuous_const.sub continuous_fst)
  have hcs_t : ∀ a ∈ B₁,
      (∫ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖) ^ 2 ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ ^ 2 := by
    intro a _
    have hg_cont : Continuous (fun t : ℝ => ‖w (a + t • (x - a))‖) := by fun_prop
    have hcs := sq_integral_le_mul_integral_sq (s := Set.Ioc (0 : ℝ) 1) (μ := volume) (by simp)
      ((hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
      (((hg_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    have hvol1 : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by simp [Measure.real]
    rwa [hvol1, one_mul] at hcs
  let F : Space → ℝ := fun a => ∫ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖
  have hF_cont : Continuous F := by
    have hc' : Continuous (fun a => ∫ t in (0 : ℝ)..1, ‖w (a + t • (x - a))‖) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_at 0 1
    exact hc'.congr fun a => intervalIntegral.integral_of_le zero_le_one
  have hP_norm : ‖P x‖ ≤ (volume.real B₁)⁻¹ * (R + 1) * ∫ a in B₁, F a := by
    dsimp only [P]
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
    have hstep1 : ‖∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (w (a + t • (x - a))) (x - a)‖ ≤
        ∫ a in B₁, ‖∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (w (a + t • (x - a))) (x - a)‖ :=
      norm_integral_le_integral_norm _
    have hstep2 : (∫ a in B₁, ‖∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (w (a + t • (x - a))) (x - a)‖) ≤
        ∫ a in B₁, (R + 1) * F a := by
      refine setIntegral_mono_on ?_ ((continuous_const.mul hF_cont).continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
        measurableSet_closedBall fun a ha => ?_
      · have hc' : Continuous (fun a => ∫ t in (0 : ℝ)..1, @inner ℝ Space _ (w (a + t • (x - a))) (x - a)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_in 0 1
        have hc : Continuous (fun a => ‖∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (w (a + t • (x - a))) (x - a)‖) :=
          (continuous_norm.comp hc').congr fun a => by
            dsimp only [Function.comp_apply]
            rw [intervalIntegral.integral_of_le zero_le_one]
        exact hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
      · have ha_le : ‖a‖ ≤ 1 := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using ha
        have hxa : ‖x - a‖ ≤ R + 1 := (norm_sub_le x a).trans (add_le_add hx_le ha_le)
        dsimp only [F]
        rw [← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t _ => ?_)
        · exact ((((by fun_prop : Continuous (fun t : ℝ => ‖@inner ℝ Space _ (w (a + t • (x - a))) (x - a)‖))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
        · exact ((((by fun_prop : Continuous (fun t : ℝ => (R + 1) * ‖w (a + t • (x - a))‖))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
        · calc ‖@inner ℝ Space _ (w (a + t • (x - a))) (x - a)‖
              ≤ ‖w (a + t • (x - a))‖ * ‖x - a‖ := norm_inner_le_norm _ _
            _ ≤ ‖w (a + t • (x - a))‖ * (R + 1) := mul_le_mul_of_nonneg_left hxa (norm_nonneg _)
            _ = (R + 1) * ‖w (a + t • (x - a))‖ := mul_comm _ _
    rw [integral_const_mul] at hstep2
    calc (volume.real B₁)⁻¹ * ‖∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (w (a + t • (x - a))) (x - a)‖
        ≤ (volume.real B₁)⁻¹ * ((R + 1) * ∫ a in B₁, F a) :=
          mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (inv_nonneg.mpr hvol_pos.le)
      _ = (volume.real B₁)⁻¹ * (R + 1) * ∫ a in B₁, F a := by ring
  have hcs_a : (∫ a in B₁, F a) ^ 2 ≤ volume.real B₁ * ∫ a in B₁, F a ^ 2 :=
    sq_integral_le_mul_integral_sq measure_closedBall_lt_top.ne
      (hF_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
      ((hF_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
  have hsq_real : ‖P x‖ ^ 2 ≤ C₀ * ∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ ^ 2 := by
    have h1 : ‖P x‖ ^ 2 ≤ ((volume.real B₁)⁻¹ * (R + 1) * ∫ a in B₁, F a) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hP_norm 2
    have h2 : (∫ a in B₁, F a ^ 2) ≤ ∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ ^ 2 := by
      refine setIntegral_mono_on ((hF_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)) ?_
        measurableSet_closedBall fun a ha => hcs_t a ha
      have hc' : Continuous (fun a => ∫ t in (0 : ℝ)..1, ‖w (a + t • (x - a))‖ ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcont_at.pow 2) 0 1
      exact (hc'.congr fun a => intervalIntegral.integral_of_le zero_le_one).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)
    have h3 : ((volume.real B₁)⁻¹ * (R + 1) * ∫ a in B₁, F a) ^ 2 =
        ((volume.real B₁)⁻¹ ^ 2 * (R + 1) ^ 2) * (∫ a in B₁, F a) ^ 2 := by ring
    calc ‖P x‖ ^ 2 ≤ ((volume.real B₁)⁻¹ ^ 2 * (R + 1) ^ 2) * (∫ a in B₁, F a) ^ 2 := h3 ▸ h1
      _ ≤ ((volume.real B₁)⁻¹ ^ 2 * (R + 1) ^ 2) * (volume.real B₁ * ∫ a in B₁, F a ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_a (by positivity)
      _ = C₀ * ∫ a in B₁, F a ^ 2 := by dsimp [C₀]; field_simp [hvol_pos.ne']
      _ ≤ C₀ * ∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 hC₀_nn
  have hofReal : ‖P x‖ₑ ^ 2 = ENNReal.ofReal (‖P x‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hofReal]
  calc ENNReal.ofReal (‖P x‖ ^ 2)
      ≤ ENNReal.ofReal (C₀ * ∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq_real
    _ = ENNReal.ofReal C₀ * ENNReal.ofReal (∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ ^ 2) :=
        ENNReal.ofReal_mul hC₀_nn
    _ = ENNReal.ofReal C₀ * ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume := by
        congr 1
        have hc' : Continuous (fun a => ∫ t in (0 : ℝ)..1, ‖w (a + t • (x - a))‖ ^ 2) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcont_at.pow 2) 0 1
        have hint_a : IntegrableOn (fun a => ∫ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ ^ 2) B₁ volume :=
          (hc'.congr fun a => intervalIntegral.integral_of_le zero_le_one).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)
        rw [ofReal_integral_eq_lintegral_ofReal hint_a (Filter.Eventually.of_forall fun a => integral_nonneg fun _ => sq_nonneg _)]
        congr 1; ext a
        have hint_t : IntegrableOn (fun t => ‖w (a + t • (x - a))‖ ^ 2) (Set.Ioc (0 : ℝ) 1) volume :=
          ((by fun_prop : Continuous (fun t : ℝ => ‖w (a + t • (x - a))‖ ^ 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self
        rw [ofReal_integral_eq_lintegral_ofReal hint_t (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        congr 1; ext t
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma radial_avg_L2_bound {w : Space → Space} (hw : Continuous w) {R : ℝ} (hR : 1 ≤ R) :
    let B₁ : Set Space := Metric.closedBall (0 : Space) 1
    let P : Space → ℝ := fun x => (volume.real B₁)⁻¹ *
      ∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (w (a + t • (x - a))) (x - a)
    let C : ℝ := ((volume.real B₁)⁻¹ * (R + 1) ^ 2) *
      (4 * volume.real (Metric.closedBall (0 : Space) R) + 4 * volume.real B₁)
    (∫⁻ x in Metric.closedBall (0 : Space) R, ‖P x‖ₑ ^ 2 ∂volume) ≤
      ENNReal.ofReal C * ∫⁻ y in Metric.closedBall (0 : Space) (R + 1), ‖w y‖ₑ ^ 2 ∂volume := by
  intro B₁ P C
  have hvol_pos : 0 < volume.real B₁ := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(Metric.measure_ball_pos volume 0 zero_lt_one).trans_le (measure_mono Metric.ball_subset_closedBall),
      measure_closedBall_lt_top⟩
  let C₀ : ℝ := (volume.real B₁)⁻¹ * (R + 1) ^ 2
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hpt : ∀ x ∈ Metric.closedBall (0 : Space) R,
      ‖P x‖ₑ ^ 2 ≤ ENNReal.ofReal C₀ *
        ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume :=
    fun x hx => radial_avg_pt_bound hw hx
  let g : Space → ENNReal := Set.indicator (Metric.closedBall (0 : Space) (R + 1)) (fun y => ‖w y‖ₑ ^ 2)
  have hg_meas : Measurable g :=
    (hw.measurable.enorm.pow_const 2).indicator measurableSet_closedBall
  have hI_eq : (∫⁻ y in Metric.closedBall (0 : Space) (R + 1), ‖w y‖ₑ ^ 2 ∂volume) = ∫⁻ y, g y ∂volume :=
    (lintegral_indicator measurableSet_closedBall _).symm
  have hmem_comb : ∀ {a x : Space} {t : ℝ}, a ∈ B₁ → x ∈ Metric.closedBall (0 : Space) R →
      t ∈ Set.Ioc (0 : ℝ) 1 → a + t • (x - a) ∈ Metric.closedBall (0 : Space) (R + 1) := by
    intro a x t ha hx ht
    have ha_le : ‖a‖ ≤ 1 := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using ha
    have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have heq : a + t • (x - a) = (1 - t) • a + t • x := by module
    rw [Metric.mem_closedBall, dist_zero_right, heq]
    calc ‖(1 - t) • a + t • x‖ ≤ ‖(1 - t) • a‖ + ‖t • x‖ := norm_add_le _ _
      _ = (1 - t) * ‖a‖ + t * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg (by linarith [ht.1])]
      _ ≤ (1 - t) * 1 + t * R := add_le_add (mul_le_mul_of_nonneg_left ha_le (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left hx_le (by linarith [ht.1]))
      _ ≤ R + 1 := by nlinarith [ht.1, ht.2]
  have hsplit : ∀ (x a : Space),
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume) =
        (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume) +
        (∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume) := by
    intro x a
    have hunion : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2 : ℝ) 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2.1
    rw [hunion, lintegral_union measurableSet_Ioc hdisj]
  have hmain_step : (∫⁻ x in Metric.closedBall (0 : Space) R, ‖P x‖ₑ ^ 2 ∂volume) ≤
      ENNReal.ofReal C₀ *
        ((∫⁻ x in Metric.closedBall (0 : Space) R, ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
            ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume ∂volume) +
         (∫⁻ x in Metric.closedBall (0 : Space) R, ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1,
            ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume ∂volume)) := by
    calc (∫⁻ x in Metric.closedBall (0 : Space) R, ‖P x‖ₑ ^ 2 ∂volume)
        ≤ ∫⁻ x in Metric.closedBall (0 : Space) R,
            ENNReal.ofReal C₀ * ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume ∂volume :=
          setLIntegral_mono_ae' measurableSet_closedBall (Filter.Eventually.of_forall fun x hx => hpt x hx)
      _ = ENNReal.ofReal C₀ * ∫⁻ x in Metric.closedBall (0 : Space) R,
            ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume ∂volume :=
          lintegral_const_mul _ (by
            have hmeas3 : Measurable (fun p : (Space × Space) × ℝ => ‖w (p.1.2 + p.2 • (p.1.1 - p.1.2))‖ₑ ^ 2) :=
              (hw.measurable.comp (measurable_fst.snd.add (measurable_snd.smul (measurable_fst.fst.sub measurable_fst.snd)))).enorm.pow_const 2
            exact (hmeas3.lintegral_prod_right').lintegral_prod_right')
      _ = _ := by
          congr 1
          simp_rw [hsplit]
          have hmeas_half : ∀ s : Set ℝ, Measurable (fun p : Space × Space =>
              ∫⁻ t in s, ‖w (p.2 + t • (p.1 - p.2))‖ₑ ^ 2 ∂volume) := fun s =>
            ((hw.measurable.comp (measurable_fst.snd.add (measurable_snd.smul (measurable_fst.fst.sub measurable_fst.snd)))).enorm.pow_const 2).lintegral_prod_right'
          have hadd_a : ∀ x : Space,
              (∫⁻ a in B₁, (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume) +
                (∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume) ∂volume) =
              (∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume) +
              (∫⁻ a in B₁, ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume) := fun x =>
            lintegral_add_left ((hmeas_half _).comp (measurable_const.prodMk measurable_id)) _
          simp_rw [hadd_a]
          exact lintegral_add_left ((hmeas_half _).lintegral_prod_right') _
  have hhalf1 : (∫⁻ x in Metric.closedBall (0 : Space) R, ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
      ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume ∂volume) ≤
      ENNReal.ofReal (4 * volume.real (Metric.closedBall (0 : Space) R)) * ∫⁻ y, g y ∂volume := by
    have hinner : ∀ x ∈ Metric.closedBall (0 : Space) R,
        (∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume) ≤
          4 * ∫⁻ y, g y ∂volume := by
      intro x hx
      have hmeas_at : Measurable (fun p : Space × ℝ => ‖w (p.1 + p.2 • (x - p.1))‖ₑ ^ 2) :=
        (hw.measurable.comp (measurable_fst.add (measurable_snd.smul (measurable_const.sub measurable_fst)))).enorm.pow_const 2
      rw [lintegral_lintegral_swap hmeas_at.aemeasurable]
      calc (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), ∫⁻ a in B₁, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume)
          ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), 8 * ∫⁻ y, g y ∂volume ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht => ?_)
            have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
            have h1t_pos : (0 : ℝ) < 1 - t := by linarith
            calc (∫⁻ a in B₁, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume)
                ≤ ∫⁻ a in B₁, g ((1 - t) • a + t • x) ∂volume := by
                  refine setLIntegral_mono_ae' measurableSet_closedBall (Filter.Eventually.of_forall fun a ha => ?_)
                  have heq : (1 - t) • a + t • x = a + t • (x - a) := by module
                  dsimp only [g]
                  rw [heq, Set.indicator_of_mem (hmem_comb ha hx ⟨ht.1, by linarith [ht.2]⟩)]
              _ ≤ ∫⁻ a : Space, g ((1 - t) • a + t • x) ∂volume := setLIntegral_le_lintegral _ _
              _ = ENNReal.ofReal |((1 - t) ^ 3)⁻¹| * ∫⁻ y, g y ∂volume :=
                  lintegral_comp_smul_add hg_meas h1t_pos.ne' (t • x)
              _ ≤ 8 * ∫⁻ y, g y ∂volume := by
                  gcongr
                  have hle : |((1 - t) ^ 3)⁻¹| ≤ 8 := by
                    rw [abs_of_nonneg (by positivity)]
                    have hpow : (1 / 8 : ℝ) ≤ (1 - t) ^ 3 := by
                      have hsq : (1 / 4 : ℝ) ≤ (1 - t) ^ 2 := by nlinarith
                      nlinarith
                    rw [inv_le_comm₀ (by positivity) (by norm_num)]
                    linarith
                  calc ENNReal.ofReal |((1 - t) ^ 3)⁻¹| ≤ ENNReal.ofReal 8 := ENNReal.ofReal_le_ofReal hle
                    _ = 8 := by norm_num
        _ = 4 * ∫⁻ y, g y ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioc, mul_comm, ← mul_assoc]
            have h82 : ENNReal.ofReal ((1 / 2 : ℝ) - 0) * 8 = 4 := by
              rw [show (8 : ENNReal) = ENNReal.ofReal 8 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num)]
              norm_num
            rw [h82]
    calc (∫⁻ x in Metric.closedBall (0 : Space) R, ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
            ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume ∂volume)
        ≤ ∫⁻ _ in Metric.closedBall (0 : Space) R, 4 * ∫⁻ y, g y ∂volume ∂volume :=
          setLIntegral_mono_ae' measurableSet_closedBall (Filter.Eventually.of_forall fun x hx => hinner x hx)
      _ = ENNReal.ofReal (4 * volume.real (Metric.closedBall (0 : Space) R)) * ∫⁻ y, g y ∂volume := by
          rw [setLIntegral_const, ENNReal.ofReal_mul (by norm_num), Measure.real,
            ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
          norm_num; ring
  have hhalf2 : (∫⁻ x in Metric.closedBall (0 : Space) R, ∫⁻ a in B₁, ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1,
      ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume ∂volume) ≤
      ENNReal.ofReal (4 * volume.real B₁) * ∫⁻ y, g y ∂volume := by
    have hmeas_xa : Measurable (fun p : Space × Space =>
        ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1, ‖w (p.2 + t • (p.1 - p.2))‖ₑ ^ 2 ∂volume) :=
      ((hw.measurable.comp (measurable_fst.snd.add (measurable_snd.smul (measurable_fst.fst.sub measurable_fst.snd)))).enorm.pow_const 2).lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_xa.aemeasurable]
    have hinner : ∀ a ∈ B₁,
        (∫⁻ x in Metric.closedBall (0 : Space) R, ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1,
            ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume) ≤ 4 * ∫⁻ y, g y ∂volume := by
      intro a ha
      have hmeas_xt : Measurable (fun p : Space × ℝ => ‖w (a + p.2 • (p.1 - a))‖ₑ ^ 2) :=
        (hw.measurable.comp (measurable_const.add (measurable_snd.smul (measurable_fst.sub measurable_const)))).enorm.pow_const 2
      rw [lintegral_lintegral_swap hmeas_xt.aemeasurable]
      calc (∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1, ∫⁻ x in Metric.closedBall (0 : Space) R,
              ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume)
          ≤ ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1, 8 * ∫⁻ y, g y ∂volume ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht => ?_)
            have ht_pos : (0 : ℝ) < t := by linarith [ht.1]
            calc (∫⁻ x in Metric.closedBall (0 : Space) R, ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume)
                ≤ ∫⁻ x in Metric.closedBall (0 : Space) R, g (t • x + (1 - t) • a) ∂volume := by
                  refine setLIntegral_mono_ae' measurableSet_closedBall (Filter.Eventually.of_forall fun x hx => ?_)
                  have heq : t • x + (1 - t) • a = a + t • (x - a) := by module
                  dsimp only [g]
                  rw [heq, Set.indicator_of_mem (hmem_comb ha hx ⟨by linarith [ht.1], ht.2⟩)]
              _ ≤ ∫⁻ x : Space, g (t • x + (1 - t) • a) ∂volume := setLIntegral_le_lintegral _ _
              _ = ENNReal.ofReal |(t ^ 3)⁻¹| * ∫⁻ y, g y ∂volume :=
                  lintegral_comp_smul_add hg_meas ht_pos.ne' ((1 - t) • a)
              _ ≤ 8 * ∫⁻ y, g y ∂volume := by
                  gcongr
                  have hle : |(t ^ 3)⁻¹| ≤ 8 := by
                    rw [abs_of_nonneg (by positivity)]
                    have hpow : (1 / 8 : ℝ) ≤ t ^ 3 := by
                      have hsq : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
                      nlinarith [ht.1]
                    rw [inv_le_comm₀ (by positivity) (by norm_num)]
                    linarith
                  calc ENNReal.ofReal |(t ^ 3)⁻¹| ≤ ENNReal.ofReal 8 := ENNReal.ofReal_le_ofReal hle
                    _ = 8 := by norm_num
        _ = 4 * ∫⁻ y, g y ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioc, mul_comm, ← mul_assoc]
            have h82 : ENNReal.ofReal ((1 : ℝ) - 1 / 2) * 8 = 4 := by
              rw [show (8 : ENNReal) = ENNReal.ofReal 8 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num)]
              norm_num
            rw [h82]
    calc (∫⁻ a in B₁, ∫⁻ x in Metric.closedBall (0 : Space) R, ∫⁻ t in Set.Ioc (1 / 2 : ℝ) 1,
            ‖w (a + t • (x - a))‖ₑ ^ 2 ∂volume ∂volume ∂volume)
        ≤ ∫⁻ _ in B₁, 4 * ∫⁻ y, g y ∂volume ∂volume :=
          setLIntegral_mono_ae' measurableSet_closedBall (Filter.Eventually.of_forall fun a ha => hinner a ha)
      _ = ENNReal.ofReal (4 * volume.real B₁) * ∫⁻ y, g y ∂volume := by
          rw [setLIntegral_const, ENNReal.ofReal_mul (by norm_num), Measure.real,
            ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, ENNReal.ofReal_ofNat]
          ring
  rw [hI_eq]
  calc (∫⁻ x in Metric.closedBall (0 : Space) R, ‖P x‖ₑ ^ 2 ∂volume)
      ≤ ENNReal.ofReal C₀ *
          (ENNReal.ofReal (4 * volume.real (Metric.closedBall (0 : Space) R)) * ∫⁻ y, g y ∂volume +
           ENNReal.ofReal (4 * volume.real B₁) * ∫⁻ y, g y ∂volume) :=
        hmain_step.trans (by gcongr)
    _ = ENNReal.ofReal C * ∫⁻ y, g y ∂volume := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hC₀_nn]

private lemma measurePreserving_sub_left_vol (x : Space) :
    MeasurePreserving (fun y : Space => x - y) (volume : Measure Space) volume := by
  have heq : (fun y : Space => x - y) = (fun y => x + y) ∘ (fun y => -y) := by
    ext y; simp [sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)

private lemma mollify_tendsto_L2 {u : Space → Space} (hu : LocallySquareIntegrable u)
    {R : ℝ} (_hR : 1 ≤ R) :
    Tendsto (fun n => eLpNorm (fun x => mollify u n x - u x) 2 (volume.restrict (Metric.closedBall (0 : Space) R)))
      atTop (𝓝 0) := by
  let B_big : Set Space := Metric.closedBall (0 : Space) (R + 1)
  let v₀ : Space → Space := Set.indicator B_big u
  have hv₀_mem : MemLp v₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall).mpr (hu B_big (isCompact_closedBall 0 (R + 1)))
  let v : Space → Space := hv₀_mem.1.mk v₀
  have hv_meas : Measurable v := hv₀_mem.1.stronglyMeasurable_mk.measurable
  have hv_ae : v₀ =ᵐ[volume] v := hv₀_mem.1.ae_eq_mk
  have hv_mem : MemLp v 2 volume := hv₀_mem.ae_eq hv_ae
  let vLp : Lp Space 2 (volume : Measure Space) := hv_mem.toLp v
  let T : Space → C(Space, Space) := fun y => ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have hT_cont : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.sub continuous_fst)
  have hT_mp : ∀ y : Space, MeasurePreserving (T y) (volume : Measure Space) volume := fun y =>
    measurePreserving_sub_right volume y
  have htrans_cont : Continuous (fun y : Space => Lp.compMeasurePreserving (T y) (hT_mp y) vLp) :=
    continuous_const.compMeasurePreservingLp hT_cont hT_mp (by norm_num)
  have htrans_zero : Lp.compMeasurePreserving (T 0) (hT_mp 0) vLp = vLp := by
    ext1
    filter_upwards [Lp.coeFn_compMeasurePreserving vLp (hT_mp 0)] with x hx
    simpa [T] using hx
  have hnorm_cont : Continuous (fun y : Space => ‖Lp.compMeasurePreserving (T y) (hT_mp y) vLp - vLp‖) :=
    continuous_norm.comp (htrans_cont.sub continuous_const)
  have hnorm_zero : ‖Lp.compMeasurePreserving (T 0) (hT_mp 0) vLp - vLp‖ = 0 := by
    rw [htrans_zero, sub_self, norm_zero]
  have heLp_shift : ∀ y : Space,
      (∫⁻ x : Space, ‖v (x - y) - v x‖ₑ ^ 2 ∂volume) =
        ENNReal.ofReal (‖Lp.compMeasurePreserving (T y) (hT_mp y) vLp - vLp‖ ^ 2) := by
    intro y
    have hae : (fun x => v (x - y) - v x) =ᵐ[volume]
        ⇑(Lp.compMeasurePreserving (T y) (hT_mp y) vLp - vLp) := by
      have h1 : (fun x => v (x - y)) =ᵐ[volume] ⇑(Lp.compMeasurePreserving (T y) (hT_mp y) vLp) := by
        have hcomp := (hT_mp y).quasiMeasurePreserving.ae_eq_comp hv_mem.coeFn_toLp
        filter_upwards [hcomp, Lp.coeFn_compMeasurePreserving vLp (hT_mp y)] with x hx1 hx2
        rw [hx2]; exact hx1.symm
      filter_upwards [h1, hv_mem.coeFn_toLp, Lp.coeFn_sub (Lp.compMeasurePreserving (T y) (hT_mp y) vLp) vLp] with x h1x h2x h3x
      rw [h3x, Pi.sub_apply, h1x, h2x]
    have hnorm_eq : ENNReal.ofReal ‖Lp.compMeasurePreserving (T y) (hT_mp y) vLp - vLp‖ =
        eLpNorm (fun x => v (x - y) - v x) 2 volume := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact (eLpNorm_congr_ae hae).symm
    have hsq := congrArg (fun z : ENNReal => z ^ 2) hnorm_eq
    rw [← ENNReal.ofReal_pow (norm_nonneg _)] at hsq
    rw [hsq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hpointwise : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : Space) R)),
      ‖mollify u n x - u x‖ₑ ^ 2 ≤ ∫⁻ y : Space, ENNReal.ofReal (moll n y) * ‖v (x - y) - v x‖ₑ ^ 2 ∂volume := by
    intro n
    have hv_ae_R : v₀ =ᵐ[volume.restrict (Metric.closedBall (0 : Space) R)] v :=
      ae_restrict_of_ae hv_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall, hv_ae_R] with x hx hvx
    have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx_big : x ∈ B_big := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hvx_eq : u x = v x := by
      have : v₀ x = u x := Set.indicator_of_mem hx_big u
      rw [← this, hvx]
    have hmoll_eq : mollify u n x = ∫ y : Space, moll n y • v (x - y) := by
      dsimp [mollify]
      rw [← integral_sub_left_eq_self (fun y => moll n (x - y) • u y) volume x]
      have hcomp_ae : (fun y => v₀ (x - y)) =ᵐ[volume] (fun y => v (x - y)) :=
        (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp hv_ae
      refine integral_congr_ae ?_
      filter_upwards [hcomp_ae] with y hy
      simp only [sub_sub_cancel]
      by_cases hy1 : ‖y‖ ≤ 1
      · have hxy : x - y ∈ B_big := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_sub_le x y).trans (add_le_add hx_le hy1)
        have h1 : v₀ (x - y) = u (x - y) := Set.indicator_of_mem hxy u
        rw [← h1, hy]
      · rw [moll_eq_zero_of_one_lt (not_le.mp hy1), zero_smul, zero_smul]
    have hcomp : MemLp (fun y => v (x - y)) 2 volume :=
      hv_mem.comp_measurePreserving (measurePreserving_sub_left_vol x)
    have hdiff_eq : mollify u n x - u x = ∫ y : Space, moll n y • (v (x - y) - v x) := by
      rw [hmoll_eq, hvx_eq]
      have h1 : Integrable (fun y => moll n y • v (x - y)) volume := by
        have hm2 : MemLp (moll n) 2 volume :=
          (mollBump n).continuous_normed.memLp_of_hasCompactSupport (mollBump n).hasCompactSupport_normed
        have hdom : Integrable (fun y => moll n y * ‖v (x - y)‖) volume :=
          hm2.integrable_mul hcomp.norm
        refine hdom.mono' ((mollBump n).continuous_normed.aestronglyMeasurable.smul hcomp.1)
          (Filter.Eventually.of_forall fun y => ?_)
        rw [norm_smul, moll, Real.norm_of_nonneg ((mollBump n).nonneg_normed y)]
      have h2 : Integrable (fun y => moll n y • v x) volume :=
        ((mollBump n).continuous_normed.integrable_of_hasCompactSupport (mollBump n).hasCompactSupport_normed).smul_const _
      rw [show (fun y => moll n y • (v (x - y) - v x)) = fun y => moll n y • v (x - y) - moll n y • v x by
        funext y; exact smul_sub (moll n y) (v (x - y)) (v x)]
      have hmint : (∫ y, moll n y) = 1 := (mollBump n).integral_normed
      rw [integral_sub h1 h2, integral_smul_const, hmint, one_smul]
    have hnorm_le : ‖mollify u n x - u x‖ ≤ ∫ y : Space, moll n y * ‖v (x - y) - v x‖ := by
      rw [hdiff_eq]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; ext y
      rw [norm_smul, moll, Real.norm_of_nonneg ((mollBump n).nonneg_normed y)]
    let m_val : ℝ := ∫ y : Space, moll n y * ‖v (x - y) - v x‖
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space) 1)) :=
      isFiniteMeasure_closedBall 1
    have hmv_int : Integrable (fun y => moll n y * ‖v (x - y) - v x‖) volume := by
      have hm2 : MemLp (moll n) 2 volume :=
        (mollBump n).continuous_normed.memLp_of_hasCompactSupport (mollBump n).hasCompactSupport_normed
      have hdiff_mem : MemLp (fun y => ‖v (x - y) - v x‖) 2 (volume.restrict (Metric.closedBall (0 : Space) 1)) :=
        ((hcomp.restrict _).sub (memLp_const (v x))).norm
      have hdom : Integrable (fun y => moll n y * ‖v (x - y) - v x‖) (volume.restrict (Metric.closedBall (0 : Space) 1)) :=
        (hm2.restrict _).integrable_mul hdiff_mem
      refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall (0 : Space) 1) ?_).mp hdom
      intro y hy; by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      exact hy.1 (moll_eq_zero_of_one_lt hnot)
    have hmv2_int : Integrable (fun y => moll n y * ‖v (x - y) - v x‖ ^ 2) volume := by
      obtain ⟨C, hC⟩ := (((mollBump n).continuous_normed (μ := volume)).norm).bounded_above_of_compact_support
        ((mollBump n).hasCompactSupport_normed (μ := volume)).norm
      have hC_nn : 0 ≤ C := le_trans (norm_nonneg (moll n 0)) (by simpa [moll] using hC 0)
      have hdiff_sq : IntegrableOn (fun y => ‖v (x - y) - v x‖ ^ 2) (Metric.closedBall (0 : Space) 1) volume := by
        have hmem := (hcomp.restrict (Metric.closedBall (0 : Space) 1)).sub (memLp_const (v x))
        exact (memLp_two_iff_integrable_sq_norm hmem.1).mp hmem
      have hon : IntegrableOn (fun y => moll n y * ‖v (x - y) - v x‖ ^ 2) (Metric.closedBall (0 : Space) 1) volume := by
        refine (hdiff_sq.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
        · exact (mollBump n).continuous_normed.aestronglyMeasurable.mul
            (((hcomp.restrict _).sub (memLp_const (v x))).1.norm.pow 2)
        · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right (by simpa [moll] using hC y) (sq_nonneg _)
      refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall (0 : Space) 1) ?_).mp hon
      intro y hy; by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      exact hy.1 (moll_eq_zero_of_one_lt hnot)
    have hm_int : Integrable (moll n) volume :=
      (mollBump n).continuous_normed.integrable_of_hasCompactSupport (mollBump n).hasCompactSupport_normed
    have hnn : 0 ≤ ∫ y : Space, moll n y * (‖v (x - y) - v x‖ - m_val) ^ 2 :=
      integral_nonneg fun y => mul_nonneg ((mollBump n).nonneg_normed y) (sq_nonneg _)
    have hsub_int : Integrable (fun y => moll n y * ‖v (x - y) - v x‖ ^ 2 - (2 * m_val) * (moll n y * ‖v (x - y) - v x‖)) volume :=
      hmv2_int.sub (hmv_int.const_mul (2 * m_val))
    have hexp : (∫ y : Space, moll n y * (‖v (x - y) - v x‖ - m_val) ^ 2) =
        (∫ y : Space, moll n y * ‖v (x - y) - v x‖ ^ 2) - m_val ^ 2 := by
      have hfun : (fun y => moll n y * (‖v (x - y) - v x‖ - m_val) ^ 2) =
          fun y => (moll n y * ‖v (x - y) - v x‖ ^ 2 - (2 * m_val) * (moll n y * ‖v (x - y) - v x‖)) +
            (m_val ^ 2) * moll n y := by ext y; ring
      have hmint : (∫ y, moll n y) = 1 := (mollBump n).integral_normed
      rw [hfun, integral_add hsub_int (hm_int.const_mul (m_val ^ 2)),
        integral_sub hmv2_int (hmv_int.const_mul (2 * m_val)), integral_const_mul, integral_const_mul, hmint]
      change (∫ y, moll n y * ‖v (x - y) - v x‖ ^ 2) - 2 * m_val * m_val + m_val ^ 2 * 1 = _
      ring
    have hsq_real : ‖mollify u n x - u x‖ ^ 2 ≤ ∫ y : Space, moll n y * ‖v (x - y) - v x‖ ^ 2 := by
      have hsq : ‖mollify u n x - u x‖ ^ 2 ≤ m_val ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      linarith
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    calc ENNReal.ofReal (‖mollify u n x - u x‖ ^ 2)
        ≤ ENNReal.ofReal (∫ y : Space, moll n y * ‖v (x - y) - v x‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq_real
      _ = ∫⁻ y : Space, ENNReal.ofReal (moll n y * ‖v (x - y) - v x‖ ^ 2) ∂volume :=
          ofReal_integral_eq_lintegral_ofReal hmv2_int
            (Filter.Eventually.of_forall fun y => mul_nonneg ((mollBump n).nonneg_normed y) (sq_nonneg _))
      _ = ∫⁻ y : Space, ENNReal.ofReal (moll n y) * ‖v (x - y) - v x‖ₑ ^ 2 ∂volume := by
          congr 1; ext y
          rw [moll, ENNReal.ofReal_mul ((mollBump n).nonneg_normed y), ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm]
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨ε.toReal / 2, by linarith, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
  have hcont0 : ContinuousAt (fun y : Space => ‖Lp.compMeasurePreserving (T y) (hT_mp y) vLp - vLp‖) 0 :=
    hnorm_cont.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 r hr_pos
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  refine ⟨N, fun n hn => ?_⟩
  have hrad : ((n : ℝ) + 1)⁻¹ < δ := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [inv_lt_comm₀ hpos hδ_pos]
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hbound_sq : (∫⁻ x in Metric.closedBall (0 : Space) R, ‖mollify u n x - u x‖ₑ ^ 2 ∂volume) ≤
      ENNReal.ofReal (r ^ 2) := by
    have hmeas_xy : AEMeasurable (fun p : Space × Space =>
        ENNReal.ofReal (moll n p.2) * ‖v (p.1 - p.2) - v p.1‖ₑ ^ 2) (volume.prod volume) := by
      have h1 : Measurable (fun p : Space × Space => ENNReal.ofReal (moll n p.2)) :=
        ((mollBump n).continuous_normed.measurable.comp measurable_snd).ennreal_ofReal
      have h2 : Measurable (fun p : Space × Space => v (p.1 - p.2)) :=
        hv_meas.comp (measurable_fst.sub measurable_snd)
      have h3 : Measurable (fun p : Space × Space => v p.1) :=
        hv_meas.comp measurable_fst
      exact (h1.mul ((h2.sub h3).enorm.pow_const 2)).aemeasurable
    calc (∫⁻ x in Metric.closedBall (0 : Space) R, ‖mollify u n x - u x‖ₑ ^ 2 ∂volume)
        ≤ ∫⁻ x in Metric.closedBall (0 : Space) R,
            ∫⁻ y : Space, ENNReal.ofReal (moll n y) * ‖v (x - y) - v x‖ₑ ^ 2 ∂volume ∂volume :=
          lintegral_mono_ae (hpointwise n)
      _ ≤ ∫⁻ x : Space, ∫⁻ y : Space, ENNReal.ofReal (moll n y) * ‖v (x - y) - v x‖ₑ ^ 2 ∂volume ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ y : Space, ∫⁻ x : Space, ENNReal.ofReal (moll n y) * ‖v (x - y) - v x‖ₑ ^ 2 ∂volume ∂volume :=
          lintegral_lintegral_swap hmeas_xy
      _ ≤ ∫⁻ y : Space, ENNReal.ofReal (moll n y) * ENNReal.ofReal (r ^ 2) ∂volume := by
          refine lintegral_mono fun y => ?_
          rw [lintegral_const_mul'' _ (by
            have h1 := hv_mem.1.comp_measurePreserving (measurePreserving_sub_right volume y)
            exact (h1.sub hv_mem.1).enorm.pow_const 2)]
          by_cases hy : ‖y‖ < δ
          · gcongr
            rw [heLp_shift y]
            have hd := hδ (by simpa [dist_zero_right] using hy)
            rw [hnorm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hd.le 2)
          · have hm0 : moll n y = 0 := by
              by_contra hne
              have hmem : y ∈ Function.support (moll n) := hne
              rw [moll, ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
              change ‖y‖ < ((n : ℝ) + 1)⁻¹ at hmem
              linarith [not_lt.mp hy]
            simp [hm0]
      _ = ENNReal.ofReal (r ^ 2) := by
          have hm_meas : Measurable (fun y => ENNReal.ofReal (moll n y)) :=
            (mollBump n).continuous_normed.measurable.ennreal_ofReal
          rw [lintegral_mul_const _ hm_meas]
          have hm_int : Integrable (moll n) volume :=
            (mollBump n).continuous_normed.integrable_of_hasCompactSupport (mollBump n).hasCompactSupport_normed
          have h1 : (∫⁻ y : Space, ENNReal.ofReal (moll n y) ∂volume) = 1 := by
            rw [← ofReal_integral_eq_lintegral_ofReal hm_int (Filter.Eventually.of_forall (mollBump n).nonneg_normed),
              moll, (mollBump n).integral_normed, ENNReal.ofReal_one]
          rw [h1, one_mul]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hle_r : (∫⁻ x in Metric.closedBall (0 : Space) R, ‖mollify u n x - u x‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ ≤
      ENNReal.ofReal r := by
    have heq2 : (∫⁻ x in Metric.closedBall (0 : Space) R, ‖mollify u n x - u x‖ₑ ^ (2 : ℝ) ∂volume) =
        ∫⁻ x in Metric.closedBall (0 : Space) R, ‖mollify u n x - u x‖ₑ ^ 2 ∂volume := by
      congr 1; ext x; exact ENNReal.rpow_two _
    rw [heq2]
    calc (∫⁻ x in Metric.closedBall (0 : Space) R, ‖mollify u n x - u x‖ₑ ^ 2 ∂volume) ^ (2 : ℝ)⁻¹
        ≤ (ENNReal.ofReal (r ^ 2)) ^ (2 : ℝ)⁻¹ := ENNReal.rpow_le_rpow hbound_sq (by norm_num)
      _ = ENNReal.ofReal r := by
          rw [ENNReal.ofReal_pow hr_pos.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  exact hle_r.trans hr_lt.le

private lemma integral_grad_mul_test {p : Space → ℝ} {w : Space → Space}
    (hw : Continuous w) (hp : ∀ x, HasFDerivAt p (innerSL ℝ (w x)) x)
    (φ : Test) (i : Fin 3) :
    (∫ x, (w x) i * φ x) = -(∫ x, p x * testPartial i φ x) := by
  let f : Space → ℝ := fun x => p x * φ x
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hf_supp : HasCompactSupport f := φ.hasCompactSupport.mul_left
  obtain ⟨R, hR⟩ := hf_supp.isBounded.subset_closedBall (0 : Space)
  have hR_nn : 0 ≤ max R 1 := by positivity
  let R₀ : ℝ := max R 1
  have hf_zero : ∀ x : Space, R₀ < ‖x‖ → f x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : Space) R := hR (subset_tsupport f hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have : R ≤ R₀ := le_max_left R 1
    linarith
  have hf_fderiv : ∀ x : Space, HasFDerivAt f
      (p x • fderiv ℝ (⇑φ) x + φ x • innerSL ℝ (w x)) x := fun x =>
    (hp x).mul (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hdf_cont : Continuous (fun x => p x • fderiv ℝ (⇑φ) x + φ x • innerSL ℝ (w x)) :=
    (hp_cont.smul (φ.contDiff.continuous_fderiv (by simp))).add
      (φ.continuous.smul ((innerSL ℝ).continuous.comp hw))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) (R₀ + 2)).exists_bound_of_continuousOn hdf_cont.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self (by positivity)))
  let h : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  let G : ℕ → Space → ℝ := fun n x => (h n)⁻¹ * (f (x + h n • eVec i) - f x)
  have hf_cont : Continuous f := hp_cont.mul φ.continuous
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hG_zero : ∀ n : ℕ, (∫ x : Space, G n x) = 0 := by
    intro n
    dsimp [G]
    rw [integral_const_mul]
    have hshift : Integrable (fun x : Space => f (x + h n • eVec i)) volume :=
      hf_int.comp_add_right (h n • eVec i)
    rw [integral_sub hshift hf_int, integral_add_right_eq_self f (h n • eVec i), sub_self, mul_zero]
  let bound : Space → ℝ := Set.indicator (Metric.closedBall (0 : Space) (R₀ + 1)) (fun _ => M)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) volume := fun n =>
    (continuous_const.mul ((hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont)).aestronglyMeasurable
  have he_norm : ‖eVec i‖ = 1 := by simp [eVec, PiLp.norm_single]
  have hG_bound : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖G n x‖ ≤ bound x := by
    intro n
    refine Filter.Eventually.of_forall fun x => ?_
    have hh_pos : 0 < h n := by dsimp [h]; positivity
    have hh_le : h n ≤ 1 := by
      dsimp [h]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    by_cases hx : x ∈ Metric.closedBall (0 : Space) (R₀ + 1)
    · dsimp [bound]; rw [Set.indicator_of_mem hx]
      have hx_le : ‖x‖ ≤ R₀ + 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hx2 : x ∈ Metric.closedBall (0 : Space) (R₀ + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hxh2 : x + h n • eVec i ∈ Metric.closedBall (0 : Space) (R₀ + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖x + h n • eVec i‖ ≤ ‖x‖ + ‖h n • eVec i‖ := norm_add_le _ _
          _ = ‖x‖ + h n := by rw [norm_smul, Real.norm_of_nonneg hh_pos.le, he_norm, mul_one]
          _ ≤ R₀ + 2 := by linarith
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => (hf_fderiv y).hasFDerivWithinAt) hM (convex_closedBall (0 : Space) (R₀ + 2)) hx2 hxh2
      change ‖(h n)⁻¹ * (f (x + h n • eVec i) - f x)‖ ≤ M
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
      calc (h n)⁻¹ * ‖f (x + h n • eVec i) - f x‖
          ≤ (h n)⁻¹ * (M * ‖(x + h n • eVec i) - x‖) := mul_le_mul_of_nonneg_left hmvt (by positivity)
        _ = (h n)⁻¹ * (M * h n) := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh_pos.le, he_norm, mul_one]
        _ = M := by field_simp [hh_pos.ne']
    · dsimp [bound]; rw [Set.indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hfx : f x = 0 := hf_zero x (by linarith)
      have hfxh : f (x + h n • eVec i) = 0 := by
        refine hf_zero (x + h n • eVec i) ?_
        have h1 := norm_sub_norm_le x (-(h n • eVec i))
        rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hh_pos.le, he_norm, mul_one] at h1
        linarith
      simp [G, hfx, hfxh]
  have hG_lim : ∀ᵐ x ∂volume, Tendsto (fun n => G n x) atTop
      (𝓝 ((w x) i * φ x + p x * testPartial i φ x)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hderiv : HasDerivAt (fun t : ℝ => f (x + t • eVec i))
        ((w x) i * φ x + p x * testPartial i φ x) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • eVec i) (eVec i) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec i)).const_add x
      have h2 := (hf_fderiv (x + (0 : ℝ) • eVec i)).comp_hasDerivAt (0 : ℝ) h1
      simp only [zero_smul, add_zero] at h2
      have heq : (p x • fderiv ℝ (⇑φ) x + φ x • innerSL ℝ (w x)) (eVec i) =
          (w x) i * φ x + p x * testPartial i φ x := by
        simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, eVec,
          EuclideanSpace.inner_single_right, one_mul, conj_trivial]
        change p x * testPartial i φ x + φ x * (w x) i = _
        ring
      rwa [heq] at h2
    have hsl := hderiv.tendsto_slope_zero_right
    have hh_tend : Tendsto h atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n => by
          change (0 : ℝ) < ((n : ℝ) + 1)⁻¹
          positivity)
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := hsl.comp hh_tend
    refine hcomp.congr fun n => ?_
    simp [G]
  have htend := tendsto_integral_of_dominated_convergence bound hG_meas hbound_int hG_bound hG_lim
  simp_rw [hG_zero] at htend
  have hsum_zero : (∫ x : Space, (w x) i * φ x + p x * testPartial i φ x) = 0 :=
    (tendsto_nhds_unique tendsto_const_nhds htend).symm
  have hint1 : Integrable (fun x : Space => (w x) i * φ x) volume :=
    ((EuclideanSpace.proj i).continuous.comp hw |>.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have hint2 : Integrable (fun x : Space => p x * testPartial i φ x) volume := by
    have hcont : Continuous (fun x => p x * testPartial i φ x) :=
      hp_cont.mul ((partialTest i φ).continuous.congr fun x => partialTest_apply i φ x)
    have hsupp : HasCompactSupport (fun x => p x * testPartial i φ x) := by
      have hs : HasCompactSupport (fun x => p x * partialTest i φ x) :=
        (partialTest i φ).hasCompactSupport.mul_left
      simpa [partialTest_apply] using hs
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [integral_add hint1 hint2] at hsum_zero
  linarith

private lemma curl_zero_imp_grad (u : Space → Space) (hu : LocallySquareIntegrable u)
    (hcurl : HasWeakCurl u 0) :
    ∃ p : Space → ℝ, IsLocalSobolevGradient p u := by
  choose p hp_fderiv hp_avg using fun n : ℕ => exists_potential_mollify hu hcurl n
  have hp_cont : ∀ n : ℕ, Continuous (p n) := fun n =>
    continuous_iff_continuousAt.mpr fun x => (hp_fderiv n x).continuousAt
  have hu_moll_cont : ∀ n : ℕ, Continuous (mollify u n) := fun n =>
    continuous_iff_continuousAt.mpr fun x => (mollify_hasFDerivAt hu n x).continuousAt
  -- For each radius k + 1, p n is Cauchy in Lp ℝ 2 (volume.restrict (closedBall 0 (k + 1)))!
  have hex_lim : ∀ k : ℕ, ∃ P : Lp ℝ 2 (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))),
      Tendsto (fun n => (lsi_of_continuous (hp_cont n) _ (isCompact_closedBall 0 ((k : ℝ) + 1))).toLp (p n))
        atTop (𝓝 P) := by
    intro k
    let R : ℝ := (k : ℝ) + 1
    have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
    let μR : Measure Space := volume.restrict (Metric.closedBall (0 : Space) R)
    let μbig : Measure Space := volume.restrict (Metric.closedBall (0 : Space) (R + 1))
    let pLp : ℕ → Lp ℝ 2 μR := fun n =>
      (lsi_of_continuous (hp_cont n) _ (isCompact_closedBall 0 R)).toLp (p n)
    have hC_exists : ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ,
        eLpNorm (fun x => p m x - p n x) 2 μR ≤
          ENNReal.ofReal (Real.sqrt C) * eLpNorm (fun y => mollify u m y - mollify u n y) 2 μbig := by
      let B₁ : Set Space := Metric.closedBall (0 : Space) 1
      let C_unif : ℝ := ((volume.real B₁)⁻¹ * (R + 1) ^ 2) *
        (4 * volume.real (Metric.closedBall (0 : Space) R) + 4 * volume.real B₁)
      have hC_unif_nn : 0 ≤ C_unif := by
        have hvol_nn : 0 ≤ volume.real B₁ := ENNReal.toReal_nonneg
        have hvolR_nn : 0 ≤ volume.real (Metric.closedBall (0 : Space) R) := ENNReal.toReal_nonneg
        positivity
      refine ⟨C_unif, hC_unif_nn, fun m n => ?_⟩
      let w : Space → Space := fun y => mollify u m y - mollify u n y
      have hw_cont : Continuous w := (hu_moll_cont m).sub (hu_moll_cont n)
      have hp_diff : (fun x => p m x - p n x) = fun x => (volume.real B₁)⁻¹ *
          ∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1, @inner ℝ Space _ (w (a + t • (x - a))) (x - a) := by
        ext x
        rw [hp_avg m x, hp_avg n x, ← mul_sub]
        congr 1
        have hint_a : ∀ l : ℕ, IntegrableOn (fun a => ∫ t in Set.Ioc (0 : ℝ) 1,
            @inner ℝ Space _ (mollify u l (a + t • (x - a))) (x - a)) B₁ volume := by
          intro l
          have hc' : Continuous (fun a => ∫ t in (0 : ℝ)..1,
              @inner ℝ Space _ (mollify u l (a + t • (x - a))) (x - a)) := by
            refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
            exact ((hu_moll_cont l).comp (continuous_fst.add (continuous_snd.smul (continuous_const.sub continuous_fst)))).inner
              (continuous_const.sub continuous_fst)
          exact (hc'.congr fun a => intervalIntegral.integral_of_le zero_le_one).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 1)
        rw [← integral_sub (hint_a m) (hint_a n)]
        congr 1; ext a
        have hint_t : ∀ l : ℕ, IntegrableOn (fun t =>
            @inner ℝ Space _ (mollify u l (a + t • (x - a))) (x - a)) (Set.Ioc (0 : ℝ) 1) volume := fun l =>
          ((((hu_moll_cont l).comp (continuous_const.add (continuous_id.smul continuous_const))).inner
            continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        rw [← integral_sub (hint_t m) (hint_t n)]
        congr 1; ext t
        simp [w, inner_sub_left]
      have hsq := radial_avg_L2_bound hw_cont hR
      dsimp only at hsq
      have hsq' : (∫⁻ x in Metric.closedBall (0 : Space) R, ‖p m x - p n x‖ₑ ^ 2 ∂volume) ≤
          ENNReal.ofReal C_unif * ∫⁻ y in Metric.closedBall (0 : Space) (R + 1), ‖w y‖ₑ ^ 2 ∂volume := by
        have heq_int : (∫⁻ x in Metric.closedBall (0 : Space) R, ‖p m x - p n x‖ₑ ^ 2 ∂volume) =
            ∫⁻ x in Metric.closedBall (0 : Space) R,
              ‖(volume.real B₁)⁻¹ * ∫ a in B₁, ∫ t in Set.Ioc (0 : ℝ) 1,
                @inner ℝ Space _ (w (a + t • (x - a))) (x - a)‖ₑ ^ 2 ∂volume := by
          congr 1; ext x; rw [congrFun hp_diff x]
        rw [heq_int]; exact hsq
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
      calc (∫⁻ x in Metric.closedBall (0 : Space) R, ‖p m x - p n x‖ₑ ^ 2 ∂volume) ^ (2 : ℝ)⁻¹
          ≤ (ENNReal.ofReal C_unif * ∫⁻ y in Metric.closedBall (0 : Space) (R + 1), ‖w y‖ₑ ^ 2 ∂volume) ^ (2 : ℝ)⁻¹ :=
            ENNReal.rpow_le_rpow hsq' (by norm_num)
        _ = (ENNReal.ofReal C_unif) ^ (2 : ℝ)⁻¹ *
              (∫⁻ y in Metric.closedBall (0 : Space) (R + 1), ‖w y‖ₑ ^ 2 ∂volume) ^ (2 : ℝ)⁻¹ :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt C_unif) *
              (∫⁻ y in Metric.closedBall (0 : Space) (R + 1), ‖w y‖ₑ ^ 2 ∂volume) ^ (2 : ℝ)⁻¹ := by
            congr 1
            rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hC_unif_nn (by norm_num), one_div]
    obtain ⟨C, hC_nn, hC_bound⟩ := hC_exists
    have hdist_le : ∀ m n : ℕ,
        dist (pLp m) (pLp n) ≤ Real.sqrt C *
          ((eLpNorm (fun y => mollify u m y - u y) 2 μbig).toReal +
           (eLpNorm (fun y => mollify u n y - u y) 2 μbig).toReal) := by
      intro m n
      rw [dist_eq_norm, Lp.norm_def]
      have hae : ⇑(pLp m - pLp n) =ᵐ[μR] fun x => p m x - p n x := by
        filter_upwards [Lp.coeFn_sub (pLp m) (pLp n),
          (lsi_of_continuous (hp_cont m) _ (isCompact_closedBall 0 R)).coeFn_toLp,
          (lsi_of_continuous (hp_cont n) _ (isCompact_closedBall 0 R)).coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [eLpNorm_congr_ae hae]
      have htri : eLpNorm (fun y => mollify u m y - mollify u n y) 2 μbig ≤
          eLpNorm (fun y => mollify u m y - u y) 2 μbig + eLpNorm (fun y => mollify u n y - u y) 2 μbig := by
        have hfun : (fun y => mollify u m y - mollify u n y) =
            (fun y => mollify u m y - u y) - (fun y => mollify u n y - u y) := by
          ext y; simp
        rw [hfun]
        have hm1 : AEStronglyMeasurable (fun y => mollify u m y - u y) μbig :=
          (hu_moll_cont m).aestronglyMeasurable.sub (hu _ (isCompact_closedBall 0 (R + 1))).1
        have hm2 : AEStronglyMeasurable (fun y => mollify u n y - u y) μbig :=
          (hu_moll_cont n).aestronglyMeasurable.sub (hu _ (isCompact_closedBall 0 (R + 1))).1
        exact eLpNorm_sub_le hm1 hm2 one_le_two
      have hfin_m : eLpNorm (fun y => mollify u m y - u y) 2 μbig ≠ ⊤ :=
        ((lsi_of_continuous (hu_moll_cont m) _ (isCompact_closedBall 0 (R + 1))).sub
          (hu _ (isCompact_closedBall 0 (R + 1)))).eLpNorm_lt_top.ne
      have hfin_n : eLpNorm (fun y => mollify u n y - u y) 2 μbig ≠ ⊤ :=
        ((lsi_of_continuous (hu_moll_cont n) _ (isCompact_closedBall 0 (R + 1))).sub
          (hu _ (isCompact_closedBall 0 (R + 1)))).eLpNorm_lt_top.ne
      have hle_enn : eLpNorm (fun x => p m x - p n x) 2 μR ≤
          ENNReal.ofReal (Real.sqrt C) *
            (eLpNorm (fun y => mollify u m y - u y) 2 μbig + eLpNorm (fun y => mollify u n y - u y) 2 μbig) :=
        (hC_bound m n).trans (by gcongr)
      have hrhs_fin : ENNReal.ofReal (Real.sqrt C) *
          (eLpNorm (fun y => mollify u m y - u y) 2 μbig + eLpNorm (fun y => mollify u n y - u y) 2 μbig) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_m, hfin_n⟩)
      have htoReal := ENNReal.toReal_mono hrhs_fin hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg C),
        ENNReal.toReal_add hfin_m hfin_n] at htoReal
      exact htoReal
    have htend_big : Tendsto (fun n => (eLpNorm (fun y => mollify u n y - u y) 2 μbig).toReal) atTop (𝓝 0) := by
      have h1 := mollify_tendsto_L2 hu (R := R + 1) (by linarith)
      have h2 := (ENNReal.continuousAt_toReal (by norm_num : (0 : ENNReal) ≠ ⊤)).tendsto.comp h1
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h2
    have hcauchy : CauchySeq pLp := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let K : ℝ := Real.sqrt C + 1
      have hK_pos : 0 < K := by dsimp [K]; positivity
      have hev := (Metric.tendsto_atTop.mp htend_big) (ε / (2 * K)) (by positivity)
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun m hm n hn => ?_⟩
      have hm_lt : (eLpNorm (fun y => mollify u m y - u y) 2 μbig).toReal < ε / (2 * K) := by
        have := hN m hm
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
      have hn_lt : (eLpNorm (fun y => mollify u n y - u y) 2 μbig).toReal < ε / (2 * K) := by
        have := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
      have hsum_lt : (eLpNorm (fun y => mollify u m y - u y) 2 μbig).toReal +
          (eLpNorm (fun y => mollify u n y - u y) 2 μbig).toReal < ε / K := by
        have h2 : ε / (2 * K) + ε / (2 * K) = ε / K := by ring
        linarith
      calc dist (pLp m) (pLp n)
          ≤ Real.sqrt C * ((eLpNorm (fun y => mollify u m y - u y) 2 μbig).toReal +
              (eLpNorm (fun y => mollify u n y - u y) 2 μbig).toReal) := hdist_le m n
        _ ≤ K * ((eLpNorm (fun y => mollify u m y - u y) 2 μbig).toReal +
              (eLpNorm (fun y => mollify u n y - u y) 2 μbig).toReal) := by
            refine mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hsum_lt hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    exact cauchySeq_tendsto_of_complete hcauchy
  choose P hP using hex_lim
  -- Consistency: on closedBall 0 (k + 1), P k and P m agree a.e. whenever k ≤ m!
  have hP_compat : ∀ k m : ℕ, k ≤ m →
      (⇑(P k) : Space → ℝ) =ᵐ[volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))] ⇑(P m) := by
    intro k m hkm
    have hsub : Metric.closedBall (0 : Space) ((k : ℝ) + 1) ⊆ Metric.closedBall (0 : Space) ((m : ℝ) + 1) := by
      have hkm' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      exact Metric.closedBall_subset_closedBall (by linarith)
    have hPk_tend : Tendsto (fun n => eLpNorm (fun x => p n x - P k x) 2
        (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (hP k))
      have h2 := ENNReal.continuous_ofReal.tendsto 0 |>.comp h1
      simp only [ENNReal.ofReal_zero] at h2
      refine h2.congr fun n => ?_
      dsimp only [Function.comp_apply]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub _ (P k),
        (lsi_of_continuous (hp_cont n) _ (isCompact_closedBall 0 ((k : ℝ) + 1))).coeFn_toLp] with x h1x h2x
      rw [h1x, Pi.sub_apply, h2x]
    have hPm_tend : Tendsto (fun n => eLpNorm (fun x => p n x - P m x) 2
        (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (hP m))
      have h2 := ENNReal.continuous_ofReal.tendsto 0 |>.comp h1
      simp only [ENNReal.ofReal_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun n => ?_
      dsimp only [Function.comp_apply]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      have hae : ⇑((lsi_of_continuous (hp_cont n) _ (isCompact_closedBall 0 ((m : ℝ) + 1))).toLp (p n) - P m) =ᵐ[volume.restrict (Metric.closedBall (0 : Space) ((m : ℝ) + 1))]
          fun x => p n x - P m x := by
        filter_upwards [Lp.coeFn_sub _ (P m),
          (lsi_of_continuous (hp_cont n) _ (isCompact_closedBall 0 ((m : ℝ) + 1))).coeFn_toLp] with x h1x h2x
        rw [h1x, Pi.sub_apply, h2x]
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
    have hzero : eLpNorm (fun x => P k x - P m x) 2
        (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) = 0 := by
      have hle : ∀ n : ℕ, eLpNorm (fun x => P k x - P m x) 2
          (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) ≤
          eLpNorm (fun x => p n x - P k x) 2 (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) +
          eLpNorm (fun x => p n x - P m x) 2 (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) := by
        intro n
        have hfun : (fun x => P k x - P m x) = (fun x => p n x - P m x) - (fun x => p n x - P k x) := by
          ext x; dsimp only [Pi.sub_apply]; ring
        have hm1 : AEStronglyMeasurable (fun x => p n x - P m x) (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) :=
          (hp_cont n).aestronglyMeasurable.sub ((Lp.aestronglyMeasurable (P m)).mono_measure (Measure.restrict_mono hsub le_rfl))
        have hm2 : AEStronglyMeasurable (fun x => p n x - P k x) (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) :=
          (hp_cont n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (P k))
        calc eLpNorm (fun x => P k x - P m x) 2 (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1)))
            = eLpNorm ((fun x => p n x - P m x) - (fun x => p n x - P k x)) 2
                (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) := by rw [hfun]
          _ ≤ eLpNorm (fun x => p n x - P m x) 2 (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) +
              eLpNorm (fun x => p n x - P k x) 2 (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) :=
              eLpNorm_sub_le hm1 hm2 one_le_two
          _ = _ := add_comm _ _
      have hsum_tend : Tendsto (fun n =>
          eLpNorm (fun x => p n x - P k x) 2 (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) +
          eLpNorm (fun x => p n x - P m x) 2 (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1)))) atTop (𝓝 0) := by
        simpa using hPk_tend.add hPm_tend
      exact le_antisymm (ge_of_tendsto hsum_tend (Filter.Eventually.of_forall hle)) zero_le
    have hm_diff : AEStronglyMeasurable (fun x => P k x - P m x)
        (volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))) :=
      (Lp.aestronglyMeasurable (P k)).sub
        ((Lp.aestronglyMeasurable (P m)).mono_measure (Measure.restrict_mono hsub le_rfl))
    have hae0 := (eLpNorm_eq_zero_iff hm_diff (by norm_num)).mp hzero
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp hx
  -- Glue global potential pGlobal by shells!
  let pGlobal : Space → ℝ := fun x => P (Nat.floor ‖x‖) x
  have hpGlobal_ae : ∀ N : ℕ,
      pGlobal =ᵐ[volume.restrict (Metric.closedBall (0 : Space) ((N : ℝ) + 1))] ⇑(P N) := by
    intro N
    have hall : ∀ k : ℕ, k ≤ N →
        ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : Space) ((N : ℝ) + 1))),
          x ∈ Metric.closedBall (0 : Space) ((k : ℝ) + 1) → P k x = P N x := by
      intro k hkm
      have hae : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : Space) ((k : ℝ) + 1))), P k x = P N x :=
        hP_compat k N hkm
      rw [ae_restrict_iff' measurableSet_closedBall] at hae ⊢
      filter_upwards [hae] with x hx _ hxk
      exact hx hxk
    have hfin : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : Space) ((N : ℝ) + 1))),
        ∀ k ∈ Finset.range (N + 1), x ∈ Metric.closedBall (0 : Space) ((k : ℝ) + 1) → P k x = P N x := by
      rw [Filter.eventually_all_finset]
      intro k hk
      exact hall k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hnext : (⇑(P (N + 1)) : Space → ℝ) =ᵐ[volume.restrict (Metric.closedBall (0 : Space) ((N : ℝ) + 1))] ⇑(P N) :=
      (hP_compat N (N + 1) (Nat.le_succ N)).symm
    filter_upwards [ae_restrict_mem measurableSet_closedBall, hfin, hnext] with x hx hcompat hnextx
    have hx_le : ‖x‖ ≤ (N : ℝ) + 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    by_cases hlt : ‖x‖ < (N : ℝ) + 1
    · have hk_lt : Nat.floor ‖x‖ < N + 1 := by
        rw [Nat.floor_lt (norm_nonneg x)]
        exact_mod_cast hlt
      have hx_k : x ∈ Metric.closedBall (0 : Space) ((Nat.floor ‖x‖ : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (Nat.lt_floor_add_one ‖x‖).le
      exact hcompat (Nat.floor ‖x‖) (Finset.mem_range.mpr hk_lt) hx_k
    · have heq : ‖x‖ = (N : ℝ) + 1 := le_antisymm hx_le (not_lt.mp hlt)
      have hfl : Nat.floor ‖x‖ = N + 1 := by
        rw [heq]; exact_mod_cast Nat.floor_natCast (N + 1)
      dsimp [pGlobal]
      rw [hfl]
      exact hnextx
  have hpGlobal_lsi : LocallySquareIntegrable pGlobal := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space)
    let N : ℕ := Nat.ceil (max R 0)
    have hsub : K ⊆ Metric.closedBall (0 : Space) ((N : ℝ) + 1) :=
      hR.trans (Metric.closedBall_subset_closedBall (by
        have h1 : max R 0 ≤ (N : ℝ) := Nat.le_ceil _
        have h2 : R ≤ max R 0 := le_max_left R 0
        linarith))
    have hmemN : MemLp pGlobal 2 (volume.restrict (Metric.closedBall (0 : Space) ((N : ℝ) + 1))) :=
      (Lp.memLp (P N)).ae_eq (hpGlobal_ae N).symm
    exact hmemN.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine ⟨pGlobal, hpGlobal_lsi, hu, fun φ i => ?_⟩
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : Space)
  let N : ℕ := Nat.ceil (max R 0)
  let B : Set Space := Metric.closedBall (0 : Space) ((N : ℝ) + 1)
  have hsub_supp : tsupport (⇑φ) ⊆ B :=
    hR.trans (Metric.closedBall_subset_closedBall (by
      have h1 : max R 0 ≤ (N : ℝ) := Nat.le_ceil _
      have h2 : R ≤ max R 0 := le_max_left R 0
      linarith))
  have hsub_dsupp : tsupport (⇑(partialTest i φ)) ⊆ B := by
    refine Set.Subset.trans ?_ hsub_supp
    have heq : (⇑(partialTest i φ) : Space → ℝ) = fun x => fderiv ℝ (⇑φ) x (eVec i) := by
      ext x; exact partialTest_apply i φ x
    rw [heq]
    intro x hx
    by_contra hnot
    have hopen : IsOpen (tsupport (⇑φ))ᶜ := isClosed_tsupport (⇑φ) |>.isOpen_compl
    have hderiv0 : (fun y => fderiv ℝ (⇑φ) y (eVec i)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hnot] with y hy
      have hev_y : (⇑φ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [hev_y.fderiv_eq]; simp
    exact notMem_tsupport_iff_eventuallyEq.mpr hderiv0 hx
  have hibp_n : ∀ n : ℕ, (∫ x, (mollify u n x) i * φ x) = -(∫ x, p n x * testPartial i φ x) := fun n =>
    integral_grad_mul_test (hu_moll_cont n) (hp_fderiv n) φ i
  have hlhs_tend : Tendsto (fun n => ∫ x, (mollify u n x) i * φ x) atTop (𝓝 (∫ x, (u x) i * φ x)) := by
    have hu_tend := mollify_tendsto_L2 hu (R := (N : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hφ_mem : MemLp (⇑φ) 2 (volume.restrict B) := lsi_of_continuous φ.continuous B (isCompact_closedBall 0 _)
    have hbound : ∀ n : ℕ, ‖(∫ x, (mollify u n x) i * φ x) - (∫ x, (u x) i * φ x)‖ ≤
        (eLpNorm (fun x => mollify u n x - u x) 2 (volume.restrict B)).toReal *
          (eLpNorm (⇑φ) 2 (volume.restrict B)).toReal := by
      intro n
      have hi1 : Integrable (fun x => (mollify u n x) i * φ x) volume :=
        integrable_mul_test_of_lsi (lsi_coord (lsi_of_continuous (hu_moll_cont n)) i) φ
      have hi2 : Integrable (fun x => (u x) i * φ x) volume :=
        integrable_mul_test_of_lsi (lsi_coord hu i) φ
      rw [← integral_sub hi1 hi2]
      have hset : (∫ x, ((mollify u n x) i * φ x - (u x) i * φ x)) =
          ∫ x in B, ((mollify u n x) i - (u x) i) * φ x := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · congr 1; ext x; ring
        · intro x hx
          have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsub_supp h))
          simp [hφ0]
      rw [hset]
      have hcs : ∫⁻ x in B, ‖((mollify u n x) i - (u x) i) * φ x‖ₑ ∂volume ≤
          eLpNorm (fun x => mollify u n x - u x) 2 (volume.restrict B) *
            eLpNorm (⇑φ) 2 (volume.restrict B) := by
        calc ∫⁻ x in B, ‖((mollify u n x) i - (u x) i) * φ x‖ₑ ∂volume
            ≤ ∫⁻ x in B, ‖mollify u n x - u x‖ₑ * ‖φ x‖ₑ ∂volume := by
              refine lintegral_mono fun x => ?_
              rw [enorm_mul]
              gcongr
              rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (by
                have := PiLp.norm_apply_le (mollify u n x - u x) i
                simpa using this)
          _ ≤ eLpNorm (fun x => mollify u n x - u x) 2 (volume.restrict B) *
                eLpNorm (⇑φ) 2 (volume.restrict B) := by
              have hm1 : AEMeasurable (fun x => ‖mollify u n x - u x‖ₑ) (volume.restrict B) :=
                ((hu_moll_cont n).aestronglyMeasurable.sub (hu B (isCompact_closedBall 0 _)).1).enorm
              have hm2 : AEMeasurable (fun x => ‖φ x‖ₑ) (volume.restrict B) :=
                φ.continuous.aestronglyMeasurable.enorm
              have h22 : Real.HolderConjugate 2 2 := ⟨by norm_num, by norm_num, by norm_num⟩
              have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) h22 hm1 hm2
              simpa [eLpNorm_eq_lintegral_rpow_enorm_toReal] using hho
      have hfin1 : eLpNorm (fun x => mollify u n x - u x) 2 (volume.restrict B) ≠ ⊤ :=
        ((lsi_of_continuous (hu_moll_cont n) B (isCompact_closedBall 0 _)).sub
          (hu B (isCompact_closedBall 0 _))).eLpNorm_lt_top.ne
      have hfin2 : eLpNorm (⇑φ) 2 (volume.restrict B) ≠ ⊤ := hφ_mem.eLpNorm_lt_top.ne
      calc ‖∫ x in B, ((mollify u n x) i - (u x) i) * φ x‖
          ≤ ∫ x in B, ‖((mollify u n x) i - (u x) i) * φ x‖ := norm_integral_le_integral_norm _
        _ = (∫⁻ x in B, ‖((mollify u n x) i - (u x) i) * φ x‖ₑ ∂volume).toReal := by
            rw [← integral_norm_eq_lintegral_enorm]
            exact (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
              ((lsi_of_continuous (hu_moll_cont n) B (isCompact_closedBall 0 _)).sub
                (hu B (isCompact_closedBall 0 _))).1).mul φ.continuous.aestronglyMeasurable)
        _ ≤ (eLpNorm (fun x => mollify u n x - u x) 2 (volume.restrict B) *
              eLpNorm (⇑φ) 2 (volume.restrict B)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1 hfin2) hcs
        _ = (eLpNorm (fun x => mollify u n x - u x) 2 (volume.restrict B)).toReal *
              (eLpNorm (⇑φ) 2 (volume.restrict B)).toReal := ENNReal.toReal_mul
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => (eLpNorm (fun x => mollify u n x - u x) 2 (volume.restrict B)).toReal *
        (eLpNorm (⇑φ) 2 (volume.restrict B)).toReal) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuousAt_toReal (by norm_num : (0 : ENNReal) ≠ ⊤)).tendsto.comp hu_tend
      simpa only [Function.comp_def, ENNReal.toReal_zero, zero_mul] using
        h1.mul_const (eLpNorm (⇑φ) 2 (volume.restrict B)).toReal
    exact squeeze_zero (fun _ => norm_nonneg _) hbound h0
  have hrhs_tend : Tendsto (fun n => ∫ x, p n x * testPartial i φ x) atTop (𝓝 (∫ x, pGlobal x * testPartial i φ x)) := by
    let dφ : Test := partialTest i φ
    have hdφ_mem : MemLp (⇑dφ) 2 (volume.restrict B) := lsi_of_continuous dφ.continuous B (isCompact_closedBall 0 _)
    have hp_tend : Tendsto (fun n => (eLpNorm (fun x => p n x - pGlobal x) 2 (volume.restrict B)).toReal) atTop (𝓝 0) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hP N)
      refine h1.congr fun n => ?_
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub _ (P N),
        (lsi_of_continuous (hp_cont n) B (isCompact_closedBall 0 _)).coeFn_toLp,
        hpGlobal_ae N] with x h1x h2x h3x
      rw [h1x, Pi.sub_apply, h2x, h3x]
    have hbound : ∀ n : ℕ, ‖(∫ x, p n x * testPartial i φ x) - (∫ x, pGlobal x * testPartial i φ x)‖ ≤
        (eLpNorm (fun x => p n x - pGlobal x) 2 (volume.restrict B)).toReal *
          (eLpNorm (⇑dφ) 2 (volume.restrict B)).toReal := by
      intro n
      have hi1 : Integrable (fun x => p n x * testPartial i φ x) volume := by
        simpa [dφ, partialTest_apply] using integrable_mul_test_of_lsi (lsi_of_continuous (hp_cont n)) dφ
      have hi2 : Integrable (fun x => pGlobal x * testPartial i φ x) volume := by
        simpa [dφ, partialTest_apply] using integrable_mul_test_of_lsi hpGlobal_lsi dφ
      rw [← integral_sub hi1 hi2]
      have hset : (∫ x, (p n x * testPartial i φ x - pGlobal x * testPartial i φ x)) =
          ∫ x in B, (p n x - pGlobal x) * dφ x := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · congr 1; ext x; rw [partialTest_apply]; ring
        · intro x hx
          have hd0 : dφ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsub_dsupp h))
          simp [dφ, partialTest_apply] at hd0 ⊢
          simp [hd0]
      rw [hset]
      have hcs : ∫⁻ x in B, ‖(p n x - pGlobal x) * dφ x‖ₑ ∂volume ≤
          eLpNorm (fun x => p n x - pGlobal x) 2 (volume.restrict B) *
            eLpNorm (⇑dφ) 2 (volume.restrict B) := by
        have hm1 : AEMeasurable (fun x => ‖p n x - pGlobal x‖ₑ) (volume.restrict B) :=
          ((hp_cont n).aestronglyMeasurable.sub (hpGlobal_lsi B (isCompact_closedBall 0 _)).1).enorm
        have hm2 : AEMeasurable (fun x => ‖dφ x‖ₑ) (volume.restrict B) :=
          dφ.continuous.aestronglyMeasurable.enorm
        have h22 : Real.HolderConjugate 2 2 := ⟨by norm_num, by norm_num, by norm_num⟩
        have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) h22 hm1 hm2
        simpa [enorm_mul, eLpNorm_eq_lintegral_rpow_enorm_toReal] using hho
      have hfin1 : eLpNorm (fun x => p n x - pGlobal x) 2 (volume.restrict B) ≠ ⊤ :=
        ((lsi_of_continuous (hp_cont n) B (isCompact_closedBall 0 _)).sub
          (hpGlobal_lsi B (isCompact_closedBall 0 _))).eLpNorm_lt_top.ne
      have hfin2 : eLpNorm (⇑dφ) 2 (volume.restrict B) ≠ ⊤ := hdφ_mem.eLpNorm_lt_top.ne
      calc ‖∫ x in B, (p n x - pGlobal x) * dφ x‖
          ≤ ∫ x in B, ‖(p n x - pGlobal x) * dφ x‖ := norm_integral_le_integral_norm _
        _ = (∫⁻ x in B, ‖(p n x - pGlobal x) * dφ x‖ₑ ∂volume).toReal := by
            rw [← integral_norm_eq_lintegral_enorm]
            exact ((hp_cont n).aestronglyMeasurable.sub (hpGlobal_lsi B (isCompact_closedBall 0 _)).1).mul
              dφ.continuous.aestronglyMeasurable
        _ ≤ (eLpNorm (fun x => p n x - pGlobal x) 2 (volume.restrict B) *
              eLpNorm (⇑dφ) 2 (volume.restrict B)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1 hfin2) hcs
        _ = (eLpNorm (fun x => p n x - pGlobal x) 2 (volume.restrict B)).toReal *
              (eLpNorm (⇑dφ) 2 (volume.restrict B)).toReal := ENNReal.toReal_mul
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => (eLpNorm (fun x => p n x - pGlobal x) 2 (volume.restrict B)).toReal *
        (eLpNorm (⇑dφ) 2 (volume.restrict B)).toReal) atTop (𝓝 0) := by
      simpa using hp_tend.mul_const (eLpNorm (⇑dφ) 2 (volume.restrict B)).toReal
    exact squeeze_zero (fun _ => norm_nonneg _) hbound h0
  have hrhs_neg : Tendsto (fun n => -(∫ x, p n x * testPartial i φ x)) atTop
      (𝓝 (-(∫ x, pGlobal x * testPartial i φ x))) := hrhs_tend.neg
  simp_rw [← hibp_n] at hrhs_neg
  exact tendsto_nhds_unique hlhs_tend hrhs_neg

/-! Part 4: Transporting NormedAddCommGroup, NormedSpace, and CompleteSpace from DivFree -/

private lemma assemble_solution
    (h_inj : ∀ u : Space → Space, LocallySquareIntegrable u → HasWeakCurl u 0 →
      ∃ p : Space → ℝ, IsLocalSobolevGradient p u)
    (h_surj : ∀ g ∈ DivFree, ∃ u : CurlField, u.curl = g) :
    type_of% @OMA.S_mo_386287.main := by
  have hex_rep : ∀ q : CurlQuotient, ∃ u : CurlField, classOf u = q :=
    fun ⟨s, u, hu⟩ => ⟨u, Subtype.ext hu⟩
  choose rep hrep using hex_rep
  let Tfun : CurlQuotient → DivFree := fun q =>
    ⟨(rep q).curl, weakDiv_zero_of_hasWeakCurl (rep q).localField (rep q).weakCurl⟩
  have hT_class : ∀ u : CurlField, (Tfun (classOf u) : Lp Space 2 (volume : Measure Space)) = u.curl := by
    intro u
    exact curl_eq_of_gradientCoset_eq (congrArg Subtype.val (hrep (classOf u)))
  have hT_inj : Function.Injective Tfun := by
    intro q₁ q₂ hq
    have hcurl : (rep q₁).curl = (rep q₂).curl := congrArg Subtype.val hq
    have hdiff_curl : HasWeakCurl ((rep q₁).field - (rep q₂).field) 0 := by
      have h1 := hasWeakCurl_sub (rep q₁).localField (rep q₂).localField (rep q₁).weakCurl (rep q₂).weakCurl
      rwa [hcurl, sub_self] at h1
    obtain ⟨p, hp⟩ := h_inj _ (lsi_sub (rep q₁).localField (rep q₂).localField) hdiff_curl
    have hcos : gradientCoset (rep q₁).field = gradientCoset (rep q₂).field :=
      gradientCoset_eq_iff.mpr ⟨p, hp⟩
    rw [← hrep q₁, ← hrep q₂]
    exact Subtype.ext hcos
  have hT_surj : Function.Surjective Tfun := by
    rintro ⟨g, hg⟩
    obtain ⟨u, hu⟩ := h_surj g hg
    exact ⟨classOf u, Subtype.ext (by rw [hT_class u, hu])⟩
  let e : CurlQuotient ≃ DivFree := Equiv.ofBijective Tfun ⟨hT_inj, hT_surj⟩
  let acg : AddCommGroup CurlQuotient := e.addCommGroup
  let _ : AddCommGroup CurlQuotient := acg
  let fHom : CurlQuotient →+ DivFree :=
    { toFun := e
      map_zero' := e.apply_symm_apply 0
      map_add' := fun a b => e.apply_symm_apply (e a + e b) }
  let grp : NormedAddCommGroup CurlQuotient :=
    NormedAddCommGroup.induced CurlQuotient DivFree fHom e.injective
  let _ : NormedAddCommGroup CurlQuotient := grp
  let _ : SMul ℝ CurlQuotient := ⟨fun c a => e.symm (c • e a)⟩
  let spc : NormedSpace ℝ CurlQuotient :=
    { one_smul := fun a => by change e.symm ((1 : ℝ) • e a) = a; simp
      mul_smul := fun r s a => by
        change e.symm ((r * s) • e a) = e.symm (r • e (e.symm (s • e a)))
        simp [mul_smul]
      smul_zero := fun r => by
        change e.symm (r • e (e.symm 0)) = e.symm 0
        simp
      smul_add := fun r a b => by
        change e.symm (r • e (e.symm (e a + e b))) = e.symm (e (e.symm (r • e a)) + e (e.symm (r • e b)))
        simp [smul_add]
      add_smul := fun r s a => by
        change e.symm ((r + s) • e a) = e.symm (e (e.symm (r • e a)) + e (e.symm (s • e a)))
        simp [add_smul]
      zero_smul := fun a => by
        change e.symm ((0 : ℝ) • e a) = e.symm 0
        simp
      norm_smul_le := fun r a => by
        change ‖e (e.symm (r • e a))‖ ≤ ‖r‖ * ‖e a‖
        rw [e.apply_symm_apply, norm_smul] }
  let _ : NormedSpace ℝ CurlQuotient := spc
  have hcomp_D : CompleteSpace DivFree := DivFree_isClosed.completeSpace_coe
  have hcomp : CompleteSpace CurlQuotient := by
    refine CompleteSpace.mk fun {F} hF => ?_
    have hisom : Isometry e := fun a b => rfl
    have hFe : Cauchy (Filter.map e F) := hF.map hisom.uniformContinuous
    obtain ⟨y, hy⟩ := CompleteSpace.complete hFe
    refine ⟨e.symm y, ?_⟩
    change Tendsto e F (𝓝 y) at hy
    change Tendsto id F (𝓝 (e.symm y))
    rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
    have hdist : (fun x => dist (id x) (e.symm y)) = (fun z => dist z y) ∘ e := by
      ext x; simp [← hisom.dist_eq]
    rw [hdist]
    exact hy
  have h0_val : (0 : CurlQuotient).val = gradientCoset 0 := by
    let u0 : CurlField := ⟨0, 0, lsi_zero, hasWeakCurl_zero⟩
    have he0 : e (classOf u0) = 0 := Subtype.ext (hT_class u0)
    have hq0 : (0 : CurlQuotient) = classOf u0 := by
      apply e.injective
      change e (e.symm 0) = e (classOf u0)
      rw [e.apply_symm_apply, he0]
    rw [hq0]; rfl
  have hadd_val : ∀ u v : CurlField, (classOf u + classOf v).val = gradientCoset (u.field + v.field) := by
    intro u v
    let uv : CurlField := ⟨u.field + v.field, u.curl + v.curl,
      lsi_add u.localField v.localField, hasWeakCurl_add u.localField v.localField u.weakCurl v.weakCurl⟩
    have heq : classOf u + classOf v = classOf uv := by
      apply e.injective
      change e (e.symm (e (classOf u) + e (classOf v))) = e (classOf uv)
      rw [e.apply_symm_apply]
      apply Subtype.ext
      change (Tfun (classOf u) : Lp Space 2 (volume : Measure Space)) +
          (Tfun (classOf v) : Lp Space 2 (volume : Measure Space)) =
          (Tfun (classOf uv) : Lp Space 2 (volume : Measure Space))
      rw [hT_class u, hT_class v, hT_class uv]
    rw [heq]; rfl
  have hsmul_val : ∀ (c : ℝ) (u : CurlField), (c • classOf u).val = gradientCoset (c • u.field) := by
    intro c u
    let cu : CurlField := ⟨c • u.field, c • u.curl,
      lsi_smul c u.localField, hasWeakCurl_smul c u.weakCurl⟩
    have heq : c • classOf u = classOf cu := by
      apply e.injective
      change e (e.symm (c • e (classOf u))) = e (classOf cu)
      rw [e.apply_symm_apply]
      apply Subtype.ext
      change c • (Tfun (classOf u) : Lp Space 2 (volume : Measure Space)) =
          (Tfun (classOf cu) : Lp Space 2 (volume : Measure Space))
      rw [hT_class u, hT_class cu]
    rw [heq]; rfl
  have hnorm_val : ∀ u : CurlField, ‖classOf u‖ = Real.sqrt (∫ x, ‖u.curl x‖ ^ 2) := by
    intro u
    change ‖(Tfun (classOf u) : Lp Space 2 (volume : Measure Space))‖ = _
    rw [hT_class u, norm_Lp_eq_sqrt_integral]
  exact ⟨grp, spc, hcomp, h0_val, hadd_val, hsmul_val, hnorm_val⟩

end OMA.P_mo_386287

theorem OMA.solution : type_of% @OMA.S_mo_386287.main :=
  OMA.P_mo_386287.assemble_solution
    OMA.P_mo_386287.curl_zero_imp_grad
    OMA.P_mo_386287.exists_curl_of_weakDiv_zero
