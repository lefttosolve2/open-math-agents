import OMAStatements.S_mo_330529

open Set MeasureTheory Filter Function
open scoped Topology ContDiff

namespace MixedPartialAux

open OMA.S_mo_330529

def Test (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a b

instance intervalMeasure_finite (a b : ℝ) : IsFiniteMeasure (intervalMeasure a b) := by
  unfold intervalMeasure
  infer_instance

lemma integral_if_test {a b : ℝ} {φ : ℝ → ℝ} (hφ : Test a b φ) :
    (∫ x, φ x ∂intervalMeasure a b) = ∫ x, φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  exact hx (hφ.2.2 (subset_tsupport _ hn))

lemma primitive_of_zero_integral {a b : ℝ} {φ : ℝ → ℝ} (hφ : Test a b φ)
    (hint : (∫ x, φ x ∂intervalMeasure a b) = 0) :
    ∃ Φ : ℝ → ℝ, Test a b Φ ∧ deriv Φ = φ := by
  let Φ (x : ℝ) := ∫ t in a..x, φ t
  have hd : ∀ x, HasDerivAt Φ (φ x) x := fun x =>
    (hφ.1.continuous.integral_hasStrictDerivAt a x).hasDerivAt
  have hd' : deriv Φ = φ := funext fun x => (hd x).deriv
  refine ⟨Φ, ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, hd'.symm ▸ hφ.1⟩, ?_⟩, hd'⟩
  by_cases hs : (tsupport φ).Nonempty
  · obtain ⟨c, hc, hcl⟩ := hφ.2.1.exists_isLeast hs
    obtain ⟨d, hdmem, hdu⟩ := hφ.2.1.exists_isGreatest hs
    have hac : a < c := (hφ.2.2 hc).1
    have hdb : d < b := (hφ.2.2 hdmem).2
    have hsub : support Φ ⊆ Icc c d := by
      intro x hx
      constructor
      · by_contra! hx'
        apply hx
        change (∫ t in a..x, φ t) = 0
        calc
          (∫ t in a..x, φ t) = ∫ t in a..x, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            have htc : t < c := (show t ≤ max a x from ht.2).trans_lt (max_lt hac hx')
            by_contra hn
            exact htc.not_ge (hcl (subset_tsupport _ hn))
          _ = 0 := by simp
      · by_contra! hx'
        apply hx
        have hax : a < x := (hac.trans_le (hdu hc)).trans hx'
        change (∫ t in a..x, φ t) = 0
        rw [intervalIntegral.integral_of_le hax.le,
          setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_if_test hφ, hint]
        intro t ht
        by_contra hn
        have hts := subset_tsupport _ hn
        exact ht ⟨(hφ.2.2 hts).1, (hdu hts).trans hx'.le⟩
    have ht : tsupport Φ ⊆ Icc c d := closure_minimal hsub isClosed_Icc
    exact ⟨isCompact_Icc.of_isClosed_subset isClosed_closure ht,
      fun x hx => ⟨hac.trans_le (ht hx).1, (ht hx).2.trans_lt hdb⟩⟩
  · have hφz : φ = 0 := by
      ext x
      by_contra hn
      exact hs ⟨x, subset_tsupport _ hn⟩
    simp [Φ, hφz]
    exact HasCompactSupport.zero

lemma tensor_test (a b : ℝ) {φ ψ : ℝ → ℝ} (hφ : Test a b φ) (hψ : Test a b ψ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => φ z.1 * ψ z.2) ∧
      HasCompactSupport (fun z : ℝ × ℝ => φ z.1 * ψ z.2) ∧
      tsupport (fun z : ℝ × ℝ => φ z.1 * ψ z.2) ⊆ Ioo a b ×ˢ Ioo a b := by
  have hs : tsupport (fun z : ℝ × ℝ => φ z.1 * ψ z.2) ⊆ tsupport φ ×ˢ tsupport ψ :=
    closure_minimal (fun z hz => ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩) (isClosed_closure.prod isClosed_closure)
  exact ⟨(hφ.1.comp contDiff_fst).mul (hψ.1.comp contDiff_snd),
    (hφ.2.1.prod hψ.2.1).of_isClosed_subset isClosed_closure hs,
    hs.trans (prod_mono hφ.2.2 hψ.2.2)⟩

lemma vanishes_if_rectangles {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (μ.prod μ))
    (h : ∀ (S T : Set ℝ), MeasurableSet S → MeasurableSet T →
      (∫ z in S ×ˢ T, g z ∂μ.prod μ) = 0) :
    g =ᵐ[μ.prod μ] 0 := by
  have hv : (μ.prod μ).withDensityᵥ g = 0 := by
    apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
    · rw [withDensityᵥ_apply hg MeasurableSet.univ, ← univ_prod_univ]
      exact h _ _ MeasurableSet.univ MeasurableSet.univ
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      change MeasurableSet s at hs
      change MeasurableSet t at ht
      rw [withDensityᵥ_apply hg (hs.prod ht), h s t hs ht]
      rfl
  apply hg.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  simpa only [hv, zero_apply] using (withDensityᵥ_apply hg hs).symm

lemma oneDim_test_detector {a b : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (intervalMeasure a b))
    (H : ∀ φ, Test a b φ → (∫ x, φ x * f x ∂intervalMeasure a b) = 0) :
    f =ᵐ[intervalMeasure a b] 0 := by
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.locallyIntegrable.locallyIntegrableOn (Ioo a b))
    (fun φ hφ₁ hφ₂ hφ₃ => H φ ⟨hφ₁, hφ₂, hφ₃⟩)
  filter_upwards [hz, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hmem
  exact hx hmem

lemma test_bdd {a b : ℝ} {φ : ℝ → ℝ} (hφ : Test a b φ) : ∃ C, ∀ x, ‖φ x‖ ≤ C := by
  exact hφ.2.1.exists_bound_of_continuous hφ.1.continuous

lemma integrable_test_fst {a b : ℝ} {g : ℝ × ℝ → ℝ}
    {μ ν : Measure ℝ} (hg : Integrable g (μ.prod ν)) {φ : ℝ → ℝ} (hφ : Test a b φ) :
    Integrable (fun z => φ z.1 * g z) (μ.prod ν) := by
  obtain ⟨C, hC⟩ := test_bdd hφ
  exact hg.bdd_mul (hφ.1.continuous.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => hC z.1)

lemma integrable_test_snd {a b : ℝ} {g : ℝ × ℝ → ℝ}
    {μ ν : Measure ℝ} (hg : Integrable g (μ.prod ν)) {φ : ℝ → ℝ} (hφ : Test a b φ) :
    Integrable (fun z => φ z.2 * g z) (μ.prod ν) := by
  obtain ⟨C, hC⟩ := test_bdd hφ
  exact hg.bdd_mul (hφ.1.continuous.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun z => hC z.2)

lemma tensor_test_detector {a b : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : Integrable g ((intervalMeasure a b).prod (intervalMeasure a b)))
    (H : ∀ φ ψ, Test a b φ → Test a b ψ →
      (∫ z, ψ z.2 * (φ z.1 * g z) ∂((intervalMeasure a b).prod (intervalMeasure a b))) = 0) :
    g =ᵐ[(intervalMeasure a b).prod (intervalMeasure a b)] 0 := by
  let μ := intervalMeasure a b
  have h₁ : ∀ φ, Test a b φ →
      (fun y => ∫ x, φ x * g (x, y) ∂μ) =ᵐ[μ] 0 := by
    intro φ hφ
    have hint := integrable_test_fst hg hφ
    apply oneDim_test_detector hint.integral_prod_right
    intro ψ hψ
    calc
      _ = ∫ z, ψ z.2 * (φ z.1 * g z) ∂(μ.prod μ) := by
        rw [integral_prod_symm _ (integrable_test_snd hint hψ)]
        simp only [integral_const_mul]
      _ = 0 := H φ ψ hφ hψ
  apply vanishes_if_rectangles hg
  intro S T _ _
  have hTInt : Integrable g (μ.prod (μ.restrict T)) := by
    have he := Measure.prod_restrict (μ := μ) (ν := μ) univ T
    rw [Measure.restrict_univ] at he
    rw [he]
    exact hg.integrableOn
  have h₂ : (fun x => ∫ y in T, g (x, y) ∂μ) =ᵐ[μ] 0 := by
    apply oneDim_test_detector hTInt.integral_prod_left
    intro φ hφ
    have hint := integrable_test_fst hTInt hφ
    calc
      _ = ∫ z, φ z.1 * g z ∂(μ.prod (μ.restrict T)) := by
        rw [integral_prod _ hint]
        simp only [integral_const_mul, μ]
      _ = ∫ y in T, (∫ x, φ x * g (x, y) ∂μ) ∂μ := integral_prod_symm _ hint
      _ = 0 := by
        have h := (h₁ φ hφ).filter_mono (ae_mono Measure.restrict_le_self : ae (μ.restrict T) ≤ ae μ)
        simpa using integral_congr_ae h
  rw [setIntegral_prod _ (hg.integrableOn : IntegrableOn g (S ×ˢ T) (μ.prod μ))]
  have h := h₂.filter_mono (ae_mono Measure.restrict_le_self : ae (μ.restrict S) ≤ ae μ)
  simpa using integral_congr_ae h

lemma normalized_test {a b : ℝ} (hab : a < b) :
    ∃ η : ℝ → ℝ, Test a b η ∧ (∫ t, η t ∂intervalMeasure a b) = 1 := by
  let c := (a + b) / 2
  let η : ContDiffBump c :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hη : Test a b (η.normed volume) := by
    refine ⟨η.contDiff_normed (n := ⊤), η.hasCompactSupport_normed, ?_⟩
    rw [η.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -((b - a) / 4) ≤ x - c ∧ x - c ≤ (b - a) / 4 at hx
    change a < x ∧ x < b
    dsimp [c] at hx
    constructor <;> linarith [hx.1, hx.2]
  exact ⟨_, hη, (integral_if_test hη).trans η.integral_normed⟩

noncomputable def centered (μ : Measure ℝ) (η φ : ℝ → ℝ) : ℝ → ℝ :=
  fun x => φ x - (∫ t, φ t ∂μ) * η x

lemma test_integrable {a b : ℝ} {φ : ℝ → ℝ} (hφ : Test a b φ) :
    Integrable φ (intervalMeasure a b) :=
  (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1 : Integrable φ volume).integrableOn

lemma center_test {a b : ℝ} {η φ : ℝ → ℝ} (hη : Test a b η) (hφ : Test a b φ)
    (hη1 : (∫ t, η t ∂intervalMeasure a b) = 1) :
    Test a b (centered (intervalMeasure a b) η φ) ∧
      (∫ t, centered (intervalMeasure a b) η φ t ∂intervalMeasure a b) = 0 := by
  let μ := intervalMeasure a b
  let C := ∫ t, φ t ∂μ
  have hs : tsupport (centered μ η φ) ⊆ tsupport φ ∪ tsupport η := by
    refine closure_minimal ?_ (isClosed_closure.union isClosed_closure)
    intro x hx
    by_contra h
    have hφ0 : φ x = 0 := by
      by_contra hn
      exact h (Or.inl (subset_tsupport _ hn))
    have hη0 : η x = 0 := by
      by_contra hn
      exact h (Or.inr (subset_tsupport _ hn))
    exact hx (by simp [centered, hφ0, hη0])
  refine ⟨⟨hφ.1.sub (contDiff_const.mul hη.1),
    (hφ.2.1.union hη.2.1).of_isClosed_subset isClosed_closure hs,
    hs.trans (union_subset hφ.2.2 hη.2.2)⟩, ?_⟩
  change (∫ t, φ t - C * η t ∂μ) = 0
  rw [integral_sub (test_integrable hφ) ((test_integrable hη).const_mul C),
    integral_const_mul, hη1, mul_one, sub_self]

noncomputable def pairing (μ : Measure ℝ) (g : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) : ℝ :=
  ∫ z, ψ z.2 * (φ z.1 * g z) ∂μ.prod μ

lemma pairing_swap (μ : Measure ℝ) [SFinite μ] (g : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) :
    pairing μ (fun z => g z.swap) ψ φ = pairing μ g φ ψ := by
  unfold pairing
  rw [← integral_prod_swap]
  congr 1
  funext z
  simp only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, mul_left_comm]

lemma center_fst_identity {a b : ℝ} {g : ℝ × ℝ → ℝ} {η φ ψ : ℝ → ℝ}
    (hg : Integrable g ((intervalMeasure a b).prod (intervalMeasure a b)))
    (hη : Test a b η) (hφ : Test a b φ) (hψ : Test a b ψ) :
    pairing (intervalMeasure a b)
      (fun z => g z - ∫ x, η x * g (x, z.2) ∂intervalMeasure a b) φ ψ =
      pairing (intervalMeasure a b) g (centered (intervalMeasure a b) η φ) ψ := by
  let μ := intervalMeasure a b
  let B (y : ℝ) := ∫ x, η x * g (x, y) ∂μ
  let C := ∫ t, φ t ∂μ
  have hηg := integrable_test_fst hg hη
  have hηψg := integrable_test_snd hηg hψ
  have hφψg := integrable_test_snd (integrable_test_fst hg hφ) hψ
  have hψB : Integrable (fun y => ψ y * B y) μ := by
    simpa only [integral_const_mul] using hηψg.integral_prod_right
  have hPair : pairing μ g η ψ = ∫ y, ψ y * B y ∂μ := by
    unfold pairing B
    rw [integral_prod_symm _ hηψg]
    simp only [integral_const_mul, μ]
  change pairing μ (fun z => g z - B z.2) φ ψ = pairing μ g (centered μ η φ) ψ
  calc
    _ = pairing μ g φ ψ - C * pairing μ g η ψ := by
      unfold pairing
      rw [show (fun z : ℝ × ℝ => ψ z.2 * (φ z.1 * (g z - B z.2))) =
          (fun z => ψ z.2 * (φ z.1 * g z) - φ z.1 * (ψ z.2 * B z.2)) by funext z; ring,
        integral_sub hφψg ((test_integrable hφ).mul_prod hψB),
        integral_prod_mul (μ := intervalMeasure a b) (ν := intervalMeasure a b) φ (fun y => ψ y * B y)]
      change pairing μ g φ ψ - C * (∫ y, ψ y * B y ∂μ) =
        pairing μ g φ ψ - C * pairing μ g η ψ
      rw [← hPair]
    _ = _ := by
      unfold pairing centered
      rw [show (fun z : ℝ × ℝ => ψ z.2 * ((φ z.1 - C * η z.1) * g z)) =
          (fun z => ψ z.2 * (φ z.1 * g z) - C * (ψ z.2 * (η z.1 * g z))) by funext z; ring,
        integral_sub hφψg (hηψg.const_mul C), integral_const_mul]

lemma center_snd_identity {a b : ℝ} {g : ℝ × ℝ → ℝ} {η φ ψ : ℝ → ℝ}
    (hg : Integrable g ((intervalMeasure a b).prod (intervalMeasure a b)))
    (hη : Test a b η) (hφ : Test a b φ) (hψ : Test a b ψ) :
    pairing (intervalMeasure a b)
      (fun z => g z - ∫ y, η y * g (z.1, y) ∂intervalMeasure a b) φ ψ =
      pairing (intervalMeasure a b) g φ (centered (intervalMeasure a b) η ψ) := by
  let μ := intervalMeasure a b
  rw [← pairing_swap μ (fun z => g z - ∫ y, η y * g (z.1, y) ∂μ)]
  rw [← pairing_swap μ g]
  exact center_fst_identity hg.swap hη hψ hφ

end MixedPartialAux

open OMA.S_mo_330529 MixedPartialAux

theorem OMA.solution : type_of% @OMA.S_mo_330529.main := by
  intro a b hab g hg H
  let μ := intervalMeasure a b
  obtain ⟨η, hη, hη1⟩ := normalized_test hab
  have hzero : ∀ φ ψ, Test a b φ → Test a b ψ →
      (∫ x, φ x ∂μ) = 0 → (∫ y, ψ y ∂μ) = 0 → pairing μ g φ ψ = 0 := by
    intro φ ψ hφ hψ hφz hψz
    obtain ⟨Φ, hΦ, dΦ⟩ := primitive_of_zero_integral hφ hφz
    obtain ⟨Ψ, hΨ, dΨ⟩ := primitive_of_zero_integral hψ hψz
    obtain ⟨h₁, h₂, h₃⟩ := tensor_test a b hΦ hΨ
    have hh := H _ h₁ h₂ h₃
    have hm (z : ℝ × ℝ) : mixedPartial (fun p => Φ p.1 * Ψ p.2) z = φ z.1 * ψ z.2 := by
      simp only [mixedPartial, deriv_const_mul_field, deriv_mul_const_field, dΦ, dΨ]
    simp only [hm] at hh
    unfold pairing
    convert hh using 1
    congr 1
    funext z
    ring
  let B (y : ℝ) := ∫ x, η x * g (x, y) ∂μ
  let G (z : ℝ × ℝ) := g z - B z.2
  have hB : Integrable B μ := (integrable_test_fst hg hη).integral_prod_right
  have hG : Integrable G (μ.prod μ) := hg.sub (hB.comp_snd μ)
  let A (x : ℝ) := ∫ y, η y * G (x, y) ∂μ
  let R (z : ℝ × ℝ) := G z - A z.1
  have hA : Integrable A μ := (integrable_test_snd hG hη).integral_prod_left
  have hR : Integrable R (μ.prod μ) := hG.sub (hA.comp_fst μ)
  have hRaz : R =ᵐ[μ.prod μ] 0 := by
    apply tensor_test_detector hR
    intro φ ψ hφ hψ
    obtain ⟨hφc, hφcz⟩ := center_test hη hφ hη1
    obtain ⟨hψc, hψcz⟩ := center_test hη hψ hη1
    change pairing μ R φ ψ = 0
    calc
      _ = pairing μ G φ (centered μ η ψ) := center_snd_identity hG hη hφ hψ
      _ = pairing μ g (centered μ η φ) (centered μ η ψ) := center_fst_identity hg hη hφ hψc
      _ = 0 := hzero _ _ hφc hψc hφcz hψcz
  refine ⟨A, B, 1, 1, 0, ?_⟩
  filter_upwards [hRaz] with z hz
  change g z - B z.2 - A z.1 = 0 at hz
  linarith
