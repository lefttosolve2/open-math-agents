import OMAStatements.S_mo_418543

/-!
# Proof of MO 418543: Differentiability of the signed Finsler distance on `∂E`

For a smooth Finsler metric `φ` on `ℝ^N` and a domain `E ⊆ ℝ^N` with smooth hypersurface
boundary `∂E`, we prove that the signed Finsler distance function
`d_E(x) = inf_{y ∈ E} dist(x, y) - inf_{y ∉ E} dist(y, x)` is Fréchet differentiable at
every `x₀ ∈ ∂E`, with derivative `c • fderiv ℝ f x₀`, where `f` is a local smooth defining
function for `E` at `x₀` and `c = inf { φ x₀ w | fderiv ℝ f x₀ w = -1 } > 0`.
-/

namespace Mo418543

open OMA.S_mo_418543 MeasureTheory Topology Filter

private abbrev RN (N : ℕ) := EuclideanSpace ℝ (Fin N)

private lemma phi_zero {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) (x : RN N) : φ x 0 = 0 := by
  have h := hφ.1 x 0 0 le_rfl
  simpa using h

private lemma phi_nonneg {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) (x p : RN N) : 0 ≤ φ x p := by
  by_cases hp : p = 0
  · subst hp; rw [phi_zero hφ]
  · exact le_of_lt (hφ.2.1 x p hp)

private lemma phi_contOn_ne_zero {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) :
    ContinuousOn (Function.uncurry φ) (Set.univ ×ˢ ({0}ᶜ : Set (RN N))) :=
  hφ.2.2.2.1.continuousOn

private lemma phi_bdd_on_closedBall {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) (x₀ : RN N) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall x₀ R, ∀ p : RN N, φ z p ≤ M * ‖p‖ := by
  let K : Set (RN N × RN N) := Metric.closedBall x₀ R ×ˢ Metric.sphere (0 : RN N) 1
  have hK_sub : K ⊆ Set.univ ×ˢ ({0}ᶜ : Set (RN N)) := by
    intro a ha
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h0
    have h1 : ‖a.2‖ = 1 := by simpa [Metric.mem_sphere] using ha.2
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hK_comp : IsCompact K :=
    (isCompact_closedBall x₀ R).prod (isCompact_sphere (0 : RN N) 1)
  have hcont : ContinuousOn (Function.uncurry φ) K :=
    (phi_contOn_ne_zero hφ).mono hK_sub
  obtain ⟨M₀, hM₀⟩ := (hK_comp.image_of_continuousOn hcont).bddAbove
  refine ⟨max M₀ 0, le_max_right _ _, fun z hz p => ?_⟩
  by_cases hp : p = 0
  · subst hp; simp [phi_zero hφ]
  · have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let u : RN N := ‖p‖⁻¹ • p
    have hu : u ∈ Metric.sphere (0 : RN N) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
    have hzu : φ z u ≤ M₀ := hM₀ ⟨(z, u), ⟨hz, hu⟩, rfl⟩
    have hEq : p = ‖p‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hnorm.ne']
    calc φ z p = φ z (‖p‖ • u) := by rw [← hEq]
      _ = ‖p‖ * φ z u := hφ.1 z u ‖p‖ (norm_nonneg p)
      _ ≤ ‖p‖ * max M₀ 0 := mul_le_mul_of_nonneg_left (le_trans hzu (le_max_left _ _))
          (norm_nonneg p)
      _ = max M₀ 0 * ‖p‖ := mul_comm _ _

private lemma phi_continuous {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) : Continuous (Function.uncurry φ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, p⟩
  by_cases hp : p = 0
  · subst hp
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨M, hM, hMb⟩ := phi_bdd_on_closedBall hφ x 1
    refine ⟨min 1 (ε / (M + 1)), lt_min one_pos (div_pos hε (by linarith)), ?_⟩
    rintro ⟨z, q⟩ hdist
    have hz : z ∈ Metric.closedBall x 1 := by
      rw [Metric.mem_closedBall]
      exact le_trans (le_max_left _ _) (le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _)))
    have hq : ‖q‖ < ε / (M + 1) := by
      have h1 : dist q 0 < ε / (M + 1) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
      simpa [dist_zero_right] using h1
    simp only [Function.uncurry, Real.dist_eq, phi_zero hφ, sub_zero]
    rw [abs_of_nonneg (phi_nonneg hφ z q)]
    calc φ z q ≤ M * ‖q‖ := hMb z hz q
      _ ≤ (M + 1) * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q)
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hq (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · have hopen : IsOpen ((Set.univ : Set (RN N)) ×ˢ ({0}ᶜ : Set (RN N))) :=
      isOpen_univ.prod (isClosed_singleton (x := (0 : RN N))).isOpen_compl
    have hmem : (x, p) ∈ (Set.univ : Set (RN N)) ×ˢ ({0}ᶜ : Set (RN N)) :=
      ⟨Set.mem_univ x, by simpa using hp⟩
    exact (phi_contOn_ne_zero hφ).continuousAt (hopen.mem_nhds hmem)

private lemma phi_lower_at {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) (hN : ∃ u : RN N, u ≠ 0) (x₀ : RN N) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ p : RN N, m₀ * ‖p‖ ≤ φ x₀ p := by
  let S : Set (RN N) := Metric.sphere (0 : RN N) 1
  obtain ⟨u₀, hu₀⟩ := hN
  have hS_ne : S.Nonempty := by
    refine ⟨‖u₀‖⁻¹ • u₀, ?_⟩
    simp [S, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hu₀).ne']
  have hcont : ContinuousOn (φ x₀) S := by
    have hc : Continuous (fun p => φ x₀ p) :=
      (phi_continuous hφ).comp (continuous_const.prodMk continuous_id)
    exact hc.continuousOn
  obtain ⟨u_min, hu_min, hmin⟩ := (isCompact_sphere (0 : RN N) 1).exists_isMinOn hS_ne hcont
  have hu_ne : u_min ≠ 0 := by
    intro h0
    have h1 : ‖u_min‖ = 1 := by simpa [S, Metric.mem_sphere] using hu_min
    rw [h0, norm_zero] at h1
    norm_num at h1
  refine ⟨φ x₀ u_min, hφ.2.1 x₀ u_min hu_ne, fun p => ?_⟩
  by_cases hp : p = 0
  · subst hp; simp [phi_zero hφ]
  · have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let u : RN N := ‖p‖⁻¹ • p
    have hu : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ hnorm.ne']
    have hEq : p = ‖p‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hnorm.ne']
    calc φ x₀ u_min * ‖p‖ = ‖p‖ * φ x₀ u_min := mul_comm _ _
      _ ≤ ‖p‖ * φ x₀ u := mul_le_mul_of_nonneg_left (hmin hu) (norm_nonneg p)
      _ = φ x₀ (‖p‖ • u) := (hφ.1 x₀ u ‖p‖ (norm_nonneg p)).symm
      _ = φ x₀ p := by rw [← hEq]

private lemma phi_approx_near {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) (x₀ : RN N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N,
      |φ z p - φ x₀ p| ≤ ε * ‖p‖ := by
  let S : Set (RN N) := Metric.sphere (0 : RN N) 1
  let K : Set (RN N × RN N) := Metric.closedBall x₀ 1 ×ˢ S
  have hK_comp : IsCompact K :=
    (isCompact_closedBall x₀ 1).prod (isCompact_sphere (0 : RN N) 1)
  have hunif : UniformContinuousOn (Function.uncurry φ) K :=
    hK_comp.uniformContinuousOn_of_continuous (phi_continuous hφ).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hunif ε hε
  refine ⟨min 1 (δ₁ / 2), lt_min one_pos (half_pos hδ₁), fun z hz p => ?_⟩
  by_cases hp : p = 0
  · subst hp; simp [phi_zero hφ]
  · have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let u : RN N := ‖p‖⁻¹ • p
    have hu : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ hnorm.ne']
    have hz1 : z ∈ Metric.closedBall x₀ 1 :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hz
    have hx1 : x₀ ∈ Metric.closedBall x₀ 1 := Metric.mem_closedBall_self zero_le_one
    have hdist : dist (z, u) (x₀, u) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      have hzd : dist z x₀ ≤ min 1 (δ₁ / 2) := Metric.mem_closedBall.mp hz
      linarith [min_le_right (1 : ℝ) (δ₁ / 2)]
    have hzu : |φ z u - φ x₀ u| < ε := by
      simpa [Function.uncurry, Real.dist_eq] using
        hδ₁_spec (z, u) ⟨hz1, hu⟩ (x₀, u) ⟨hx1, hu⟩ hdist
    have hEq : p = ‖p‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hnorm.ne']
    have h1 : φ z p - φ x₀ p = ‖p‖ * (φ z u - φ x₀ u) := by
      conv_lhs => rw [hEq]
      rw [hφ.1 z u ‖p‖ (norm_nonneg p), hφ.1 x₀ u ‖p‖ (norm_nonneg p), mul_sub]
    rw [h1, abs_mul, abs_of_nonneg (norm_nonneg p), mul_comm ‖p‖]
    exact mul_le_mul_of_nonneg_right (le_of_lt hzu) (norm_nonneg p)

private lemma w11_continuousOn {N : ℕ} {γ v : ℝ → RN N} {x y : RN N}
    (hγ : IsW11Curve γ v x y) : ContinuousOn γ (Set.Icc 0 1) := by
  have hiu : IntegrableOn v (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hγ.1
  have hprim : ContinuousOn (fun t => x + ∫ s in (0 : ℝ)..t, v s) (Set.Icc 0 1) := by
    have h0 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, v s) (Set.uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval hiu
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h0
    exact continuousOn_const.add h0
  exact hprim.congr (fun t ht => hγ.2.2.2 t ht)

private lemma w11_integral_sub {N : ℕ} {γ v : ℝ → RN N} {x y : RN N}
    (hγ : IsW11Curve γ v x y) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in a..b, v s = γ b - γ a := by
  have hga := hγ.2.2.2 a ha
  have hgb := hγ.2.2.2 b hb
  have hia : IntervalIntegrable v volume 0 a :=
    hγ.1.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ha))
  have hib : IntervalIntegrable v volume a b :=
    hγ.1.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ha)
      (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hb))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hia hib
  rw [hgb, hga]
  abel_nf at hadd ⊢
  rw [← hadd]
  abel

private lemma w11_phi_integrable {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {γ v : ℝ → RN N} {x y : RN N}
    (hγ : IsW11Curve γ v x y) :
    IntervalIntegrable (fun t => φ (γ t) (v t)) volume 0 1 := by
  have hcont : ContinuousOn γ (Set.Icc 0 1) := w11_continuousOn hγ
  have hcomp : IsCompact (γ '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : RN N)
  obtain ⟨M, _, hMb⟩ := phi_bdd_on_closedBall hφ 0 R
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hv_int : IntegrableOn v (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hγ.1
  have hdom : IntegrableOn (fun t => M * ‖v t‖) (Set.Ioc 0 1) volume :=
    hv_int.norm.const_mul M
  have hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioc 0 1)) :=
    (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hmeas : AEStronglyMeasurable (fun t => φ (γ t) (v t)) (volume.restrict (Set.Ioc 0 1)) :=
    (phi_continuous hφ).comp_aestronglyMeasurable (hγ_meas.prodMk hv_int.aestronglyMeasurable)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg hφ (γ t) (v t))]
  exact hMb (γ t) (hR ⟨t, ht', rfl⟩) (v t)

private lemma straightLine_w11 {N : ℕ} (x y : RN N) :
    IsW11Curve (fun t => x + t • (y - x)) (fun _ => y - x) x y := by
  refine ⟨intervalIntegrable_const, by simp, by simp, fun t _ => ?_⟩
  simp [intervalIntegral.integral_const, smul_sub]

private lemma finslerDist_nonneg {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) (x y : RN N) : 0 ≤ finslerDist φ x y := by
  apply Real.sInf_nonneg
  rintro L ⟨γ, v, _, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => phi_nonneg hφ (γ t) (v t))

private lemma finslerDist_self {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) (x : RN N) : finslerDist φ x x = 0 := by
  apply le_antisymm _ (finslerDist_nonneg hφ x x)
  have hbdd : BddBelow {L : ℝ | ∃ γ v, IsW11Curve γ v x x ∧
      L = ∫ t in (0 : ℝ)..1, φ (γ t) (v t)} := by
    refine ⟨0, ?_⟩
    rintro L ⟨γ, v, _, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => phi_nonneg hφ (γ t) (v t))
  have hmem : (0 : ℝ) ∈ {L : ℝ | ∃ γ v, IsW11Curve γ v x x ∧
      L = ∫ t in (0 : ℝ)..1, φ (γ t) (v t)} := by
    refine ⟨fun _ => x, fun _ => 0, ?_, ?_⟩
    · refine ⟨intervalIntegrable_const, rfl, rfl, fun t _ => by simp⟩
    · simp [phi_zero hφ]
  exact csInf_le hbdd hmem

private lemma finslerDist_le_of_w11 {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {γ v : ℝ → RN N} {x y : RN N}
    (hγ : IsW11Curve γ v x y) :
    finslerDist φ x y ≤ ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro L ⟨γ', v', _, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => phi_nonneg hφ (γ' t) (v' t))
  · exact ⟨γ, v, hγ, rfl⟩

private lemma le_finslerDist {N : ℕ} {φ : RN N → RN N → ℝ}
    {x y : RN N} {b : ℝ}
    (hb : ∀ γ v, IsW11Curve γ v x y → b ≤ ∫ t in (0 : ℝ)..1, φ (γ t) (v t)) :
    b ≤ finslerDist φ x y := by
  apply le_csInf
  · exact ⟨_, _, _, straightLine_w11 x y, rfl⟩
  · rintro L ⟨γ, v, hγ, rfl⟩
    exact hb γ v hγ

private lemma finslerDist_le_straightLine {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {x y x₀ : RN N} {δ C : ℝ}
    (hx : x ∈ Metric.closedBall x₀ δ) (hy : y ∈ Metric.closedBall x₀ δ)
    (hC : ∀ z ∈ Metric.closedBall x₀ δ, φ z (y - x) ≤ C) :
    finslerDist φ x y ≤ C := by
  have hγ := straightLine_w11 x y
  refine le_trans (finslerDist_le_of_w11 hφ hγ) ?_
  have hint := w11_phi_integrable hφ hγ
  calc ∫ t in (0 : ℝ)..1, φ (x + t • (y - x)) (y - x)
      ≤ ∫ _ in (0 : ℝ)..1, C := by
        apply intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
        intro t ht
        apply hC
        have hconv : Convex ℝ (Metric.closedBall x₀ δ) := convex_closedBall x₀ δ
        have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [← hcomb]
        exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    _ = C := by simp

private lemma signedFinslerDist_eq_of_mem {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {E : Set (RN N)} {x : RN N} (hx : x ∈ E) :
    signedFinslerDist φ E x = -sInf {d : ℝ | ∃ y ∉ E, d = finslerDist φ y x} := by
  unfold signedFinslerDist
  have h0 : sInf {d : ℝ | ∃ y ∈ E, d = finslerDist φ x y} = 0 := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro d ⟨y, _, rfl⟩
        exact finslerDist_nonneg hφ x y
      · exact ⟨x, hx, (finslerDist_self hφ x).symm⟩
    · apply Real.sInf_nonneg
      rintro d ⟨y, _, rfl⟩
      exact finslerDist_nonneg hφ x y
  rw [h0, zero_sub]

private lemma signedFinslerDist_eq_of_not_mem {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {E : Set (RN N)} {x : RN N} (hx : x ∉ E) :
    signedFinslerDist φ E x = sInf {d : ℝ | ∃ y ∈ E, d = finslerDist φ x y} := by
  unfold signedFinslerDist
  have h0 : sInf {d : ℝ | ∃ y ∉ E, d = finslerDist φ y x} = 0 := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro d ⟨y, _, rfl⟩
        exact finslerDist_nonneg hφ y x
      · exact ⟨x, hx, (finslerDist_self hφ x).symm⟩
    · apply Real.sInf_nonneg
      rintro d ⟨y, _, rfl⟩
      exact finslerDist_nonneg hφ y x
  rw [h0, sub_zero]

private lemma signedFinslerDist_frontier_eq_zero {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {E : Set (RN N)} {x₀ : RN N} (hx₀ : x₀ ∈ frontier E) :
    signedFinslerDist φ E x₀ = 0 := by
  obtain ⟨M, hM, hMb⟩ := phi_bdd_on_closedBall hφ x₀ 1
  have h1 : sInf {d : ℝ | ∃ y ∈ E, d = finslerDist φ x₀ y} = 0 := by
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      have hball : Metric.ball x₀ (min 1 (ε / (M + 1))) ∈ nhds x₀ :=
        Metric.ball_mem_nhds x₀ (lt_min one_pos (div_pos hε (by linarith)))
      obtain ⟨y, hyB, hyE⟩ := mem_closure_iff_nhds.mp hx₀.1 _ hball
      have hy_cl : y ∈ Metric.closedBall x₀ 1 :=
        Metric.closedBall_subset_closedBall (min_le_left _ _) (Metric.ball_subset_closedBall hyB)
      have hy_norm : ‖y - x₀‖ < ε / (M + 1) := by
        simpa [dist_eq_norm] using lt_of_lt_of_le (Metric.mem_ball.mp hyB) (min_le_right _ _)
      have hbdd : BddBelow {d : ℝ | ∃ y ∈ E, d = finslerDist φ x₀ y} :=
        ⟨0, by rintro d ⟨z, _, rfl⟩; exact finslerDist_nonneg hφ x₀ z⟩
      calc sInf {d : ℝ | ∃ y ∈ E, d = finslerDist φ x₀ y}
          ≤ finslerDist φ x₀ y := csInf_le hbdd ⟨y, hyE, rfl⟩
        _ ≤ M * ‖y - x₀‖ := finslerDist_le_straightLine hφ
            (Metric.mem_closedBall_self zero_le_one) hy_cl (fun z hz => hMb z hz (y - x₀))
        _ ≤ (M + 1) * ‖y - x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (M + 1) * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hy_norm.le (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    · apply Real.sInf_nonneg
      rintro d ⟨y, _, rfl⟩
      exact finslerDist_nonneg hφ x₀ y
  have h2 : sInf {d : ℝ | ∃ y ∉ E, d = finslerDist φ y x₀} = 0 := by
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      have hball : Metric.ball x₀ (min 1 (ε / (M + 1))) ∈ nhds x₀ :=
        Metric.ball_mem_nhds x₀ (lt_min one_pos (div_pos hε (by linarith)))
      have hcl : x₀ ∈ closure Eᶜ := by
        rw [closure_compl]
        exact hx₀.2
      obtain ⟨y, hyB, hyE⟩ := mem_closure_iff_nhds.mp hcl _ hball
      have hy_cl : y ∈ Metric.closedBall x₀ 1 :=
        Metric.closedBall_subset_closedBall (min_le_left _ _) (Metric.ball_subset_closedBall hyB)
      have hy_norm : ‖x₀ - y‖ < ε / (M + 1) := by
        rw [norm_sub_rev]
        simpa [dist_eq_norm] using lt_of_lt_of_le (Metric.mem_ball.mp hyB) (min_le_right _ _)
      have hbdd : BddBelow {d : ℝ | ∃ y ∉ E, d = finslerDist φ y x₀} :=
        ⟨0, by rintro d ⟨z, _, rfl⟩; exact finslerDist_nonneg hφ z x₀⟩
      calc sInf {d : ℝ | ∃ y ∉ E, d = finslerDist φ y x₀}
          ≤ finslerDist φ y x₀ := csInf_le hbdd ⟨y, hyE, rfl⟩
        _ ≤ M * ‖x₀ - y‖ := finslerDist_le_straightLine hφ
            hy_cl (Metric.mem_closedBall_self zero_le_one) (fun z hz => hMb z hz (x₀ - y))
        _ ≤ (M + 1) * ‖x₀ - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (M + 1) * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hy_norm.le (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    · apply Real.sInf_nonneg
      rintro d ⟨y, _, rfl⟩
      exact finslerDist_nonneg hφ y x₀
  unfold signedFinslerDist
  rw [h1, h2, sub_self]

private lemma w11_exit_lower_from_start {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {γ v : ℝ → RN N} {x y x₀ : RN N} {δ m₀ : ℝ}
    (hδ : 0 < δ) (hm₀ : 0 < m₀) (hγ : IsW11Curve γ v x y)
    (hx : ‖x - x₀‖ < δ / 2)
    (hlow : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, (m₀ / 2) * ‖p‖ ≤ φ z p)
    (hexit : ∃ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖γ t - x₀‖) :
    (m₀ / 4) * δ ≤ ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by
  have hcont : ContinuousOn γ (Set.Icc 0 1) := w11_continuousOn hγ
  have hnorm_cont : ContinuousOn (fun t => ‖γ t - x₀‖) (Set.Icc 0 1) :=
    (hcont.sub continuousOn_const).norm
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | δ ≤ ‖γ t - x₀‖}
  have hS_ne : S.Nonempty := hexit
  have hS_closed : IsClosed S :=
    hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ht₀_mem.1
  have ht₀_pos : 0 < t₀ := by
    by_contra h
    have h0 : t₀ = 0 := le_antisymm (not_lt.mp h) ht₀_Icc.1
    have hge : δ ≤ ‖γ 0 - x₀‖ := h0 ▸ ht₀_mem.2
    rw [hγ.2.1] at hge
    linarith
  have hstay : ∀ t ∈ Set.Icc (0 : ℝ) t₀, γ t ∈ Metric.closedBall x₀ δ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hlt : t < t₀
    · by_contra hgt
      have hmem : t ∈ S := ⟨⟨ht.1, le_trans ht.2 ht₀_Icc.2⟩, le_of_not_ge hgt⟩
      exact not_lt.mpr (csInf_le hS_bdd hmem) hlt
    · have heq : t = t₀ := le_antisymm ht.2 (not_lt.mp hlt)
      subst heq
      have hseq : Tendsto (fun n : ℕ => t₀ - t₀ / ((n : ℝ) + 2)) atTop (nhds t₀) := by
        have hdiv : Tendsto (fun n : ℕ => t₀ / ((n : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hdiv
      have hmem_Icc : ∀ n : ℕ, t₀ - t₀ / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
        intro n
        have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv_lt : t₀ / ((n : ℝ) + 2) < t₀ := div_lt_self ht₀_pos hn
        have hdiv_pos : 0 < t₀ / ((n : ℝ) + 2) := div_pos ht₀_pos (by positivity)
        exact ⟨by linarith, by linarith [ht₀_Icc.2]⟩
      have hle_seq : ∀ n : ℕ, ‖γ (t₀ - t₀ / ((n : ℝ) + 2)) - x₀‖ ≤ δ := by
        intro n
        have hdiv_pos : 0 < t₀ / ((n : ℝ) + 2) := div_pos ht₀_pos (by positivity)
        have hlt_n : t₀ - t₀ / ((n : ℝ) + 2) < t₀ := by linarith
        by_contra hgt
        exact not_lt.mpr (csInf_le hS_bdd ⟨hmem_Icc n, le_of_not_ge hgt⟩) hlt_n
      have hcomp : Tendsto (fun n : ℕ => ‖γ (t₀ - t₀ / ((n : ℝ) + 2)) - x₀‖)
          atTop (nhds ‖γ t₀ - x₀‖) :=
        (hnorm_cont t₀ ht₀_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Eventually.of_forall hmem_Icc))
      exact le_of_tendsto hcomp (Eventually.of_forall hle_seq)
  have hint_phi : IntervalIntegrable (fun t => φ (γ t) (v t)) volume 0 1 :=
    w11_phi_integrable hφ hγ
  have hint_0t₀ : IntervalIntegrable (fun t => φ (γ t) (v t)) volume 0 t₀ :=
    hint_phi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ht₀_Icc))
  have hint_t₀1 : IntervalIntegrable (fun t => φ (γ t) (v t)) volume t₀ 1 :=
    hint_phi.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ht₀_Icc)
      Set.right_mem_uIcc)
  have hv_0t₀ : IntervalIntegrable v volume 0 t₀ :=
    hγ.1.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ht₀_Icc))
  have hnorm_sub : δ / 2 ≤ ‖γ t₀ - x‖ := by
    have htri : ‖γ t₀ - x₀‖ ≤ ‖γ t₀ - x‖ + ‖x - x₀‖ := by
      have : γ t₀ - x₀ = (γ t₀ - x) + (x - x₀) := by abel
      rw [this]; exact norm_add_le _ _
    linarith [ht₀_mem.2]
  have hint_eq : ∫ s in (0 : ℝ)..t₀, v s = γ t₀ - x := by
    rw [w11_integral_sub hγ (Set.left_mem_Icc.mpr zero_le_one) ht₀_Icc, hγ.2.1]
  calc (m₀ / 4) * δ = (m₀ / 2) * (δ / 2) := by ring
    _ ≤ (m₀ / 2) * ‖γ t₀ - x‖ := mul_le_mul_of_nonneg_left hnorm_sub (by positivity)
    _ = (m₀ / 2) * ‖∫ s in (0 : ℝ)..t₀, v s‖ := by rw [hint_eq]
    _ ≤ (m₀ / 2) * ∫ s in (0 : ℝ)..t₀, ‖v s‖ :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm ht₀_Icc.1) (by positivity)
    _ = ∫ s in (0 : ℝ)..t₀, (m₀ / 2) * ‖v s‖ :=
        (intervalIntegral.integral_const_mul (m₀ / 2) (fun s => ‖v s‖)).symm
    _ ≤ ∫ s in (0 : ℝ)..t₀, φ (γ s) (v s) :=
        intervalIntegral.integral_mono_on ht₀_Icc.1 (hv_0t₀.norm.const_mul (m₀ / 2)) hint_0t₀
          (fun t ht => hlow (γ t) (hstay t ht) (v t))
    _ ≤ (∫ s in (0 : ℝ)..t₀, φ (γ s) (v s)) + (∫ s in t₀..1, φ (γ s) (v s)) :=
        le_add_of_nonneg_right
          (intervalIntegral.integral_nonneg ht₀_Icc.2 (fun t _ => phi_nonneg hφ (γ t) (v t)))
    _ = ∫ s in (0 : ℝ)..1, φ (γ s) (v s) :=
        intervalIntegral.integral_add_adjacent_intervals hint_0t₀ hint_t₀1

private lemma w11_exit_lower_from_end {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {γ v : ℝ → RN N} {y x x₀ : RN N} {δ m₀ : ℝ}
    (hδ : 0 < δ) (hm₀ : 0 < m₀) (hγ : IsW11Curve γ v y x)
    (hx : ‖x - x₀‖ < δ / 2)
    (hlow : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, (m₀ / 2) * ‖p‖ ≤ φ z p)
    (hexit : ∃ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖γ t - x₀‖) :
    (m₀ / 4) * δ ≤ ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by
  have hcont : ContinuousOn γ (Set.Icc 0 1) := w11_continuousOn hγ
  have hnorm_cont : ContinuousOn (fun t => ‖γ t - x₀‖) (Set.Icc 0 1) :=
    (hcont.sub continuousOn_const).norm
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | δ ≤ ‖γ t - x₀‖}
  have hS_ne : S.Nonempty := hexit
  have hS_closed : IsClosed S :=
    hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ht₁_mem.1
  have ht₁_lt : t₁ < 1 := by
    by_contra h
    have h1 : t₁ = 1 := le_antisymm ht₁_Icc.2 (not_lt.mp h)
    have hge : δ ≤ ‖γ 1 - x₀‖ := h1 ▸ ht₁_mem.2
    rw [hγ.2.2.1] at hge
    linarith
  have hstay : ∀ t ∈ Set.Icc t₁ (1 : ℝ), γ t ∈ Metric.closedBall x₀ δ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hgt : t₁ < t
    · by_contra hge
      have hmem : t ∈ S := ⟨⟨le_trans ht₁_Icc.1 ht.1, ht.2⟩, le_of_not_ge hge⟩
      exact not_lt.mpr (le_csSup hS_bdd hmem) hgt
    · have heq : t = t₁ := le_antisymm (not_lt.mp hgt) ht.1
      subst heq
      have hgap : 0 < 1 - t₁ := sub_pos.mpr ht₁_lt
      have hseq : Tendsto (fun n : ℕ => t₁ + (1 - t₁) / ((n : ℝ) + 2)) atTop (nhds t₁) := by
        have hdiv : Tendsto (fun n : ℕ => (1 - t₁) / ((n : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add hdiv
      have hmem_Icc : ∀ n : ℕ, t₁ + (1 - t₁) / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
        intro n
        have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv_lt : (1 - t₁) / ((n : ℝ) + 2) < 1 - t₁ := div_lt_self hgap hn
        have hdiv_pos : 0 < (1 - t₁) / ((n : ℝ) + 2) := div_pos hgap (by positivity)
        exact ⟨by linarith [ht₁_Icc.1], by linarith⟩
      have hle_seq : ∀ n : ℕ, ‖γ (t₁ + (1 - t₁) / ((n : ℝ) + 2)) - x₀‖ ≤ δ := by
        intro n
        have hdiv_pos : 0 < (1 - t₁) / ((n : ℝ) + 2) := div_pos hgap (by positivity)
        have hgt_n : t₁ < t₁ + (1 - t₁) / ((n : ℝ) + 2) := by linarith
        by_contra hge
        exact not_lt.mpr (le_csSup hS_bdd ⟨hmem_Icc n, le_of_not_ge hge⟩) hgt_n
      have hcomp : Tendsto (fun n : ℕ => ‖γ (t₁ + (1 - t₁) / ((n : ℝ) + 2)) - x₀‖)
          atTop (nhds ‖γ t₁ - x₀‖) :=
        (hnorm_cont t₁ ht₁_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Eventually.of_forall hmem_Icc))
      exact le_of_tendsto hcomp (Eventually.of_forall hle_seq)
  have hint_phi : IntervalIntegrable (fun t => φ (γ t) (v t)) volume 0 1 :=
    w11_phi_integrable hφ hγ
  have hint_0t₁ : IntervalIntegrable (fun t => φ (γ t) (v t)) volume 0 t₁ :=
    hint_phi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ht₁_Icc))
  have hint_t₁1 : IntervalIntegrable (fun t => φ (γ t) (v t)) volume t₁ 1 :=
    hint_phi.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ht₁_Icc)
      Set.right_mem_uIcc)
  have hv_t₁1 : IntervalIntegrable v volume t₁ 1 :=
    hγ.1.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ht₁_Icc)
      Set.right_mem_uIcc)
  have hnorm_sub : δ / 2 ≤ ‖x - γ t₁‖ := by
    have htri : ‖γ t₁ - x₀‖ ≤ ‖γ t₁ - x‖ + ‖x - x₀‖ := by
      have : γ t₁ - x₀ = (γ t₁ - x) + (x - x₀) := by abel
      rw [this]; exact norm_add_le _ _
    rw [norm_sub_rev]
    linarith [ht₁_mem.2]
  have hint_eq : ∫ s in t₁..1, v s = x - γ t₁ := by
    rw [w11_integral_sub hγ ht₁_Icc (Set.right_mem_Icc.mpr zero_le_one), hγ.2.2.1]
  calc (m₀ / 4) * δ = (m₀ / 2) * (δ / 2) := by ring
    _ ≤ (m₀ / 2) * ‖x - γ t₁‖ := mul_le_mul_of_nonneg_left hnorm_sub (by positivity)
    _ = (m₀ / 2) * ‖∫ s in t₁..1, v s‖ := by rw [hint_eq]
    _ ≤ (m₀ / 2) * ∫ s in t₁..1, ‖v s‖ :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm ht₁_Icc.2) (by positivity)
    _ = ∫ s in t₁..1, (m₀ / 2) * ‖v s‖ :=
        (intervalIntegral.integral_const_mul (m₀ / 2) (fun s => ‖v s‖)).symm
    _ ≤ ∫ s in t₁..1, φ (γ s) (v s) :=
        intervalIntegral.integral_mono_on ht₁_Icc.2 (hv_t₁1.norm.const_mul (m₀ / 2)) hint_t₁1
          (fun t ht => hlow (γ t) (hstay t ht) (v t))
    _ ≤ (∫ s in (0 : ℝ)..t₁, φ (γ s) (v s)) + (∫ s in t₁..1, φ (γ s) (v s)) :=
        le_add_of_nonneg_left
          (intervalIntegral.integral_nonneg ht₁_Icc.1 (fun t _ => phi_nonneg hφ (γ t) (v t)))
    _ = ∫ s in (0 : ℝ)..1, φ (γ s) (v s) :=
        intervalIntegral.integral_add_adjacent_intervals hint_0t₁ hint_t₁1

private lemma w11_stay_lower {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {L : RN N →L[ℝ] ℝ} {γ v : ℝ → RN N} {a b x₀ : RN N}
    {δ m₀ c ε₂ : ℝ} (hm₀ : 0 < m₀) (hc : 0 < c) (hε₂ : 0 ≤ ε₂)
    (hγ : IsW11Curve γ v a b)
    (hstay : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x₀ δ)
    (happrox : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, |φ z p - φ x₀ p| ≤ ε₂ * ‖p‖)
    (hlow : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, (m₀ / 2) * ‖p‖ ≤ φ z p)
    (hmagic : ∀ p : RN N, -c * L p ≤ φ x₀ p) :
    c * (-L (b - a) + ε₂ * ‖b - a‖) ≤
      (1 + 2 * ε₂ * (1 + c) / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by
  have hint_phi : IntervalIntegrable (fun t => φ (γ t) (v t)) volume 0 1 :=
    w11_phi_integrable hφ hγ
  have hint_eq : ∫ t in (0 : ℝ)..1, v t = b - a := by
    rw [w11_integral_sub hγ (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one), hγ.2.1, hγ.2.2.1]
  have hLv : ∫ t in (0 : ℝ)..1, (-c * L (v t)) = -c * L (b - a) := by
    rw [intervalIntegral.integral_const_mul, L.intervalIntegral_comp_comm hγ.1, hint_eq]
  have h1 : c * (-L (b - a)) ≤ (1 + 2 * ε₂ / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by
    have hL_int0 : IntervalIntegrable (fun t => L (v t)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact L.integrable_comp
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hγ.1)
    have hL_int : IntervalIntegrable (fun t => -c * L (v t)) volume 0 1 :=
      hL_int0.const_mul (-c)
    calc c * (-L (b - a)) = -c * L (b - a) := by ring
      _ = ∫ t in (0 : ℝ)..1, (-c * L (v t)) := hLv.symm
      _ ≤ ∫ t in (0 : ℝ)..1, (1 + 2 * ε₂ / m₀) * φ (γ t) (v t) := by
          apply intervalIntegral.integral_mono_on zero_le_one hL_int
            (hint_phi.const_mul (1 + 2 * ε₂ / m₀))
          intro t ht
          have h1a := hmagic (v t)
          have h1b := (abs_le.mp (happrox (γ t) (hstay t ht) (v t))).1
          have h1c := hlow (γ t) (hstay t ht) (v t)
          have hnorm_le : ‖v t‖ ≤ (2 / m₀) * φ (γ t) (v t) := by
            have := mul_le_mul_of_nonneg_left h1c (by positivity : 0 ≤ 2 / m₀)
            have hsimp : (2 / m₀) * ((m₀ / 2) * ‖v t‖) = ‖v t‖ := by
              field_simp [hm₀.ne']
            linarith
          have hmul : ε₂ * ‖v t‖ ≤ (2 * ε₂ / m₀) * φ (γ t) (v t) := by
            calc ε₂ * ‖v t‖ ≤ ε₂ * ((2 / m₀) * φ (γ t) (v t)) :=
                mul_le_mul_of_nonneg_left hnorm_le hε₂
              _ = (2 * ε₂ / m₀) * φ (γ t) (v t) := by ring
          linarith
      _ = (1 + 2 * ε₂ / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t) :=
          intervalIntegral.integral_const_mul _ _
  have h2 : c * (ε₂ * ‖b - a‖) ≤ (2 * ε₂ * c / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by
    have hnorm_ba : ‖b - a‖ ≤ (2 / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by
      have hba : (m₀ / 2) * ‖b - a‖ ≤ ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by
        calc (m₀ / 2) * ‖b - a‖ = (m₀ / 2) * ‖∫ t in (0 : ℝ)..1, v t‖ := by rw [hint_eq]
          _ ≤ (m₀ / 2) * ∫ t in (0 : ℝ)..1, ‖v t‖ :=
              mul_le_mul_of_nonneg_left
                (intervalIntegral.norm_integral_le_integral_norm zero_le_one) (by positivity)
          _ = ∫ t in (0 : ℝ)..1, (m₀ / 2) * ‖v t‖ :=
              (intervalIntegral.integral_const_mul _ _).symm
          _ ≤ ∫ t in (0 : ℝ)..1, φ (γ t) (v t) :=
              intervalIntegral.integral_mono_on zero_le_one (hγ.1.norm.const_mul (m₀ / 2))
                hint_phi (fun t ht => hlow (γ t) (hstay t ht) (v t))
      have := mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ 2 / m₀)
      have hsimp : (2 / m₀) * ((m₀ / 2) * ‖b - a‖) = ‖b - a‖ := by field_simp [hm₀.ne']
      linarith
    calc c * (ε₂ * ‖b - a‖) = (c * ε₂) * ‖b - a‖ := by ring
      _ ≤ (c * ε₂) * ((2 / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t)) :=
          mul_le_mul_of_nonneg_left hnorm_ba (by positivity)
      _ = (2 * ε₂ * c / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by ring
  calc c * (-L (b - a) + ε₂ * ‖b - a‖)
      = c * (-L (b - a)) + c * (ε₂ * ‖b - a‖) := by ring
    _ ≤ (1 + 2 * ε₂ / m₀) * (∫ t in (0 : ℝ)..1, φ (γ t) (v t)) +
        (2 * ε₂ * c / m₀) * (∫ t in (0 : ℝ)..1, φ (γ t) (v t)) := add_le_add h1 h2
    _ = (1 + 2 * ε₂ * (1 + c) / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := by ring

private lemma mvt_defining_fn {N : ℕ} {f : RN N → ℝ} {x₀ : RN N} {δ ε₂ : ℝ}
    (hf : ContDiff ℝ ⊤ f)
    (hdf : ∀ z ∈ Metric.closedBall x₀ δ, ‖fderiv ℝ f z - fderiv ℝ f x₀‖ ≤ ε₂)
    {z₁ z₂ : RN N} (hz₁ : z₁ ∈ Metric.closedBall x₀ δ) (hz₂ : z₂ ∈ Metric.closedBall x₀ δ) :
    |(f z₂ - f z₁) - fderiv ℝ f x₀ (z₂ - z₁)| ≤ ε₂ * ‖z₂ - z₁‖ := by
  let L := fderiv ℝ f x₀
  let h : RN N → ℝ := fun z => f z - L z
  have hdiff : ∀ z ∈ Metric.closedBall x₀ δ, DifferentiableAt ℝ h z := fun z _ =>
    (hf.differentiable (by simp) z).sub L.differentiableAt
  have hfderiv_h : ∀ z ∈ Metric.closedBall x₀ δ, ‖fderiv ℝ h z‖ ≤ ε₂ := by
    intro z hz
    have hfd : fderiv ℝ h z = fderiv ℝ f z - L := by
      have := (hf.differentiable (by simp) z).hasFDerivAt.sub L.hasFDerivAt
      exact this.fderiv
    rw [hfd]
    exact hdf z hz
  have hmvt := (convex_closedBall x₀ δ).norm_image_sub_le_of_norm_fderiv_le
    hdiff hfderiv_h hz₁ hz₂
  have heq : h z₂ - h z₁ = (f z₂ - f z₁) - L (z₂ - z₁) := by
    simp only [h, map_sub]
    ring
  rw [heq, Real.norm_eq_abs] at hmvt
  exact hmvt

private lemma aux_BA_bound {η nL m₀ c ε₁ W ε₂ : ℝ}
    (hη : 0 < η) (hnL : 0 ≤ nL) (hm₀ : 0 < m₀) (hc : 0 < c)
    (hε₁_eq : ε₁ = η / (8 * (nL + 1)))
    (hW : 0 < W) (hε₂_pos : 0 < ε₂) (hε₂_W : ε₂ * W ≤ 1 / 2) (hε₂_1 : ε₂ ≤ 1)
    (hε₂_η : ε₂ ≤ η / (2 * (2 * (nL + 1) *
      (2 * W + 2 * c * W + 2 * c * (1 + c) / m₀) + c + 1))) :
    ((c + ε₁ + ε₂ * W) / (1 - ε₂ * W) - c / (1 + 2 * ε₂ * (1 + c) / m₀)) *
      (nL + ε₂) + c * ε₂ ≤ η := by
  have hε₁_pos : 0 < ε₁ := by rw [hε₁_eq]; positivity
  have hdenomA : 0 < 1 + 2 * ε₂ * (1 + c) / m₀ := by positivity
  have hdenomB_half : 1 / 2 ≤ 1 - ε₂ * W := by linarith
  have hdenomB_pos : 0 < 1 - ε₂ * W := by linarith
  have hB_sub : (c + ε₁ + ε₂ * W) / (1 - ε₂ * W) - c ≤
      2 * ε₁ + 2 * ε₂ * W + 2 * c * ε₂ * W := by
    have h1 : (c + ε₁ + ε₂ * W) / (1 - ε₂ * W) - c =
        (ε₁ + ε₂ * W + c * ε₂ * W) / (1 - ε₂ * W) := by
      field_simp [hdenomB_pos.ne']; ring
    rw [h1, div_le_iff₀ hdenomB_pos]
    have hnum : 0 ≤ ε₁ + ε₂ * W + c * ε₂ * W := by positivity
    nlinarith only [hdenomB_half, hnum]
  have hc_sub : c - c / (1 + 2 * ε₂ * (1 + c) / m₀) ≤ 2 * ε₂ * c * (1 + c) / m₀ := by
    have h1 : c - c / (1 + 2 * ε₂ * (1 + c) / m₀) =
        (2 * ε₂ * c * (1 + c) / m₀) / (1 + 2 * ε₂ * (1 + c) / m₀) := by
      field_simp [hdenomA.ne']; ring
    rw [h1, div_le_iff₀ hdenomA]
    have hnum : 0 ≤ 2 * ε₂ * c * (1 + c) / m₀ := by positivity
    have hge1 : 1 ≤ 1 + 2 * ε₂ * (1 + c) / m₀ := by
      have : 0 ≤ 2 * ε₂ * (1 + c) / m₀ := by positivity
      linarith
    nlinarith only [hnum, hge1]
  set K : ℝ := 2 * W + 2 * c * W + 2 * c * (1 + c) / m₀
  have hK_nn : 0 ≤ K := by positivity
  have hBA_le : (c + ε₁ + ε₂ * W) / (1 - ε₂ * W) - c / (1 + 2 * ε₂ * (1 + c) / m₀) ≤
      2 * ε₁ + ε₂ * K := by
    have hKeq : 2 * ε₂ * W + 2 * c * ε₂ * W + 2 * ε₂ * c * (1 + c) / m₀ = ε₂ * K := by
      dsimp [K]; ring
    linarith only [hB_sub, hc_sub, hKeq]
  have hBA_nn : 0 ≤ (c + ε₁ + ε₂ * W) / (1 - ε₂ * W) - c / (1 + 2 * ε₂ * (1 + c) / m₀) := by
    have hAc : c / (1 + 2 * ε₂ * (1 + c) / m₀) ≤ c := by
      rw [div_le_iff₀ hdenomA]
      have : 0 ≤ 2 * ε₂ * (1 + c) / m₀ := by positivity
      nlinarith only [hc, this]
    have hcB : c ≤ (c + ε₁ + ε₂ * W) / (1 - ε₂ * W) := by
      rw [le_div_iff₀ hdenomB_pos]
      have : 0 ≤ ε₂ * W := by positivity
      nlinarith only [hc, hε₁_pos, this]
    linarith only [hAc, hcB]
  have hterm1 :
      ((c + ε₁ + ε₂ * W) / (1 - ε₂ * W) - c / (1 + 2 * ε₂ * (1 + c) / m₀)) * (nL + ε₂) ≤
      (2 * ε₁ + ε₂ * K) * (nL + 1) := by
    calc ((c + ε₁ + ε₂ * W) / (1 - ε₂ * W) - c / (1 + 2 * ε₂ * (1 + c) / m₀)) * (nL + ε₂)
        ≤ ((c + ε₁ + ε₂ * W) / (1 - ε₂ * W) - c / (1 + 2 * ε₂ * (1 + c) / m₀)) * (nL + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hBA_nn
      _ ≤ (2 * ε₁ + ε₂ * K) * (nL + 1) :=
          mul_le_mul_of_nonneg_right hBA_le (by positivity)
  have h2ε₁ : 2 * ε₁ * (nL + 1) ≤ η / 4 := by
    rw [hε₁_eq]
    have hpos : (0 : ℝ) < nL + 1 := by positivity
    field_simp [hpos.ne']
    linarith
  set D : ℝ := 2 * (nL + 1) * K + c + 1
  have hD_pos : 0 < D := by positivity
  have hε₂D : ε₂ * D ≤ η / 2 := by
    calc ε₂ * D ≤ (η / (2 * D)) * D := mul_le_mul_of_nonneg_right hε₂_η hD_pos.le
      _ = η / 2 := by field_simp [hD_pos.ne']
  have hrest : ε₂ * K * (nL + 1) + c * ε₂ ≤ ε₂ * D := by
    have hle : K * (nL + 1) + c ≤ D := by
      dsimp [D]
      have : 0 ≤ (nL + 1) * K := by positivity
      linarith
    calc ε₂ * K * (nL + 1) + c * ε₂ = ε₂ * (K * (nL + 1) + c) := by ring
      _ ≤ ε₂ * D := mul_le_mul_of_nonneg_left hle hε₂_pos.le
  linarith only [hterm1, h2ε₁, hε₂D, hrest, hη]

private lemma upper_bound_from_mem {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {E U : Set (RN N)} {f : RN N → ℝ} {L : RN N →L[ℝ] ℝ}
    {x₀ x w_star : RN N} {δ c ε₁ W ε₂ B : ℝ}
    (hδ : 0 < δ) (hc_pos : 0 < c) (hW : 0 < W) (hε₂_pos : 0 < ε₂)
    (hε₂_W : ε₂ * W ≤ 1 / 2) (hW_ge : ‖w_star‖ ≤ W) (hw_star : L w_star = -1)
    (hr_star : φ x₀ w_star < c + ε₁) (hB_eq : B = (c + ε₁ + ε₂ * W) / (1 - ε₂ * W))
    (hcB : c ≤ B) (hδ_U_sub : Metric.closedBall x₀ δ ⊆ U)
    (hU_out : ∀ z ∈ U, z ∈ E → f z ≤ 0)
    (happrox : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, |φ z p - φ x₀ p| ≤ ε₂ * ‖p‖)
    (hmvt : ∀ z₁ ∈ Metric.closedBall x₀ δ, ∀ z₂ ∈ Metric.closedBall x₀ δ,
      |(f z₂ - f z₁) - L (z₂ - z₁)| ≤ ε₂ * ‖z₂ - z₁‖)
    (hx_half : ‖x - x₀‖ < δ / 2) (hx_ball : x ∈ Metric.closedBall x₀ δ)
    (hfx_small_W : |f x| * (2 * W) < δ / 4) (hxE : x ∈ E) :
    sInf {d : ℝ | ∃ y ∉ E, d = finslerDist φ y x} ≤ B * (-f x) := by
  have hfx_le : f x ≤ 0 := hU_out x (hδ_U_sub hx_ball) hxE
  have habs_fx : |f x| = -f x := abs_of_nonpos hfx_le
  have hdenomB_pos : 0 < 1 - ε₂ * W := by linarith
  have hB_pos : 0 < B := lt_of_lt_of_le hc_pos hcB
  apply le_of_forall_pos_le_add
  intro ε hε
  let τ : ℝ := min (ε / (2 * B + 1)) (δ / (8 * W))
  have hτ : 0 < τ := lt_min (div_pos hε (by positivity)) (by positivity)
  let t : ℝ := (-f x + τ) / (1 - ε₂ * W)
  have ht : 0 < t := div_pos (by linarith) hdenomB_pos
  let y : RN N := x - t • w_star
  have hy_dist : ‖y - x₀‖ ≤ δ := by
    have htw : t * ‖w_star‖ < δ / 2 := by
      have ht_le : t ≤ 2 * (-f x + τ) := by
        dsimp [t]; rw [div_le_iff₀ hdenomB_pos]; nlinarith only [hε₂_W, hfx_le, hτ]
      have hτW : τ * (2 * W) ≤ δ / 4 := by
        have h1 : τ ≤ δ / (8 * W) := min_le_right _ _
        calc τ * (2 * W) ≤ (δ / (8 * W)) * (2 * W) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = δ / 4 := by field_simp [hW.ne']; ring
      calc t * ‖w_star‖ ≤ t * W := mul_le_mul_of_nonneg_left hW_ge ht.le
        _ ≤ 2 * (-f x + τ) * W := mul_le_mul_of_nonneg_right ht_le hW.le
        _ = (-f x) * (2 * W) + τ * (2 * W) := by ring
        _ < δ / 4 + δ / 4 := by rw [← habs_fx]; linarith
        _ = δ / 2 := by ring
    have htri : ‖y - x₀‖ ≤ ‖x - x₀‖ + ‖t • w_star‖ := by
      have : y - x₀ = (x - x₀) - t • w_star := by dsimp [y]; abel
      rw [this]; exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg ht.le] at htri
    linarith
  have hy_ball : y ∈ Metric.closedBall x₀ δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hy_dist
  have hy_notE : y ∉ E := by
    intro hyE
    have hfy_le : f y ≤ 0 := hU_out y (hδ_U_sub hy_ball) hyE
    have hmvt_yx := (abs_le.mp (hmvt y hy_ball x hx_ball)).2
    have hxy : x - y = t • w_star := by dsimp [y]; abel
    rw [hxy, map_smul, hw_star, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le] at hmvt_yx
    have ht_eq : t * (1 - ε₂ * W) = -f x + τ := div_mul_cancel₀ _ hdenomB_pos.ne'
    have hmul_le : ε₂ * (t * ‖w_star‖) ≤ ε₂ * (t * W) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_ge ht.le) hε₂_pos.le
    linarith only [hfy_le, hmvt_yx, ht_eq, hmul_le, hτ]
  have hbdd : BddBelow {d : ℝ | ∃ z ∉ E, d = finslerDist φ z x} :=
    ⟨0, by rintro d ⟨z, _, rfl⟩; exact finslerDist_nonneg hφ z x⟩
  have hdist_yx : finslerDist φ y x ≤ B * (-f x + τ) := by
    apply finslerDist_le_straightLine hφ hy_ball hx_ball
    intro z hz
    have hxy : x - y = t • w_star := by dsimp [y]; abel
    rw [hxy, hφ.1 z w_star t ht.le]
    have h1 := (abs_le.mp (happrox z hz w_star)).2
    have h2 : φ z w_star ≤ c + ε₁ + ε₂ * W := by
      have : ε₂ * ‖w_star‖ ≤ ε₂ * W := mul_le_mul_of_nonneg_left hW_ge hε₂_pos.le
      linarith only [h1, hr_star, this]
    calc t * φ z w_star ≤ t * (c + ε₁ + ε₂ * W) := mul_le_mul_of_nonneg_left h2 ht.le
      _ = B * (-f x + τ) := by rw [hB_eq]; dsimp [t]; ring
  have hBτ : B * τ ≤ ε := by
    have h1 : τ ≤ ε / (2 * B + 1) := min_le_left _ _
    calc B * τ ≤ B * (ε / (2 * B + 1)) := mul_le_mul_of_nonneg_left h1 hB_pos.le
      _ ≤ (2 * B + 1) * (ε / (2 * B + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  calc sInf {d : ℝ | ∃ z ∉ E, d = finslerDist φ z x}
      ≤ finslerDist φ y x := csInf_le hbdd ⟨y, hy_notE, rfl⟩
    _ ≤ B * (-f x + τ) := hdist_yx
    _ = B * (-f x) + B * τ := by ring
    _ ≤ B * (-f x) + ε := by linarith

private lemma upper_bound_from_not_mem {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {E U : Set (RN N)} {f : RN N → ℝ} {L : RN N →L[ℝ] ℝ}
    {x₀ x w_star : RN N} {δ c ε₁ W ε₂ B : ℝ}
    (hδ : 0 < δ) (hc_pos : 0 < c) (hW : 0 < W) (hε₂_pos : 0 < ε₂)
    (hε₂_W : ε₂ * W ≤ 1 / 2) (hW_ge : ‖w_star‖ ≤ W) (hw_star : L w_star = -1)
    (hr_star : φ x₀ w_star < c + ε₁) (hB_eq : B = (c + ε₁ + ε₂ * W) / (1 - ε₂ * W))
    (hcB : c ≤ B) (hδ_U_sub : Metric.closedBall x₀ δ ⊆ U)
    (hU_in : ∀ z ∈ U, f z < 0 → z ∈ E)
    (happrox : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, |φ z p - φ x₀ p| ≤ ε₂ * ‖p‖)
    (hmvt : ∀ z₁ ∈ Metric.closedBall x₀ δ, ∀ z₂ ∈ Metric.closedBall x₀ δ,
      |(f z₂ - f z₁) - L (z₂ - z₁)| ≤ ε₂ * ‖z₂ - z₁‖)
    (hx_half : ‖x - x₀‖ < δ / 2) (hx_ball : x ∈ Metric.closedBall x₀ δ)
    (hfx_small_W : |f x| * (2 * W) < δ / 4) (hxE : x ∉ E) :
    sInf {d : ℝ | ∃ y ∈ E, d = finslerDist φ x y} ≤ B * f x := by
  have hfx_ge : 0 ≤ f x := by
    by_contra hlt
    exact hxE (hU_in x (hδ_U_sub hx_ball) (not_le.mp hlt))
  have habs_fx : |f x| = f x := abs_of_nonneg hfx_ge
  have hdenomB_pos : 0 < 1 - ε₂ * W := by linarith
  have hB_pos : 0 < B := lt_of_lt_of_le hc_pos hcB
  apply le_of_forall_pos_le_add
  intro ε hε
  let τ : ℝ := min (ε / (2 * B + 1)) (δ / (8 * W))
  have hτ : 0 < τ := lt_min (div_pos hε (by positivity)) (by positivity)
  let t : ℝ := (f x + τ) / (1 - ε₂ * W)
  have ht : 0 < t := div_pos (by linarith) hdenomB_pos
  let y : RN N := x + t • w_star
  have hy_dist : ‖y - x₀‖ ≤ δ := by
    have htw : t * ‖w_star‖ < δ / 2 := by
      have ht_le : t ≤ 2 * (f x + τ) := by
        dsimp [t]; rw [div_le_iff₀ hdenomB_pos]; nlinarith only [hε₂_W, hfx_ge, hτ]
      have hτW : τ * (2 * W) ≤ δ / 4 := by
        have h1 : τ ≤ δ / (8 * W) := min_le_right _ _
        calc τ * (2 * W) ≤ (δ / (8 * W)) * (2 * W) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = δ / 4 := by field_simp [hW.ne']; ring
      calc t * ‖w_star‖ ≤ t * W := mul_le_mul_of_nonneg_left hW_ge ht.le
        _ ≤ 2 * (f x + τ) * W := mul_le_mul_of_nonneg_right ht_le hW.le
        _ = f x * (2 * W) + τ * (2 * W) := by ring
        _ < δ / 4 + δ / 4 := by rw [← habs_fx]; linarith
        _ = δ / 2 := by ring
    have htri : ‖y - x₀‖ ≤ ‖x - x₀‖ + ‖t • w_star‖ := by
      have : y - x₀ = (x - x₀) + t • w_star := by dsimp [y]; abel
      rw [this]; exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg ht.le] at htri
    linarith
  have hy_ball : y ∈ Metric.closedBall x₀ δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hy_dist
  have hy_inE : y ∈ E := by
    apply hU_in y (hδ_U_sub hy_ball)
    have hmvt_xy := (abs_le.mp (hmvt x hx_ball y hy_ball)).2
    have hyx : y - x = t • w_star := by dsimp [y]; abel
    rw [hyx, map_smul, hw_star, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le] at hmvt_xy
    have ht_eq : t * (1 - ε₂ * W) = f x + τ := div_mul_cancel₀ _ hdenomB_pos.ne'
    have hmul_le : ε₂ * (t * ‖w_star‖) ≤ ε₂ * (t * W) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_ge ht.le) hε₂_pos.le
    linarith only [hmvt_xy, ht_eq, hmul_le, hτ]
  have hbdd : BddBelow {d : ℝ | ∃ z ∈ E, d = finslerDist φ x z} :=
    ⟨0, by rintro d ⟨z, _, rfl⟩; exact finslerDist_nonneg hφ x z⟩
  have hdist_xy : finslerDist φ x y ≤ B * (f x + τ) := by
    apply finslerDist_le_straightLine hφ hx_ball hy_ball
    intro z hz
    have hyx : y - x = t • w_star := by dsimp [y]; abel
    rw [hyx, hφ.1 z w_star t ht.le]
    have h1 := (abs_le.mp (happrox z hz w_star)).2
    have h2 : φ z w_star ≤ c + ε₁ + ε₂ * W := by
      have : ε₂ * ‖w_star‖ ≤ ε₂ * W := mul_le_mul_of_nonneg_left hW_ge hε₂_pos.le
      linarith only [h1, hr_star, this]
    calc t * φ z w_star ≤ t * (c + ε₁ + ε₂ * W) := mul_le_mul_of_nonneg_left h2 ht.le
      _ = B * (f x + τ) := by rw [hB_eq]; dsimp [t]; ring
  have hBτ : B * τ ≤ ε := by
    have h1 : τ ≤ ε / (2 * B + 1) := min_le_left _ _
    calc B * τ ≤ B * (ε / (2 * B + 1)) := mul_le_mul_of_nonneg_left h1 hB_pos.le
      _ ≤ (2 * B + 1) * (ε / (2 * B + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  calc sInf {d : ℝ | ∃ z ∈ E, d = finslerDist φ x z}
      ≤ finslerDist φ x y := csInf_le hbdd ⟨y, hy_inE, rfl⟩
    _ ≤ B * (f x + τ) := hdist_xy
    _ = B * f x + B * τ := by ring
    _ ≤ B * f x + ε := by linarith

private lemma lower_bound_from_mem {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {E U : Set (RN N)} {f : RN N → ℝ} {L : RN N →L[ℝ] ℝ}
    {x₀ x : RN N} {δ m₀ c ε₂ A : ℝ}
    (hδ : 0 < δ) (hm₀ : 0 < m₀) (hc_pos : 0 < c) (hε₂_pos : 0 < ε₂)
    (hA_eq : A = c / (1 + 2 * ε₂ * (1 + c) / m₀)) (hAc : A ≤ c)
    (hx₀ : x₀ ∈ frontier E) (hδ_U_sub : Metric.closedBall x₀ δ ⊆ U)
    (hU_in : ∀ z ∈ U, f z < 0 → z ∈ E) (hU_out : ∀ z ∈ U, z ∈ E → f z ≤ 0)
    (happrox : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, |φ z p - φ x₀ p| ≤ ε₂ * ‖p‖)
    (hlow : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, (m₀ / 2) * ‖p‖ ≤ φ z p)
    (hmagic : ∀ p : RN N, -c * L p ≤ φ x₀ p)
    (hmvt : ∀ z₁ ∈ Metric.closedBall x₀ δ, ∀ z₂ ∈ Metric.closedBall x₀ δ,
      |(f z₂ - f z₁) - L (z₂ - z₁)| ≤ ε₂ * ‖z₂ - z₁‖)
    (hx_half : ‖x - x₀‖ < δ / 2) (hx_ball : x ∈ Metric.closedBall x₀ δ)
    (hfx_small_exit : c * |f x| ≤ (m₀ / 4) * δ) (hxE : x ∈ E) :
    A * (-f x) ≤ sInf {d : ℝ | ∃ y ∉ E, d = finslerDist φ y x} := by
  have hfx_le : f x ≤ 0 := hU_out x (hδ_U_sub hx_ball) hxE
  have hneg_fx : 0 ≤ -f x := neg_nonneg.mpr hfx_le
  have habs_fx : |f x| = -f x := abs_of_nonpos hfx_le
  have hdenomA : 0 < 1 + 2 * ε₂ * (1 + c) / m₀ := by positivity
  have hne : {d : ℝ | ∃ y ∉ E, d = finslerDist φ y x}.Nonempty := by
    have hcl : x₀ ∈ closure Eᶜ := by rw [closure_compl]; exact hx₀.2
    obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x₀, hcl⟩
    exact ⟨finslerDist φ y x, y, hy, rfl⟩
  apply le_csInf hne
  rintro d ⟨y, hy_notE, rfl⟩
  apply le_finslerDist
  intro γ v hγ
  by_cases hexit : ∃ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖γ t - x₀‖
  · have h1 := w11_exit_lower_from_end hφ hδ hm₀ hγ hx_half hlow hexit
    calc A * (-f x) ≤ c * (-f x) := mul_le_mul_of_nonneg_right hAc hneg_fx
      _ = c * |f x| := by rw [habs_fx]
      _ ≤ (m₀ / 4) * δ := hfx_small_exit
      _ ≤ ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := h1
  · push Not at hexit
    have hstay : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x₀ δ := fun t ht => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt (hexit t ht)
    have hy_ball : y ∈ Metric.closedBall x₀ δ := by
      rw [← hγ.2.1]; exact hstay 0 (Set.left_mem_Icc.mpr zero_le_one)
    have hfy_ge : 0 ≤ f y := by
      by_contra hlt
      exact hy_notE (hU_in y (hδ_U_sub hy_ball) (not_le.mp hlt))
    have hmvt_yx := (abs_le.mp (hmvt y hy_ball x hx_ball)).1
    have hstep : -f x ≤ -L (x - y) + ε₂ * ‖x - y‖ := by linarith only [hfy_ge, hmvt_yx]
    have hstay_lo := w11_stay_lower hφ hm₀ hc_pos hε₂_pos.le hγ hstay happrox hlow hmagic
    have hprod : c * (-f x) ≤
        (1 + 2 * ε₂ * (1 + c) / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t) :=
      le_trans (mul_le_mul_of_nonneg_left hstep hc_pos.le) hstay_lo
    rw [hA_eq, div_mul_eq_mul_div, div_le_iff₀ hdenomA]
    linarith only [hprod]

private lemma lower_bound_from_not_mem {N : ℕ} {φ : RN N → RN N → ℝ}
    (hφ : IsFinslerMetric φ) {E U : Set (RN N)} {f : RN N → ℝ} {L : RN N →L[ℝ] ℝ}
    {x₀ x : RN N} {δ m₀ c ε₂ A : ℝ}
    (hδ : 0 < δ) (hm₀ : 0 < m₀) (hc_pos : 0 < c) (hε₂_pos : 0 < ε₂)
    (hA_eq : A = c / (1 + 2 * ε₂ * (1 + c) / m₀)) (hAc : A ≤ c)
    (hx₀ : x₀ ∈ frontier E) (hδ_U_sub : Metric.closedBall x₀ δ ⊆ U)
    (hU_in : ∀ z ∈ U, f z < 0 → z ∈ E) (hU_out : ∀ z ∈ U, z ∈ E → f z ≤ 0)
    (happrox : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, |φ z p - φ x₀ p| ≤ ε₂ * ‖p‖)
    (hlow : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, (m₀ / 2) * ‖p‖ ≤ φ z p)
    (hmagic : ∀ p : RN N, -c * L p ≤ φ x₀ p)
    (hmvt : ∀ z₁ ∈ Metric.closedBall x₀ δ, ∀ z₂ ∈ Metric.closedBall x₀ δ,
      |(f z₂ - f z₁) - L (z₂ - z₁)| ≤ ε₂ * ‖z₂ - z₁‖)
    (hx_half : ‖x - x₀‖ < δ / 2) (hx_ball : x ∈ Metric.closedBall x₀ δ)
    (hfx_small_exit : c * |f x| ≤ (m₀ / 4) * δ) (hxE : x ∉ E) :
    A * f x ≤ sInf {d : ℝ | ∃ y ∈ E, d = finslerDist φ x y} := by
  have hfx_ge : 0 ≤ f x := by
    by_contra hlt
    exact hxE (hU_in x (hδ_U_sub hx_ball) (not_le.mp hlt))
  have habs_fx : |f x| = f x := abs_of_nonneg hfx_ge
  have hdenomA : 0 < 1 + 2 * ε₂ * (1 + c) / m₀ := by positivity
  have hne : {d : ℝ | ∃ y ∈ E, d = finslerDist φ x y}.Nonempty := by
    obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x₀, hx₀.1⟩
    exact ⟨finslerDist φ x y, y, hy, rfl⟩
  apply le_csInf hne
  rintro d ⟨y, hy_inE, rfl⟩
  apply le_finslerDist
  intro γ v hγ
  by_cases hexit : ∃ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖γ t - x₀‖
  · have h1 := w11_exit_lower_from_start hφ hδ hm₀ hγ hx_half hlow hexit
    calc A * f x ≤ c * f x := mul_le_mul_of_nonneg_right hAc hfx_ge
      _ = c * |f x| := by rw [habs_fx]
      _ ≤ (m₀ / 4) * δ := hfx_small_exit
      _ ≤ ∫ t in (0 : ℝ)..1, φ (γ t) (v t) := h1
  · push Not at hexit
    have hstay : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x₀ δ := fun t ht => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt (hexit t ht)
    have hy_ball : y ∈ Metric.closedBall x₀ δ := by
      rw [← hγ.2.2.1]; exact hstay 1 (Set.right_mem_Icc.mpr zero_le_one)
    have hfy_le : f y ≤ 0 := hU_out y (hδ_U_sub hy_ball) hy_inE
    have hmvt_xy := (abs_le.mp (hmvt x hx_ball y hy_ball)).1
    have hstep : f x ≤ -L (y - x) + ε₂ * ‖y - x‖ := by linarith only [hfy_le, hmvt_xy]
    have hstay_lo := w11_stay_lower hφ hm₀ hc_pos hε₂_pos.le hγ hstay happrox hlow hmagic
    have hprod : c * f x ≤
        (1 + 2 * ε₂ * (1 + c) / m₀) * ∫ t in (0 : ℝ)..1, φ (γ t) (v t) :=
      le_trans (mul_le_mul_of_nonneg_left hstep hc_pos.le) hstay_lo
    rw [hA_eq, div_mul_eq_mul_div, div_le_iff₀ hdenomA]
    linarith only [hprod]

private lemma differentiableAt_signedFinslerDist {N : ℕ}
    (φ : RN N → RN N → ℝ) (E : Set (RN N))
    (hφ : IsFinslerMetric φ) (hE : HasSmoothHypersurfaceBoundary E)
    (x₀ : RN N) (hx₀ : x₀ ∈ frontier E) :
    DifferentiableAt ℝ (signedFinslerDist φ E) x₀ := by
  obtain ⟨U, hU_open, hx₀U, f, hf, hf0, hdf0, hU_in, hU_out⟩ := hE x₀ hx₀
  set L : RN N →L[ℝ] ℝ := fderiv ℝ f x₀
  have hL_ne : L ≠ 0 := hdf0
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  have hN : ∃ u : RN N, u ≠ 0 := by
    by_contra h
    push Not at h
    apply hL_ne
    ext u
    rw [h u, map_zero, zero_apply]
  obtain ⟨m₀, hm₀, hm₀_lb⟩ := phi_lower_at hφ hN x₀
  let S_dir : Set ℝ := {r : ℝ | ∃ w : RN N, L w = -1 ∧ r = φ x₀ w}
  have hS_ne : S_dir.Nonempty := by
    have hLu : ∃ u : RN N, L u ≠ 0 := by
      by_contra h; push Not at h; exact hL_ne (ContinuousLinearMap.ext h)
    obtain ⟨u, hu⟩ := hLu
    refine ⟨φ x₀ (-(L u)⁻¹ • u), -(L u)⁻¹ • u, ?_, rfl⟩
    simp [map_smul, inv_mul_cancel₀ hu]
  have hS_lb : ∀ r ∈ S_dir, m₀ / ‖L‖ ≤ r := by
    rintro r ⟨w, hw, rfl⟩
    have h1 : (1 : ℝ) ≤ ‖L‖ * ‖w‖ := by
      have := L.le_opNorm w
      rw [hw, Real.norm_eq_abs, abs_neg, abs_one] at this
      exact this
    have hw_lb : 1 / ‖L‖ ≤ ‖w‖ := by
      rw [div_le_iff₀ hL_pos]
      linarith
    calc m₀ / ‖L‖ = m₀ * (1 / ‖L‖) := by ring
      _ ≤ m₀ * ‖w‖ := mul_le_mul_of_nonneg_left hw_lb hm₀.le
      _ ≤ φ x₀ w := hm₀_lb w
  have hS_bdd : BddBelow S_dir := ⟨m₀ / ‖L‖, hS_lb⟩
  set c : ℝ := sInf S_dir
  have hc_pos : 0 < c := lt_of_lt_of_le (div_pos hm₀ hL_pos) (le_csInf hS_ne hS_lb)
  have hmagic : ∀ p : RN N, -c * L p ≤ φ x₀ p := by
    intro p
    by_cases hp : L p < 0
    · let t : ℝ := -L p
      have ht : 0 < t := neg_pos.mpr hp
      let w : RN N := t⁻¹ • p
      have hw : L w = -1 := by
        simp only [w, map_smul, smul_eq_mul, t]
        have hLp : L p ≠ 0 := ne_of_lt hp
        field_simp [hLp]
      have hcw : c ≤ φ x₀ w := csInf_le hS_bdd ⟨w, hw, rfl⟩
      have hEq : p = t • w := by
        simp [w, smul_smul, mul_inv_cancel₀ ht.ne']
      calc -c * L p = t * c := by simp [t]; ring
        _ ≤ t * φ x₀ w := mul_le_mul_of_nonneg_left hcw ht.le
        _ = φ x₀ (t • w) := (hφ.1 x₀ w t ht.le).symm
        _ = φ x₀ p := by rw [← hEq]
    · have h0 : 0 ≤ L p := not_lt.mp hp
      have hneg : -c * L p ≤ 0 := by nlinarith only [hc_pos, h0]
      exact le_trans hneg (phi_nonneg hφ x₀ p)
  refine HasFDerivAt.differentiableAt (f' := c • L) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro η hη
  have h0_val : signedFinslerDist φ E x₀ = 0 := signedFinslerDist_frontier_eq_zero hφ hx₀
  set ε₁ : ℝ := η / (8 * (‖L‖ + 1)) with hε₁_def
  have hε₁ : 0 < ε₁ := div_pos hη (by positivity)
  obtain ⟨_, ⟨w_star, hw_star, rfl⟩, hr_star⟩ :=
    exists_lt_of_csInf_lt hS_ne (by linarith : c < c + ε₁)
  set W : ℝ := ‖w_star‖ + 1
  have hW : 0 < W := by positivity
  have hW_ge : ‖w_star‖ ≤ W := by dsimp [W]; linarith
  set D : ℝ := 2 * (‖L‖ + 1) * (2 * W + 2 * c * W + 2 * c * (1 + c) / m₀) + c + 1
  have hD : 0 < D := by positivity
  set ε₂ : ℝ := min (min (m₀ / 4) (1 / (2 * W))) (min 1 (η / (2 * D)))
  have hε₂_pos : 0 < ε₂ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos (by positivity))
  have hε₂_m₀ : ε₂ ≤ m₀ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₂_W : ε₂ * W ≤ 1 / 2 := by
    have h1 : ε₂ ≤ 1 / (2 * W) := le_trans (min_le_left _ _) (min_le_right _ _)
    calc ε₂ * W ≤ (1 / (2 * W)) * W := mul_le_mul_of_nonneg_right h1 hW.le
      _ = 1 / 2 := by field_simp [hW.ne']
  have hε₂_1 : ε₂ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε₂_η : ε₂ ≤ η / (2 * D) := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨δ_phi, hδ_phi, happrox_phi⟩ := phi_approx_near hφ x₀ hε₂_pos
  obtain ⟨δ_U, hδ_U, hU_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  have hdf_cont : ContinuousAt (fderiv ℝ f) x₀ :=
    (hf.continuous_fderiv (by simp)).continuousAt
  obtain ⟨δ_f, hδ_f, hdf_sub⟩ := Metric.continuousAt_iff.mp hdf_cont ε₂ hε₂_pos
  set δ : ℝ := min δ_phi (min (δ_U / 2) (δ_f / 2))
  have hδ : 0 < δ := lt_min hδ_phi (lt_min (half_pos hδ_U) (half_pos hδ_f))
  have hδ_U_sub : Metric.closedBall x₀ δ ⊆ U := by
    intro z hz
    apply hU_sub
    rw [Metric.mem_ball]
    have h1 : dist z x₀ ≤ δ := Metric.mem_closedBall.mp hz
    have h2 : δ ≤ δ_U / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith only [h1, h2, hδ_U]
  have happrox : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, |φ z p - φ x₀ p| ≤ ε₂ * ‖p‖ :=
    fun z hz p => happrox_phi z (Metric.closedBall_subset_closedBall (min_le_left _ _) hz) p
  have hlow : ∀ z ∈ Metric.closedBall x₀ δ, ∀ p : RN N, (m₀ / 2) * ‖p‖ ≤ φ z p := by
    intro z hz p
    have h1 := hm₀_lb p
    have h2 := (abs_le.mp (happrox z hz p)).1
    have h3 : ε₂ * ‖p‖ ≤ (m₀ / 4) * ‖p‖ :=
      mul_le_mul_of_nonneg_right hε₂_m₀ (norm_nonneg p)
    have h4 : 0 ≤ m₀ * ‖p‖ := mul_nonneg hm₀.le (norm_nonneg p)
    linarith only [h1, h2, h3, h4]
  have hdf_ball : ∀ z ∈ Metric.closedBall x₀ δ, ‖fderiv ℝ f z - L‖ ≤ ε₂ := by
    intro z hz
    have hdist : dist z x₀ < δ_f := by
      have h1 : dist z x₀ ≤ δ := Metric.mem_closedBall.mp hz
      have h2 : δ ≤ δ_f / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith only [h1, h2, hδ_f]
    have := hdf_sub hdist
    rw [dist_eq_norm] at this
    exact le_of_lt this
  have hmvt : ∀ z₁ ∈ Metric.closedBall x₀ δ, ∀ z₂ ∈ Metric.closedBall x₀ δ,
      |(f z₂ - f z₁) - L (z₂ - z₁)| ≤ ε₂ * ‖z₂ - z₁‖ :=
    fun z₁ hz₁ z₂ hz₂ => mvt_defining_fn hf hdf_ball hz₁ hz₂
  set A : ℝ := c / (1 + 2 * ε₂ * (1 + c) / m₀) with hA_def
  set B : ℝ := (c + ε₁ + ε₂ * W) / (1 - ε₂ * W) with hB_def
  have hdenomA : 0 < 1 + 2 * ε₂ * (1 + c) / m₀ := by positivity
  have hdenomB_pos : 0 < 1 - ε₂ * W := by linarith only [hε₂_W]
  have hAc : A ≤ c := by
    rw [hA_def, div_le_iff₀ hdenomA]
    have : 0 ≤ 2 * ε₂ * (1 + c) / m₀ := by positivity
    nlinarith only [hc_pos, this]
  have hcB : c ≤ B := by
    rw [hB_def, le_div_iff₀ hdenomB_pos]
    have : 0 ≤ ε₂ * W := by positivity
    nlinarith only [hc_pos, hε₁, this]
  have hBA_bound : (B - A) * (‖L‖ + ε₂) + c * ε₂ ≤ η :=
    aux_BA_bound hη (norm_nonneg L) hm₀ hc_pos hε₁_def hW hε₂_pos hε₂_W hε₂_1 hε₂_η
  set r : ℝ := min (δ / 2) (min (δ / (8 * W * (‖L‖ + 1))) (m₀ * δ / (8 * c * (‖L‖ + 1))))
  have hr : 0 < r := lt_min (half_pos hδ) (lt_min (by positivity) (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : RN N) hr] with h hh
  have hh_norm : ‖h‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hh
  set x : RN N := x₀ + h
  have hx_dist : ‖x - x₀‖ = ‖h‖ := by simp [x]
  have hx_half : ‖x - x₀‖ < δ / 2 := by
    rw [hx_dist]; exact lt_of_lt_of_le hh_norm (min_le_left _ _)
  have hx_ball : x ∈ Metric.closedBall x₀ δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hx_half, hδ]
  have hx₀_ball : x₀ ∈ Metric.closedBall x₀ δ := Metric.mem_closedBall_self hδ.le
  have hfx_approx : |f x - L h| ≤ ε₂ * ‖h‖ := by
    have h1 := hmvt x₀ hx₀_ball x hx_ball
    simpa [x, hf0] using h1
  have hfx_norm : |f x| ≤ (‖L‖ + ε₂) * ‖h‖ := by
    have hLh : |L h| ≤ ‖L‖ * ‖h‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm h
    have htri : |f x| ≤ |f x - L h| + |L h| := by
      calc |f x| = |(f x - L h) + L h| := by ring_nf
        _ ≤ |f x - L h| + |L h| := abs_add_le (f x - L h) (L h)
    linarith only [hfx_approx, hLh, htri]
  have hfx_small_W : |f x| * (2 * W) < δ / 4 := by
    have hr2 : r ≤ δ / (8 * W * (‖L‖ + 1)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : ‖h‖ < δ / (8 * W * (‖L‖ + 1)) := lt_of_lt_of_le hh_norm hr2
    have h2 : |f x| ≤ (‖L‖ + 1) * ‖h‖ := by
      calc |f x| ≤ (‖L‖ + ε₂) * ‖h‖ := hfx_norm
        _ ≤ (‖L‖ + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
    calc |f x| * (2 * W) ≤ (‖L‖ + 1) * ‖h‖ * (2 * W) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ < (‖L‖ + 1) * (δ / (8 * W * (‖L‖ + 1))) * (2 * W) := by
          have hpos : 0 < (‖L‖ + 1) * (2 * W) := by positivity
          nlinarith only [h1, hpos]
      _ = δ / 4 := by field_simp [hW.ne', (by positivity : (‖L‖ + 1) ≠ 0)]; ring
  have hfx_small_exit : c * |f x| ≤ (m₀ / 4) * δ := by
    have hr3 : r ≤ m₀ * δ / (8 * c * (‖L‖ + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : ‖h‖ < m₀ * δ / (8 * c * (‖L‖ + 1)) := lt_of_lt_of_le hh_norm hr3
    have h2 : |f x| ≤ (‖L‖ + 1) * ‖h‖ := by
      calc |f x| ≤ (‖L‖ + ε₂) * ‖h‖ := hfx_norm
        _ ≤ (‖L‖ + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
    calc c * |f x| ≤ c * ((‖L‖ + 1) * ‖h‖) := mul_le_mul_of_nonneg_left h2 hc_pos.le
      _ ≤ c * ((‖L‖ + 1) * (m₀ * δ / (8 * c * (‖L‖ + 1)))) := by
          have hpos : 0 < c * (‖L‖ + 1) := by positivity
          nlinarith only [h1, hpos]
      _ = (m₀ / 8) * δ := by field_simp [hc_pos.ne', (by positivity : (‖L‖ + 1) ≠ 0)]
      _ ≤ (m₀ / 4) * δ := by nlinarith only [mul_pos hm₀ hδ]
  have hd_fx : |signedFinslerDist φ E x - c * f x| ≤ (B - A) * |f x| := by
    by_cases hxE : x ∈ E
    · have hfx_le : f x ≤ 0 := hU_out x (hδ_U_sub hx_ball) hxE
      have habs_fx : |f x| = -f x := abs_of_nonpos hfx_le
      rw [signedFinslerDist_eq_of_mem hφ hxE]
      have hup := upper_bound_from_mem hφ hδ hc_pos hW hε₂_pos hε₂_W hW_ge hw_star hr_star
        hB_def hcB hδ_U_sub hU_out happrox hmvt hx_half hx_ball hfx_small_W hxE
      have hlo := lower_bound_from_mem hφ hδ hm₀ hc_pos hε₂_pos hA_def hAc hx₀ hδ_U_sub
        hU_in hU_out happrox hlow hmagic hmvt hx_half hx_ball hfx_small_exit hxE
      rw [habs_fx, abs_le]
      constructor <;> nlinarith only [hup, hlo, hAc, hcB, hfx_le]
    · have hfx_ge : 0 ≤ f x := by
        by_contra hlt
        exact hxE (hU_in x (hδ_U_sub hx_ball) (not_le.mp hlt))
      have habs_fx : |f x| = f x := abs_of_nonneg hfx_ge
      rw [signedFinslerDist_eq_of_not_mem hφ hxE]
      have hup := upper_bound_from_not_mem hφ hδ hc_pos hW hε₂_pos hε₂_W hW_ge hw_star hr_star
        hB_def hcB hδ_U_sub hU_in happrox hmvt hx_half hx_ball hfx_small_W hxE
      have hlo := lower_bound_from_not_mem hφ hδ hm₀ hc_pos hε₂_pos hA_def hAc hx₀ hδ_U_sub
        hU_in hU_out happrox hlow hmagic hmvt hx_half hx_ball hfx_small_exit hxE
      rw [habs_fx, abs_le]
      constructor <;> nlinarith only [hup, hlo, hAc, hcB, hfx_ge]
  rw [Real.norm_eq_abs, h0_val, sub_zero]
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  have htri : |signedFinslerDist φ E x - c * L h| ≤
      |signedFinslerDist φ E x - c * f x| + |c * f x - c * L h| := by
    calc |signedFinslerDist φ E x - c * L h|
        = |(signedFinslerDist φ E x - c * f x) + (c * f x - c * L h)| := by ring_nf
      _ ≤ |signedFinslerDist φ E x - c * f x| + |c * f x - c * L h| :=
          abs_add_le _ _
  have hcf : |c * f x - c * L h| ≤ c * ε₂ * ‖h‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc c * |f x - L h| ≤ c * (ε₂ * ‖h‖) := mul_le_mul_of_nonneg_left hfx_approx hc_pos.le
      _ = c * ε₂ * ‖h‖ := by ring
  have hBA_nn : 0 ≤ B - A := by linarith only [hAc, hcB]
  calc |signedFinslerDist φ E x - c * L h|
      ≤ (B - A) * |f x| + c * ε₂ * ‖h‖ := by linarith only [htri, hd_fx, hcf]
    _ ≤ (B - A) * ((‖L‖ + ε₂) * ‖h‖) + c * ε₂ * ‖h‖ := by gcongr
    _ = ((B - A) * (‖L‖ + ε₂) + c * ε₂) * ‖h‖ := by ring
    _ ≤ η * ‖h‖ := mul_le_mul_of_nonneg_right hBA_bound (norm_nonneg h)

end Mo418543

theorem OMA.solution : type_of% @OMA.S_mo_418543.main := by
  intro N φ E hφ hE x₀ hx₀
  exact Mo418543.differentiableAt_signedFinslerDist φ E hφ hE x₀ hx₀
