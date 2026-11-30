import OMAStatements.S_mo_496093

-- Problem: Convolution of L^p(G) and L^2(G) into L^2(G) implies compactness of an amenable group
-- Upstream: formal-conjectures statements/mo-496093.lean:0 (declaration OMA.S_mo_496093.main)
-- Credit: @ogaarden (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace MO496093

section Helpers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

lemma exists_compact_measure_ge (hnc : ¬ CompactSpace G) (M : ℝ) :
    ∃ K : Set G, IsCompact K ∧ ENNReal.ofReal M ≤ μ K := by
  rcases exists_compact_mem_nhds (1 : G) with ⟨U, hUcomp, hUnhds⟩
  rcases mem_nhds_iff.mp hUnhds with ⟨V, hVU, hVo, h1V⟩
  have hUpos : 0 < μ U := lt_of_lt_of_le (hVo.measure_pos μ ⟨1, h1V⟩) (measure_mono hVU)
  have hUtop : μ U ≠ ⊤ := hUcomp.measure_lt_top.ne
  have hstep : ∀ (n : ℕ) (g : Fin n → G),
      ∃ x : G, ∀ i : Fin n, Disjoint ((fun u => x * u) '' U) ((fun u => g i * u) '' U) := by
    intro n g
    let B : Set G := ⋃ i : Fin n, (fun w => g i * w) '' (U * U⁻¹)
    have hBcomp : IsCompact B := by
      refine isCompact_iUnion fun i => ?_
      exact (hUcomp.mul hUcomp.inv).image (continuous_const.mul continuous_id)
    have hBne : B ≠ Set.univ := by
      intro huniv
      apply hnc
      rw [← isCompact_univ_iff, ← huniv]
      exact hBcomp
    rcases Set.nonempty_compl.mpr hBne with ⟨x, hx⟩
    refine ⟨x, fun i => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
    dsimp only at hEq
    apply hx
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    refine ⟨u₂ * u₁⁻¹, Set.mul_mem_mul hu₂ (Set.inv_mem_inv.mpr hu₁), ?_⟩
    calc
      g i * (u₂ * u₁⁻¹) = (g i * u₂) * u₁⁻¹ := (mul_assoc _ _ _).symm
      _ = (x * u₁) * u₁⁻¹ := by rw [hEq]
      _ = x := mul_inv_cancel_right x u₁
  have hseq : ∀ m : ℕ, ∃ g : Fin m → G,
      Pairwise fun i j : Fin m => Disjoint ((fun u => g i * u) '' U) ((fun u => g j * u) '' U) := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ m ih =>
      rcases ih with ⟨g, hdisj⟩
      rcases hstep m g with ⟨x, hx⟩
      refine ⟨Fin.snoc g x, ?_⟩
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij; exact absurd rfl hij
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact hx j'
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hx i').symm
        · intro hij
          simp only [Fin.snoc_castSucc]
          exact hdisj (fun h => hij (by rw [h]))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ENNReal.ofReal M ≤ (m : ℝ≥0∞) * μ U := by
    rcases exists_nat_gt (M / μ.real U) with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hUrpos : 0 < μ.real U := ENNReal.toReal_pos hUpos.ne' hUtop
    have hMle : M ≤ (m : ℝ) * μ.real U := by
      have := (div_lt_iff₀ hUrpos).mp hm
      linarith
    calc
      ENNReal.ofReal M ≤ ENNReal.ofReal ((m : ℝ) * μ.real U) := ENNReal.ofReal_le_ofReal hMle
      _ = (m : ℝ≥0∞) * μ U := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
          Measure.real_def, ENNReal.ofReal_toReal hUtop]
  rcases hseq m with ⟨g, hdisj⟩
  let K : Set G := ⋃ i : Fin m, (fun u => g i * u) '' U
  have hKcomp : IsCompact K := isCompact_iUnion fun i =>
    hUcomp.image (continuous_const.mul continuous_id)
  have hmeas : ∀ i : Fin m, MeasurableSet ((fun u => g i * u) '' U) := fun i =>
    (hUcomp.image (continuous_const.mul continuous_id)).isClosed.measurableSet
  have hμK : μ K = (m : ℝ≥0∞) * μ U := by
    rw [measure_iUnion hdisj hmeas]
    have hterm : ∀ i : Fin m, μ ((fun u => g i * u) '' U) = μ U := by
      intro i
      have heq : (fun u => g i * u) '' U = (fun u => (g i)⁻¹ * u) ⁻¹' U := by
        ext z
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩
          simpa [inv_mul_cancel_left] using hu
        · intro hz
          exact ⟨(g i)⁻¹ * z, hz, mul_inv_cancel_left (g i) z⟩
      rw [heq, MeasureTheory.measure_preimage_mul μ (g i)⁻¹ U]
    simp_rw [hterm]
    simp [tsum_fintype]
  exact ⟨K, hKcomp, hμK ▸ hm⟩

set_option maxHeartbeats 800000 in
lemma eLpNorm_two_eq_of_cc (f : G → ℝ) (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  have hf_sq_cont : Continuous (fun x => f x ^ 2) := hf_cont.pow 2
  have hf_sq_cs : HasCompactSupport (fun x => f x ^ 2) :=
    hf_cs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hf_sq_int : Integrable (fun x => f x ^ 2) μ := hf_sq_cont.integrable_of_hasCompactSupport hf_sq_cs
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_sq_int (Eventually.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ← sq_abs (f x), ← Real.rpow_two,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  rw [hlint, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => sq_nonneg _) (by norm_num)]

lemma exists_cc_approx_l2 (hreg : μ.Regular) {f : G → ℝ} (hf : MemLp f 2 μ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : G → ℝ, HasCompactSupport g ∧ eLpNorm (f - g) 2 μ ≤ ε ∧ Continuous g ∧ MemLp g 2 μ := by
  have : μ.Regular := hreg
  suffices H : ∃ g : G → ℝ, eLpNorm (f - g) 2 μ ≤ ε ∧ Continuous g ∧ MemLp g 2 μ ∧ HasCompactSupport g by
    rcases H with ⟨g, h1, h2, h3, h4⟩
    exact ⟨g, h4, h1, h2, h3⟩
  apply hf.induction_dense ENNReal.ofNat_ne_top _ _ _ _ hε
  · intro c s hs hs_top η hη
    rcases exists_eLpNorm_indicator_le (μ := μ) (p := 2) ENNReal.ofNat_ne_top c hη with ⟨δ, hδ_pos, hδ⟩
    have hδ_half_ne : (δ : ℝ≥0∞) / 2 ≠ 0 := by
      have : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hδ_pos).ne' (by simp)
      exact this.ne'
    rcases hs.exists_isCompact_sdiff_lt hs_top.ne hδ_half_ne with ⟨K, hKs, hKcomp, hKlt⟩
    rcases hs.exists_isOpen_sdiff_lt hs_top.ne hδ_half_ne with ⟨U, hsU, hUopen, hUfin, hUlt⟩
    rcases exists_continuous_one_zero_of_isCompact hKcomp hUopen.isClosed_compl
        (disjoint_compl_right_iff_subset.mpr (hKs.trans hsU)) with ⟨g, hgK, hgU, hgcs, hgrange⟩
    let φ : G → ℝ := fun x => g x * c
    have hφ_cont : Continuous φ := g.continuous.mul continuous_const
    have hφ_cs : HasCompactSupport φ := hgcs.mul_right
    have hφ_mem : MemLp φ 2 μ := hφ_cont.memLp_of_hasCompactSupport hφ_cs
    have hbd : ∀ x : G, ‖s.indicator (fun _ => c) x - φ x‖ ≤ ‖(U \ K).indicator (fun _ => c) x‖ := by
      intro x
      by_cases hxK : x ∈ K
      · have hxs : x ∈ s := hKs hxK
        simp [φ, hxK, hxs, hgK hxK]
      · by_cases hxU : x ∈ U
        · have hxUK : x ∈ U \ K := ⟨hxU, hxK⟩
          rw [Set.indicator_of_mem hxUK]
          by_cases hxs : x ∈ s
          · rw [Set.indicator_of_mem hxs]
            dsimp only [φ]
            have h1 : c - g x * c = (1 - g x) * c := by ring
            rw [h1, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hgrange x).2)]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hgrange x).1])
          · rw [Set.indicator_of_notMem hxs, zero_sub, norm_neg]
            dsimp only [φ]
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hgrange x).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hgrange x).2
        · have hxs : x ∉ s := fun h => hxU (hsU h)
          have hgx : g x = 0 := hgU hxU
          simp [φ, hxs, hgx]
    have hμUK : μ (U \ K) ≤ δ := by
      have hsub : U \ K ⊆ (U \ s) ∪ (s \ K) := by
        intro x hx
        by_cases hxs : x ∈ s
        · exact Or.inr ⟨hxs, hx.2⟩
        · exact Or.inl ⟨hx.1, hxs⟩
      calc
        μ (U \ K) ≤ μ ((U \ s) ∪ (s \ K)) := measure_mono hsub
        _ ≤ μ (U \ s) + μ (s \ K) := measure_union_le _ _
        _ ≤ (δ : ℝ≥0∞) / 2 + (δ : ℝ≥0∞) / 2 := add_le_add hUlt.le hKlt.le
        _ = δ := ENNReal.add_halves _
    refine ⟨φ, ?_, hφ_cont, hφ_mem, hφ_cs⟩
    have hbd' : ∀ x : G, ‖(φ - s.indicator (fun _ => c)) x‖ ≤ ‖(U \ K).indicator (fun _ => c) x‖ := by
      intro x
      simpa only [Pi.sub_apply, norm_sub_rev] using hbd x
    exact (eLpNorm_mono hbd').trans (hδ (U \ K) hμUK)
  · rintro f₁ f₂ ⟨hf₁_cont, hf₁_mem, hf₁_cs⟩ ⟨hf₂_cont, hf₂_mem, hf₂_cs⟩
    exact ⟨hf₁_cont.add hf₂_cont, hf₁_mem.add hf₂_mem, hf₁_cs.add hf₂_cs⟩
  · rintro f₁ ⟨_, hf₁_mem, _⟩
    exact hf₁_mem.aestronglyMeasurable

lemma exists_cc_reiter (hreg : μ.Regular) (hamen : OMA.S_mo_496093.IsAmenable G μ)
    {K : Set G} (hK : IsCompact K) :
    ∃ φ : G → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      ENNReal.ofReal (7 / 8 : ℝ) ≤ eLpNorm φ 2 μ ∧
      eLpNorm φ 2 μ ≤ ENNReal.ofReal (9 / 8 : ℝ) ∧
      ∀ y ∈ K, eLpNorm (fun x => φ (y⁻¹ * x) - φ x) 2 μ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  rcases hamen K hK (1 / 4) (by norm_num) with ⟨ξ, hξ_mem, hξ_nn, hξ_norm, hξ_inv⟩
  rcases exists_cc_approx_l2 μ hreg hξ_mem (ε := ENNReal.ofReal (1 / 8))
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne' with
    ⟨φ₀, hφ₀_cs, hφ₀_dist, hφ₀_cont, _⟩
  let φ : G → ℝ := fun x => max 0 (φ₀ x)
  have hφ_cont : Continuous φ := continuous_const.max hφ₀_cont
  have hφ_cs : HasCompactSupport φ := hφ₀_cs.comp_left (by simp)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => le_max_left 0 (φ₀ x)
  have hφ_dist : eLpNorm (ξ - φ) 2 μ ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    have hmono : eLpNorm (ξ - φ) 2 μ ≤ eLpNorm (ξ - φ₀) 2 μ := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [hξ_nn] with x hx
      simp only [Pi.sub_apply, Real.norm_eq_abs, φ]
      rcases le_or_gt (φ₀ x) 0 with hle | hgt
      · rw [max_eq_left hle, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_right hgt.le]
    exact hmono.trans hφ₀_dist
  have hφ_dist' : eLpNorm (φ - ξ) 2 μ ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    have hneg : φ - ξ = -(ξ - φ) := by ext x; simp
    rw [hneg, eLpNorm_neg]
    exact hφ_dist
  have hφ_mem : MemLp φ 2 μ := hφ_cont.memLp_of_hasCompactSupport hφ_cs
  have hφ_le : eLpNorm φ 2 μ ≤ ENNReal.ofReal (9 / 8 : ℝ) := by
    have htri : eLpNorm φ 2 μ ≤ eLpNorm ξ 2 μ + eLpNorm (φ - ξ) 2 μ := by
      have heq : φ = ξ + (φ - ξ) := by ext x; simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le hξ_mem.aestronglyMeasurable
        (hφ_mem.sub hξ_mem).aestronglyMeasurable one_le_two
    calc
      eLpNorm φ 2 μ ≤ 1 + ENNReal.ofReal (1 / 8 : ℝ) := by
        rw [← hξ_norm]
        exact htri.trans (add_le_add le_rfl hφ_dist')
      _ = ENNReal.ofReal (9 / 8 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  have hφ_ge : ENNReal.ofReal (7 / 8 : ℝ) ≤ eLpNorm φ 2 μ := by
    have htri : eLpNorm ξ 2 μ ≤ eLpNorm φ 2 μ + eLpNorm (ξ - φ) 2 μ := by
      have heq : ξ = φ + (ξ - φ) := by ext x; simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le hφ_mem.aestronglyMeasurable
        (hξ_mem.sub hφ_mem).aestronglyMeasurable one_le_two
    rw [hξ_norm] at htri
    have h1 : ENNReal.ofReal (7 / 8 : ℝ) + ENNReal.ofReal (1 / 8 : ℝ) ≤
        eLpNorm φ 2 μ + ENNReal.ofReal (1 / 8 : ℝ) := by
      have hsum : ENNReal.ofReal (7 / 8 : ℝ) + ENNReal.ofReal (1 / 8 : ℝ) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [hsum]
      exact htri.trans (add_le_add le_rfl hφ_dist)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
  refine ⟨φ, hφ_cont, hφ_cs, hφ_nn, hφ_ge, hφ_le, ?_⟩
  intro y hy
  have hmp : MeasurePreserving (fun x : G => y⁻¹ * x) μ μ :=
    measurePreserving_mul_left μ y⁻¹
  have hshift_dist : eLpNorm (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    have hcomp : (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) = (φ - ξ) ∘ (fun x => y⁻¹ * x) := rfl
    rw [hcomp, eLpNorm_comp_measurePreserving (hφ_mem.sub hξ_mem).aestronglyMeasurable hmp]
    exact hφ_dist'
  have hsplit : (fun x => φ (y⁻¹ * x) - φ x) =
      (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) +
      ((fun x => ξ (y⁻¹ * x) - ξ x) + (ξ - φ)) := by
    ext x; simp [Pi.add_apply, Pi.sub_apply]
  have hm1 : AEStronglyMeasurable (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) μ :=
    ((hφ_mem.sub hξ_mem).aestronglyMeasurable).comp_measurePreserving hmp
  have hm2 : AEStronglyMeasurable (fun x => ξ (y⁻¹ * x) - ξ x) μ :=
    (hξ_mem.aestronglyMeasurable.comp_measurePreserving hmp).sub hξ_mem.aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (ξ - φ) μ := (hξ_mem.sub hφ_mem).aestronglyMeasurable
  rw [hsplit]
  have htri1 := eLpNorm_add_le hm1 (hm2.add hm3) one_le_two
  have htri2 := eLpNorm_add_le hm2 hm3 one_le_two
  calc
    eLpNorm ((fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) +
        ((fun x => ξ (y⁻¹ * x) - ξ x) + (ξ - φ))) 2 μ
      ≤ eLpNorm (fun x => φ (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ +
        (eLpNorm (fun x => ξ (y⁻¹ * x) - ξ x) 2 μ + eLpNorm (ξ - φ) 2 μ) :=
        htri1.trans (add_le_add le_rfl htri2)
    _ ≤ ENNReal.ofReal (1 / 8 : ℝ) + (ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 8 : ℝ)) :=
        add_le_add hshift_dist (add_le_add (hξ_inv y hy).le hφ_dist)
    _ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

set_option maxHeartbeats 800000 in
lemma right_translate_cc (φ : G → ℝ) (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) (h : G) :
    ∃ r : ℝ, 0 < r ∧
      let ψ := fun x => r * φ (x * h)
      Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      tsupport ψ ⊆ (fun x => x * h⁻¹) '' tsupport φ ∧
      eLpNorm ψ 2 μ = eLpNorm φ 2 μ ∧
      ∀ y : G, eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ =
        eLpNorm (fun x => φ (y⁻¹ * x) - φ x) 2 μ := by
  let R : G ≃ₜ G := Homeomorph.mulRight h
  let μ' : Measure G := μ.map R
  have hR_meas : Measurable R := R.continuous.measurable
  have hμ'_left : Measure.IsMulLeftInvariant μ' := by
    refine ⟨fun g => ?_⟩
    rw [Measure.map_map (continuous_const_mul g).measurable hR_meas]
    have hcomp : ((fun x => g * x) ∘ R) = R ∘ (fun x => g * x) := by
      ext x; simp [R, mul_assoc]
    rw [hcomp, ← Measure.map_map hR_meas (continuous_const_mul g).measurable,
      MeasureTheory.map_mul_left_eq_self μ g]
  have hμ'_fin : IsFiniteMeasureOnCompacts μ' := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply hR_meas hK.isClosed.measurableSet]
    have hpre : R ⁻¹' K = R.symm '' K := by
      ext x
      constructor
      · intro hx; exact ⟨R x, hx, R.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [hpre]
    exact (hK.image R.symm.continuous).measure_lt_top
  have hμ'_open : Measure.IsOpenPosMeasure μ' := by
    refine ⟨fun U hU hUne => ?_⟩
    rw [Measure.map_apply hR_meas hU.measurableSet]
    exact (hU.preimage R.continuous).measure_ne_zero μ
      (by rcases hUne with ⟨x, hx⟩; exact ⟨R.symm x, by simpa using hx⟩)
  have hμ'_haar : μ'.IsHaarMeasure := {}
  have hc_pos : 0 < Measure.haarScalarFactor μ' μ :=
    Measure.haarScalarFactor_pos_of_isHaarMeasure μ' μ
  have hint_eq : ∀ F : G → ℝ, Continuous F → HasCompactSupport F →
      ∫ x, F (x * h) ∂μ = (Measure.haarScalarFactor μ' μ : ℝ) * ∫ x, F x ∂μ := by
    intro F hF_cont hF_cs
    have hmap : ∫ x, F (x * h) ∂μ = ∫ x, F x ∂μ' := by
      symm
      exact integral_map hR_meas.aemeasurable hF_cont.aestronglyMeasurable
    rw [hmap, Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ' μ hF_cont hF_cs,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  obtain ⟨c, hc_rpos, hint_eq'⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ F : G → ℝ, Continuous F → HasCompactSupport F →
        ∫ x, F (x * h) ∂μ = c * ∫ x, F x ∂μ :=
    ⟨(Measure.haarScalarFactor μ' μ : ℝ), NNReal.coe_pos.mpr hc_pos, hint_eq⟩
  let r : ℝ := (Real.sqrt c)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hc_rpos)
  have hrc : r ^ 2 * c = 1 := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hc_rpos.le, inv_mul_cancel₀ hc_rpos.ne']
  have hnorm_scale : ∀ F : G → ℝ, Continuous F → HasCompactSupport F →
      eLpNorm (fun x => r * F (x * h)) 2 μ = eLpNorm F 2 μ := by
    intro F hF_cont hF_cs
    have hG_cont : Continuous (fun x => r * F (x * h)) :=
      continuous_const.mul (hF_cont.comp R.continuous)
    have hG_cs : HasCompactSupport (fun x => r * F (x * h)) :=
      (hF_cs.comp_homeomorph R).mul_left
    rw [eLpNorm_two_eq_of_cc μ _ hG_cont hG_cs, eLpNorm_two_eq_of_cc μ _ hF_cont hF_cs]
    congr 2
    have hsq : ∫ x, (r * F (x * h)) ^ 2 ∂μ = r ^ 2 * ∫ x, F (x * h) ^ 2 ∂μ := by
      simp_rw [mul_pow]
      exact integral_const_mul (r ^ 2) (fun x => F (x * h) ^ 2)
    have h1 : ∫ x, F (x * h) ^ 2 ∂μ = c * ∫ x, F x ^ 2 ∂μ :=
      hint_eq' (fun x => F x ^ 2) (hF_cont.pow 2)
        (hF_cs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
    rw [hsq, h1, ← mul_assoc, hrc, one_mul]
  refine ⟨r, hr_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (hφ_cont.comp R.continuous)
  · exact (hφ_cs.comp_homeomorph R).mul_left
  · intro x; exact mul_nonneg hr_pos.le (hφ_nn (x * h))
  · have hsub1 : tsupport (fun x => r * φ (x * h)) ⊆ tsupport (fun x => φ (R x)) :=
      tsupport_mul_subset_right
    have hsub2 : tsupport (fun x => φ (R x)) = R ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ R
    refine hsub1.trans ?_
    rw [hsub2]
    intro x hx
    exact ⟨x * h, hx, by simp⟩
  · exact hnorm_scale φ hφ_cont hφ_cs
  · intro y
    let F : G → ℝ := fun x => φ (y⁻¹ * x) - φ x
    have hF_cont : Continuous F :=
      (hφ_cont.comp (continuous_const_mul y⁻¹)).sub hφ_cont
    have hF_cs : HasCompactSupport F :=
      (hφ_cs.comp_homeomorph (Homeomorph.mulLeft y⁻¹)).sub hφ_cs
    have hdiff_eq : (fun x => r * φ (y⁻¹ * x * h) - r * φ (x * h)) =
        fun x => r * F (x * h) := by
      ext x; simp [F, mul_assoc, mul_sub]
    rw [hdiff_eq]
    exact hnorm_scale F hF_cont hF_cs

lemma cc_left_uniform_cont (ψ : G → ℝ) (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ y z : G, z⁻¹ * y ∈ V → ∀ x : G, |ψ (y⁻¹ * x) - ψ (z⁻¹ * x)| ≤ δ := by
  let S : Set G := tsupport ψ
  have hScomp : IsCompact S := hψ_cs
  have hloc : ∀ s ∈ S, ∃ V W : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ IsOpen W ∧ s ∈ W ∧
      ∀ u ∈ V, ∀ t ∈ W, |ψ (u⁻¹ * t) - ψ t| < δ := by
    intro s _
    have hcont : Continuous (fun p : G × G => |ψ (p.1⁻¹ * p.2) - ψ p.2|) :=
      ((hψ_cont.comp (continuous_fst.inv.mul continuous_snd)).sub
        (hψ_cont.comp continuous_snd)).abs
    have hval : |ψ ((1 : G)⁻¹ * s) - ψ s| < δ := by
      simpa using hδ
    have hnhds : (fun p : G × G => |ψ (p.1⁻¹ * p.2) - ψ p.2|) ⁻¹' Iio δ ∈ 𝓝 ((1 : G), s) :=
      hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hval)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨A, hA, B, hB, hAB⟩
    rcases mem_nhds_iff.mp hA with ⟨V, hVA, hVo, h1V⟩
    rcases mem_nhds_iff.mp hB with ⟨W, hWB, hWo, hsW⟩
    exact ⟨V, W, hVo, h1V, hWo, hsW, fun u hu t ht => hAB (Set.mk_mem_prod (hVA hu) (hWB ht))⟩
  choose Vfun Wfun hVo h1V hWo hsW hbound using hloc
  have hcov : S ⊆ ⋃ s : S, Wfun s.val s.prop := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hsW s hs⟩
  rcases hScomp.elim_finite_subcover (fun s : S => Wfun s.val s.prop)
      (fun s => hWo s.val s.prop) hcov with ⟨t, ht⟩
  let V₀ : Set G := ⋂ s ∈ t, Vfun s.val s.prop
  have hV₀_open : IsOpen V₀ := isOpen_biInter_finset fun s _ => hVo s.val s.prop
  have h1V₀ : (1 : G) ∈ V₀ := Set.mem_iInter₂.mpr fun s _ => h1V s.val s.prop
  let V : Set G := V₀ ∩ V₀⁻¹
  have hV_open : IsOpen V := hV₀_open.inter hV₀_open.inv
  have h1V_mem : (1 : G) ∈ V := ⟨h1V₀, by simpa using h1V₀⟩
  refine ⟨V, hV_open, h1V_mem, ?_⟩
  intro y z hyz x
  let u : G := z⁻¹ * y
  let w : G := z⁻¹ * x
  have hu : u ∈ V := hyz
  have hrew : y⁻¹ * x = u⁻¹ * w := by
    dsimp only [u, w]
    group
  rw [hrew]
  by_cases hw : w ∈ S
  · rcases Set.mem_iUnion₂.mp (ht hw) with ⟨s, hs, hws⟩
    have huV : u ∈ Vfun s.val s.prop := Set.mem_iInter₂.mp hu.1 s hs
    exact (hbound s.val s.prop u huV w hws).le
  · by_cases huw : u⁻¹ * w ∈ S
    · rcases Set.mem_iUnion₂.mp (ht huw) with ⟨s, hs, huws⟩
      have huinvV : u⁻¹ ∈ Vfun s.val s.prop := Set.mem_iInter₂.mp hu.2 s hs
      have hbd := hbound s.val s.prop u⁻¹ huinvV (u⁻¹ * w) huws
      have hsimp : (u⁻¹)⁻¹ * (u⁻¹ * w) = w := by group
      rw [hsimp, abs_sub_comm] at hbd
      exact hbd.le
    · have h1 : ψ w = 0 := image_eq_zero_of_notMem_tsupport hw
      have h2 : ψ (u⁻¹ * w) = 0 := image_eq_zero_of_notMem_tsupport huw
      rw [h1, h2, sub_self, abs_zero]
      exact hδ.le

lemma conv_lower_bound_cc {K : Set G} (hK : IsCompact K)
    (ψ : G → ℝ) (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_ge : ENNReal.ofReal (7 / 8 : ℝ) ≤ eLpNorm ψ 2 μ)
    (hψ_inv : ∀ y ∈ K, eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ ≤ ENNReal.ofReal (1 / 2 : ℝ)) :
    ENNReal.ofReal ((1 / 4 : ℝ) * μ.real K) ≤
      eLpNorm (fun x => ∫ y in K, ψ (y⁻¹ * x) ∂μ) 2 μ := by
  classical
  by_cases hK0 : μ K = 0
  · have hreal : μ.real K = 0 := by simp [Measure.real_def, hK0]
    simp [hreal]
  have hKtop : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hKrpos : 0 < μ.real K := ENNReal.toReal_pos hK0 hKtop
  let T : Set G := K * tsupport ψ
  have hTcomp : IsCompact T := hK.mul hψ_cs
  have hTtop : μ T ≠ ⊤ := hTcomp.measure_lt_top.ne
  let δ : ℝ := 1 / (8 * (Real.sqrt (μ.real T) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_bound : δ * Real.sqrt (μ.real T) ≤ 1 / 8 := by
    dsimp only [δ]
    have hden : 0 < Real.sqrt (μ.real T) + 1 := by positivity
    have hle : Real.sqrt (μ.real T) ≤ Real.sqrt (μ.real T) + 1 := by linarith
    have hdiv : Real.sqrt (μ.real T) / (Real.sqrt (μ.real T) + 1) ≤ 1 :=
      (div_le_one hden).mpr hle
    have hrew : 1 / (8 * (Real.sqrt (μ.real T) + 1)) * Real.sqrt (μ.real T) =
        (1 / 8 : ℝ) * (Real.sqrt (μ.real T) / (Real.sqrt (μ.real T) + 1)) := by
      field_simp
    rw [hrew]
    linarith
  rcases cc_left_uniform_cont ψ hψ_cont hψ_cs hδ_pos with ⟨V, hVopen, h1V, hVunif⟩
  have hcov : K ⊆ ⋃ a : K, (fun v => a.val * v) '' V := fun a ha =>
    Set.mem_iUnion.mpr ⟨⟨a, ha⟩, ⟨1, h1V, mul_one a⟩⟩
  have hopen_shift : ∀ a : K, IsOpen ((fun v => a.val * v) '' V) := fun a => by
    have heq : (fun v => a.val * v) '' V = (fun v => a.val⁻¹ * v) ⁻¹' V := by
      ext z; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hz; exact ⟨a.val⁻¹ * z, hz, mul_inv_cancel_left a.val z⟩
    rw [heq]
    exact hVopen.preimage (continuous_const_mul a.val⁻¹)
  rcases hK.elim_finite_subcover (fun a : K => (fun v => a.val * v) '' V) hopen_shift hcov with
    ⟨s, hs⟩
  let r := s.card
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let a : Fin r → G := fun j => (e j).val.val
  have haK : ∀ j : Fin r, a j ∈ K := fun j => (e j).val.prop
  let U : Fin r → Set G := fun j => (fun v => a j * v) '' V
  have hUopen : ∀ j : Fin r, IsOpen (U j) := fun j => hopen_shift (e j).val
  have hKcov : K ⊆ ⋃ j : Fin r, U j := by
    intro y hy
    rcases Set.mem_iUnion₂.mp (hs hy) with ⟨b, hbs, hyb⟩
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨b, hbs⟩, by simpa [U, a] using hyb⟩
  let E : Fin r → Set G := fun j => (K ∩ U j) \ ⋃ (i : Fin r) (_ : i < j), U i
  have hEmeas : ∀ j : Fin r, MeasurableSet (E j) := fun j =>
    (hK.isClosed.measurableSet.inter (hUopen j).measurableSet).diff
      (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (hUopen i).measurableSet)
  have hEdisj : Pairwise fun i j : Fin r => Disjoint (E i) (E j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_left]
    intro y hyi hyj
    exact hyj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hyi.1.2⟩)
  have hEunion : (⋃ j : Fin r, E j) = K := by
    ext y
    constructor
    · rintro hy
      rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
      exact hj.1.1
    · intro hy
      have hex : ∃ j : Fin r, y ∈ U j := Set.mem_iUnion.mp (hKcov hy)
      have hne : (Finset.univ.filter fun j : Fin r => y ∈ U j).Nonempty := by
        rcases hex with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ : Fin r := (Finset.univ.filter fun j : Fin r => y ∈ U j).min' hne
      have hj₀_mem : y ∈ U j₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      refine Set.mem_iUnion.mpr ⟨j₀, ⟨hy, hj₀_mem⟩, ?_⟩
      intro hprev
      rcases Set.mem_iUnion₂.mp hprev with ⟨i, hij, hyi⟩
      have hle : j₀ ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩)
      exact not_lt_of_ge hle hij
  have hEsub : ∀ j : Fin r, E j ⊆ K := fun j y hy => hy.1.1
  have hEfin : ∀ j : Fin r, μ (E j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hKtop (measure_mono (hEsub j))
  have hEsum : ∑ j : Fin r, μ.real (E j) = μ.real K := by
    have hμeq : μ K = ∑ j : Fin r, μ (E j) := by
      rw [← hEunion, measure_iUnion hEdisj hEmeas, tsum_fintype]
    rw [Measure.real_def, hμeq, ENNReal.toReal_sum (fun j _ => hEfin j)]
    rfl
  let H : G → ℝ := fun x => ∫ y in K, ψ (y⁻¹ * x) ∂μ
  let A : G → ℝ := fun x => ∑ j : Fin r, μ.real (E j) * ψ ((a j)⁻¹ * x)
  have hHA_bound : ∀ x : G, ‖H x - A x‖ ≤ (δ * μ.real K) * T.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hxT : x ∈ T
    · rw [Set.indicator_of_mem hxT, mul_one, Real.norm_eq_abs]
      have hHint : ∀ j : Fin r, IntegrableOn (fun y => ψ (y⁻¹ * x)) (E j) μ := by
        intro j
        have hc : Continuous (fun y : G => ψ (y⁻¹ * x)) :=
          hψ_cont.comp (continuous_inv.mul continuous_const)
        exact (hc.continuousOn.integrableOn_compact hK).mono_set (hEsub j)
      have hHsum : H x = ∑ j : Fin r, ∫ y in E j, ψ (y⁻¹ * x) ∂μ := by
        dsimp only [H]
        rw [← hEunion, integral_iUnion_fintype hEmeas hEdisj hHint]
      have hAsum : A x = ∑ j : Fin r, ∫ _ in E j, ψ ((a j)⁻¹ * x) ∂μ := by
        dsimp only [A]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [setIntegral_const, smul_eq_mul]
      rw [hHsum, hAsum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin r,
          |(∫ y in E j, ψ (y⁻¹ * x) ∂μ) - (∫ _ in E j, ψ ((a j)⁻¹ * x) ∂μ)| ≤
            δ * μ.real (E j) := by
        intro j
        have hc_int : IntegrableOn (fun _ : G => ψ ((a j)⁻¹ * x)) (E j) μ :=
          integrableOn_const (hEfin j)
        rw [← integral_sub (hHint j) hc_int]
        have hpt : ∀ y ∈ E j, |ψ (y⁻¹ * x) - ψ ((a j)⁻¹ * x)| ≤ δ := by
          intro y hy
          rcases hy.1.2 with ⟨v, hv, hvy⟩
          have hmem : (a j)⁻¹ * y ∈ V := by
            rw [← hvy, inv_mul_cancel_left]
            exact hv
          exact hVunif y (a j) hmem x
        calc
          |∫ y in E j, (ψ (y⁻¹ * x) - ψ ((a j)⁻¹ * x)) ∂μ|
            ≤ ∫ y in E j, |ψ (y⁻¹ * x) - ψ ((a j)⁻¹ * x)| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _ in E j, δ ∂μ :=
            setIntegral_mono_on ((hHint j).sub hc_int).abs (integrableOn_const (hEfin j))
              (hEmeas j) hpt
          _ = δ * μ.real (E j) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc
        |∑ j : Fin r, ((∫ y in E j, ψ (y⁻¹ * x) ∂μ) - (∫ _ in E j, ψ ((a j)⁻¹ * x) ∂μ))|
          ≤ ∑ j : Fin r, |(∫ y in E j, ψ (y⁻¹ * x) ∂μ) - (∫ _ in E j, ψ ((a j)⁻¹ * x) ∂μ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin r, δ * μ.real (E j) := Finset.sum_le_sum fun j _ => hterm j
        _ = δ * ∑ j : Fin r, μ.real (E j) := (Finset.mul_sum _ _ _).symm
        _ = δ * μ.real K := by rw [hEsum]
    · rw [Set.indicator_of_notMem hxT, mul_zero]
      have hzero : ∀ y ∈ K, ψ (y⁻¹ * x) = 0 := by
        intro y hy
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        apply hxT
        exact ⟨y, hy, y⁻¹ * x, hmem, mul_inv_cancel_left y x⟩
      have hH0 : H x = 0 := setIntegral_eq_zero_of_forall_eq_zero hzero
      have hA0 : A x = 0 := Finset.sum_eq_zero fun j _ => by
        rw [hzero (a j) (haK j), mul_zero]
      rw [hH0, hA0, sub_self, norm_zero]
  have hHA_eLp : eLpNorm (H - A) 2 μ ≤ ENNReal.ofReal ((1 / 8 : ℝ) * μ.real K) := by
    have hmono : eLpNorm (H - A) 2 μ ≤
        eLpNorm (fun x => (δ * μ.real K) * T.indicator (fun _ => (1 : ℝ)) x) 2 μ :=
      eLpNorm_mono_real hHA_bound
    have hind : eLpNorm (fun x => (δ * μ.real K) * T.indicator (fun _ => (1 : ℝ)) x) 2 μ =
        ENNReal.ofReal (δ * μ.real K) * (μ T) ^ (1 / (2 : ℝ)) := by
      have heq : (fun x => (δ * μ.real K) * T.indicator (fun _ => (1 : ℝ)) x) =
          T.indicator (fun _ => δ * μ.real K) := by
        ext x; by_cases hx : x ∈ T <;> simp [hx]
      rw [heq, eLpNorm_indicator_const hTcomp.isClosed.measurableSet two_ne_zero ENNReal.ofNat_ne_top]
      simp [Real.enorm_eq_ofReal (mul_nonneg hδ_pos.le hKrpos.le)]
    rw [hind] at hmono
    have hTsqrt : (μ T) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (Real.sqrt (μ.real T)) := by
      rw [Real.sqrt_eq_rpow, Measure.real_def,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hTtop]
    rw [hTsqrt, ← ENNReal.ofReal_mul (mul_nonneg hδ_pos.le hKrpos.le)] at hmono
    refine hmono.trans (ENNReal.ofReal_le_ofReal ?_)
    have : (δ * μ.real K) * Real.sqrt (μ.real T) = (δ * Real.sqrt (μ.real T)) * μ.real K := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hδ_bound hKrpos.le
  have hA_diff : eLpNorm (A - (fun x => μ.real K * ψ x)) 2 μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * μ.real K) := by
    have hrew : A - (fun x => μ.real K * ψ x) =
        ∑ j : Fin r, (fun x => μ.real (E j) * (ψ ((a j)⁻¹ * x) - ψ x)) := by
      ext x
      simp only [Pi.sub_apply, A, Finset.sum_apply, ← hEsum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, mul_sub]
    rw [hrew]
    have hmeas_term : ∀ j : Fin r,
        AEStronglyMeasurable (fun x => μ.real (E j) * (ψ ((a j)⁻¹ * x) - ψ x)) μ := fun j =>
      (continuous_const.mul ((hψ_cont.comp (continuous_const_mul (a j)⁻¹)).sub hψ_cont)).aestronglyMeasurable
    calc
      eLpNorm (∑ j : Fin r, fun x => μ.real (E j) * (ψ ((a j)⁻¹ * x) - ψ x)) 2 μ
        ≤ ∑ j : Fin r, eLpNorm (fun x => μ.real (E j) * (ψ ((a j)⁻¹ * x) - ψ x)) 2 μ :=
        eLpNorm_sum_le (fun j _ => hmeas_term j) one_le_two
      _ ≤ ∑ j : Fin r, ENNReal.ofReal (μ.real (E j)) * ENNReal.ofReal (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hsmul : (fun x => μ.real (E j) * (ψ ((a j)⁻¹ * x) - ψ x)) =
            μ.real (E j) • (fun x => ψ ((a j)⁻¹ * x) - ψ x) := rfl
        rw [hsmul, eLpNorm_const_smul, Real.enorm_eq_ofReal measureReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hψ_inv (a j) (haK j)) zero_le
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * μ.real K) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => measureReal_nonneg),
          hEsum, ← ENNReal.ofReal_mul hKrpos.le, mul_comm]
  have hH_meas : AEStronglyMeasurable H μ := by
    have hH_cont : Continuous H := by
      rw [continuous_iff_continuousAt]
      intro x₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let δ' := ε / (2 * (μ.real K + 1))
      have hδ'_pos : 0 < δ' := by positivity
      have hloc : ∀ y ∈ K, ∃ U W : Set G, IsOpen U ∧ y ∈ U ∧ IsOpen W ∧ x₀ ∈ W ∧
          ∀ y' ∈ U, ∀ x ∈ W, |ψ (y'⁻¹ * x) - ψ (y'⁻¹ * x₀)| < δ' := by
        intro y _
        have hc : Continuous (fun p : G × G => |ψ (p.1⁻¹ * p.2) - ψ (p.1⁻¹ * x₀)|) :=
          ((hψ_cont.comp (continuous_fst.inv.mul continuous_snd)).sub
            (hψ_cont.comp (continuous_fst.inv.mul continuous_const))).abs
        have hv : |ψ (y⁻¹ * x₀) - ψ (y⁻¹ * x₀)| < δ' := by simpa using hδ'_pos
        have hnhds : (fun p : G × G => |ψ (p.1⁻¹ * p.2) - ψ (p.1⁻¹ * x₀)|) ⁻¹' Iio δ' ∈ 𝓝 (y, x₀) :=
          hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hv)
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
        rcases hnhds with ⟨A, hA, B, hB, hAB⟩
        rcases mem_nhds_iff.mp hA with ⟨U, hUA, hUo, hyU⟩
        rcases mem_nhds_iff.mp hB with ⟨W, hWB, hWo, hxW⟩
        exact ⟨U, W, hUo, hyU, hWo, hxW, fun y' hy' x hx => hAB (Set.mk_mem_prod (hUA hy') (hWB hx))⟩
      choose Uf Wf hUo hyU hWo hxW hbd using hloc
      have hcov' : K ⊆ ⋃ y : K, Uf y.val y.prop := fun y hy =>
        Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyU y hy⟩
      rcases hK.elim_finite_subcover (fun y : K => Uf y.val y.prop) (fun y => hUo y.val y.prop) hcov' with
        ⟨t', ht'⟩
      let W : Set G := ⋂ y ∈ t', Wf y.val y.prop
      have hWo_all : IsOpen W := isOpen_biInter_finset fun y _ => hWo y.val y.prop
      have hxW_all : x₀ ∈ W := Set.mem_iInter₂.mpr fun y _ => hxW y.val y.prop
      have hW_mem : W ∈ 𝓝 x₀ := hWo_all.mem_nhds hxW_all
      filter_upwards [hW_mem] with x hx
      rw [Real.dist_eq]
      have hIntx : IntegrableOn (fun y => ψ (y⁻¹ * x)) K μ :=
        (hψ_cont.comp (continuous_inv.mul continuous_const)).continuousOn.integrableOn_compact hK
      have hInt0 : IntegrableOn (fun y => ψ (y⁻¹ * x₀)) K μ :=
        (hψ_cont.comp (continuous_inv.mul continuous_const)).continuousOn.integrableOn_compact hK
      dsimp only [H]
      rw [← integral_sub hIntx hInt0]
      have hpt : ∀ y ∈ K, |ψ (y⁻¹ * x) - ψ (y⁻¹ * x₀)| ≤ δ' := by
        intro y hy
        rcases Set.mem_iUnion₂.mp (ht' hy) with ⟨y₀, hy₀t, hyU₀⟩
        exact (hbd y₀.val y₀.prop y hyU₀ x (Set.mem_iInter₂.mp hx y₀ hy₀t)).le
      calc
        |∫ y in K, (ψ (y⁻¹ * x) - ψ (y⁻¹ * x₀)) ∂μ|
          ≤ ∫ y in K, |ψ (y⁻¹ * x) - ψ (y⁻¹ * x₀)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ in K, δ' ∂μ :=
          setIntegral_mono_on (hIntx.sub hInt0).abs (integrableOn_const hKtop) hK.isClosed.measurableSet hpt
        _ = δ' * μ.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ < ε := by
          dsimp only [δ']
          have hden : 0 < 2 * (μ.real K + 1) := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          nlinarith
    exact hH_cont.aestronglyMeasurable
  have hA_meas : AEStronglyMeasurable A μ :=
    (continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (hψ_cont.comp (continuous_const_mul (a j)⁻¹))).aestronglyMeasurable
  have hψK_meas : AEStronglyMeasurable (fun x => μ.real K * ψ x) μ :=
    (continuous_const.mul hψ_cont).aestronglyMeasurable
  have htri : eLpNorm (fun x => μ.real K * ψ x) 2 μ ≤
      eLpNorm H 2 μ + (eLpNorm (H - A) 2 μ + eLpNorm (A - fun x => μ.real K * ψ x) 2 μ) := by
    have heq : (fun x => μ.real K * ψ x) = H + ((A - H) + ((fun x => μ.real K * ψ x) - A)) := by
      ext x; simp [Pi.add_apply, Pi.sub_apply]
    conv_lhs => rw [heq]
    have h1 := eLpNorm_add_le hH_meas ((hA_meas.sub hH_meas).add (hψK_meas.sub hA_meas)) one_le_two
    have h2 := eLpNorm_add_le (hA_meas.sub hH_meas) (hψK_meas.sub hA_meas) one_le_two
    have hneg1 : eLpNorm (A - H) 2 μ = eLpNorm (H - A) 2 μ := by
      have : A - H = -(H - A) := by ext x; simp
      rw [this, eLpNorm_neg]
    have hneg2 : eLpNorm ((fun x => μ.real K * ψ x) - A) 2 μ =
        eLpNorm (A - fun x => μ.real K * ψ x) 2 μ := by
      have : (fun x => μ.real K * ψ x) - A = -(A - fun x => μ.real K * ψ x) := by ext x; simp
      rw [this, eLpNorm_neg]
    rw [hneg1, hneg2] at h2
    exact h1.trans (add_le_add le_rfl h2)
  have hLHS : ENNReal.ofReal ((7 / 8 : ℝ) * μ.real K) ≤ eLpNorm (fun x => μ.real K * ψ x) 2 μ := by
    have hsmul : (fun x => μ.real K * ψ x) = μ.real K • ψ := rfl
    rw [hsmul, eLpNorm_const_smul, Real.enorm_eq_ofReal hKrpos.le]
    calc
      ENNReal.ofReal ((7 / 8 : ℝ) * μ.real K) = ENNReal.ofReal (μ.real K) * ENNReal.ofReal (7 / 8 : ℝ) := by
        rw [mul_comm, ENNReal.ofReal_mul hKrpos.le]
      _ ≤ ENNReal.ofReal (μ.real K) * eLpNorm ψ 2 μ := mul_le_mul_of_nonneg_left hψ_ge zero_le
  have hcomb : ENNReal.ofReal ((1 / 4 : ℝ) * μ.real K) + ENNReal.ofReal ((5 / 8 : ℝ) * μ.real K) ≤
      eLpNorm H 2 μ + ENNReal.ofReal ((5 / 8 : ℝ) * μ.real K) := by
    have hsum1 : ENNReal.ofReal ((1 / 4 : ℝ) * μ.real K) + ENNReal.ofReal ((5 / 8 : ℝ) * μ.real K) =
        ENNReal.ofReal ((7 / 8 : ℝ) * μ.real K) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hsum2 : ENNReal.ofReal ((1 / 8 : ℝ) * μ.real K) + ENNReal.ofReal ((1 / 2 : ℝ) * μ.real K) =
        ENNReal.ofReal ((5 / 8 : ℝ) * μ.real K) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [hsum1, ← hsum2]
    exact hLHS.trans (htri.trans (add_le_add le_rfl (add_le_add hHA_eLp hA_diff)))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb

set_option maxHeartbeats 800000 in
lemma eLpNorm_tsum_le_of_nonneg {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞)
    (a : ℕ → G → ℝ) (hnn : ∀ n x, 0 ≤ a n x) (hmeas : ∀ n, Measurable (a n))
    (hsumm : ∀ x, Summable (fun n => a n x)) :
    eLpNorm (fun x => ∑' n, a n x) q μ ≤ ∑' n, eLpNorm (a n) q μ := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  let S : ℕ → G → ℝ := fun N x => ∑ k ∈ Finset.range N, a k x
  have hS_meas : ∀ N, Measurable (S N) := fun N =>
    Finset.measurable_sum (Finset.range N) fun k _ => hmeas k
  have hS_nn : ∀ N x, 0 ≤ S N x := fun N x =>
    Finset.sum_nonneg fun k _ => hnn k x
  have hS_mono : ∀ x, Monotone (fun N => ‖S N x‖ₑ ^ q.toReal) := by
    intro x m n hmn
    refine ENNReal.rpow_le_rpow ?_ hqr_pos.le
    rw [Real.enorm_eq_ofReal (hS_nn m x), Real.enorm_eq_ofReal (hS_nn n x)]
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hmn) fun k _ _ => hnn k x)
  have hS_sup : ∀ x, ‖∑' n, a n x‖ₑ ^ q.toReal = ⨆ N : ℕ, ‖S N x‖ₑ ^ q.toReal := by
    intro x
    have htend : Tendsto (fun N => S N x) atTop (𝓝 (∑' n, a n x)) :=
      (hsumm x).hasSum.tendsto_sum_nat
    have htend_e : Tendsto (fun N => ‖S N x‖ₑ ^ q.toReal) atTop
        (𝓝 (‖∑' n, a n x‖ₑ ^ q.toReal)) := by
      have hc : Continuous (fun r : ℝ => ‖r‖ₑ ^ q.toReal) :=
        ENNReal.continuous_rpow_const.comp continuous_enorm
      exact (hc.tendsto _).comp htend
    exact tendsto_nhds_unique htend_e (tendsto_atTop_iSup (hS_mono x))
  let B : ℝ≥0∞ := ∑' n, eLpNorm (a n) q μ
  have hbound : ∀ N : ℕ, ∫⁻ x, ‖S N x‖ₑ ^ q.toReal ∂μ ≤ B ^ q.toReal := by
    intro N
    have h1 : eLpNorm (S N) q μ ≤ B := by
      have hSeq : S N = ∑ k ∈ Finset.range N, a k := by
        ext x; simp [S]
      calc
        eLpNorm (S N) q μ
          = eLpNorm (∑ k ∈ Finset.range N, a k) q μ := by rw [hSeq]
        _ ≤ ∑ k ∈ Finset.range N, eLpNorm (a k) q μ :=
          eLpNorm_sum_le (fun k _ => (hmeas k).aestronglyMeasurable) hq1
        _ ≤ B := ENNReal.sum_le_tsum (Finset.range N)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop] at h1
    let I : ℝ≥0∞ := ∫⁻ x, ‖S N x‖ₑ ^ q.toReal ∂μ
    have h1' : I ^ (1 / q.toReal) ≤ B := h1
    have h2 : (I ^ (1 / q.toReal)) ^ q.toReal ≤ B ^ q.toReal :=
      ENNReal.rpow_le_rpow h1' hqr_pos.le
    have hcancel : (I ^ (1 / q.toReal)) ^ q.toReal = I := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hqr_pos.ne', ENNReal.rpow_one]
    change I ≤ B ^ q.toReal
    rw [← hcancel]
    exact h2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop]
  have hlint : ∫⁻ x, ‖∑' n, a n x‖ₑ ^ q.toReal ∂μ = ⨆ N : ℕ, ∫⁻ x, ‖S N x‖ₑ ^ q.toReal ∂μ := by
    simp_rw [hS_sup]
    exact lintegral_iSup (fun N => ((hS_meas N).enorm).pow_const q.toReal)
      (fun m n hmn x => hS_mono x hmn)
  rw [hlint]
  have hsup_le : (⨆ N : ℕ, ∫⁻ x, ‖S N x‖ₑ ^ q.toReal ∂μ) ≤ B ^ q.toReal :=
    iSup_le hbound
  have h3 := ENNReal.rpow_le_rpow hsup_le (by positivity : (0 : ℝ) ≤ 1 / q.toReal)
  have hcancel2 : (B ^ q.toReal) ^ (1 / q.toReal) = B := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr_pos.ne', ENNReal.rpow_one]
  exact h3.trans_eq hcancel2

end Helpers

end MO496093

theorem OMA.solution : type_of% @OMA.S_mo_496093.main := by
  intro G _ _ _ _ _ _ _ μ _ hreg hamen p hp hconv
  by_contra hnc
  let θ : ℝ := 1 - 1 / p.toReal
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    by_cases hptop : p = ∞
    · subst hptop
      simp
    · have hp1 : (1 : ℝ) < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp
      have hdiv : 1 / p.toReal < 1 := (div_lt_one (by linarith)).mpr hp1
      linarith
  let M : ℕ → ℝ := fun n => max 1 ((4 * (4 : ℝ) ^ n * ((n : ℝ) + 1)) ^ (1 / θ))
  have hK_ex : ∀ n : ℕ, ∃ K : Set G, IsCompact K ∧ ENNReal.ofReal (M n) ≤ μ K := fun n =>
    MO496093.exists_compact_measure_ge μ hnc (M n)
  choose K hK_comp hK_meas using hK_ex
  have hφ_ex : ∀ n : ℕ, ∃ φ : G → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      ENNReal.ofReal (7 / 8 : ℝ) ≤ eLpNorm φ 2 μ ∧
      eLpNorm φ 2 μ ≤ ENNReal.ofReal (9 / 8 : ℝ) ∧
      ∀ y ∈ K n, eLpNorm (fun x => φ (y⁻¹ * x) - φ x) 2 μ ≤ ENNReal.ofReal (1 / 2 : ℝ) := fun n =>
    MO496093.exists_cc_reiter μ hreg hamen (hK_comp n)
  choose φ hφ_cont hφ_cs hφ_nn hφ_ge hφ_le hφ_inv using hφ_ex
  have hstep_disj : ∀ (n : ℕ) (S : Set G), IsCompact S →
      ∃ h : G, Disjoint ((fun x => x * h⁻¹) '' tsupport (φ n)) S := by
    intro n S hS
    let B : Set G := (tsupport (φ n))⁻¹ * S
    have hBcomp : IsCompact B := (hφ_cs n).inv.mul hS
    have hBne : B ≠ Set.univ := by
      intro huniv
      apply hnc
      rw [← isCompact_univ_iff, ← huniv]
      exact hBcomp
    rcases Set.nonempty_compl.mpr hBne with ⟨z, hz⟩
    refine ⟨z⁻¹, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hs
    apply hz
    refine ⟨w⁻¹, Set.inv_mem_inv.mpr hw, w * (z⁻¹)⁻¹, hs, ?_⟩
    simp [inv_inv]
  let acc : ℕ → { q : Set G × G // IsCompact q.1 } := fun n =>
    Nat.rec
      ⟨((fun x => x * (1 : G)⁻¹) '' tsupport (φ 0), (1 : G)),
        (hφ_cs 0).image (continuous_id.mul continuous_const)⟩
      (fun k prev =>
        let h_next := (hstep_disj (k + 1) prev.1.1 prev.2).choose
        ⟨(prev.1.1 ∪ (fun x => x * h_next⁻¹) '' tsupport (φ (k + 1)), h_next),
          prev.2.union ((hφ_cs (k + 1)).image (continuous_id.mul continuous_const))⟩)
      n
  let h : ℕ → G := fun n => (acc n).1.2
  let S : ℕ → Set G := fun n => (fun x => x * (h n)⁻¹) '' tsupport (φ n)
  have hS_sub_acc : ∀ n k : ℕ, k ≤ n → S k ⊆ (acc n).1.1 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      exact Subset.rfl
    | succ n ih =>
      intro k hk
      rcases Nat.le_or_eq_of_le_succ hk with hle | rfl
      · exact (ih k hle).trans Set.subset_union_left
      · exact Set.subset_union_right
  have hS_disj : Pairwise fun i j : ℕ => Disjoint (S i) (S j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    cases j with
    | zero => omega
    | succ m =>
      have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      have hspec : Disjoint (S (m + 1)) (acc m).1.1 :=
        (hstep_disj (m + 1) (acc m).1.1 (acc m).2).choose_spec
      exact (hspec.mono_right (hS_sub_acc m i him)).symm
  have hψ_ex : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧
      let ψ := fun x => r * φ n (x * h n)
      Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      tsupport ψ ⊆ S n ∧
      eLpNorm ψ 2 μ = eLpNorm (φ n) 2 μ ∧
      ∀ y : G, eLpNorm (fun x => ψ (y⁻¹ * x) - ψ x) 2 μ =
        eLpNorm (fun x => φ n (y⁻¹ * x) - φ n x) 2 μ := fun n =>
    MO496093.right_translate_cc μ (φ n) (hφ_cont n) (hφ_cs n) (hφ_nn n) (h n)
  choose r hr_pos hψ_cont hψ_cs hψ_nn hψ_supp hψ_norm hψ_inv using hψ_ex
  let ψ : ℕ → G → ℝ := fun n x => r n * φ n (x * h n)
  have hK_real_ge : ∀ n : ℕ, M n ≤ μ.real (K n) := by
    intro n
    have hKtop : μ (K n) ≠ ⊤ := (hK_comp n).measure_lt_top.ne
    have h1 : ENNReal.ofReal (M n) ≤ ENNReal.ofReal (μ (K n)).toReal := by
      rw [ENNReal.ofReal_toReal hKtop]
      exact hK_meas n
    rw [Measure.real_def]
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
  have hK_real_ge_one : ∀ n : ℕ, 1 ≤ μ.real (K n) := fun n =>
    (le_max_left 1 _).trans (hK_real_ge n)
  let c : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n * (μ.real (K n)) ^ (-(1 / p.toReal))
  have hc_pos : ∀ n : ℕ, 0 < c n := by
    intro n
    have hpos : 0 < μ.real (K n) := lt_of_lt_of_le zero_lt_one (hK_real_ge_one n)
    unfold c
    positivity
  have hc_le : ∀ n : ℕ, c n ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have h1 : (μ.real (K n)) ^ (-(1 / p.toReal)) ≤ 1 := by
      have hge1 : 1 ≤ μ.real (K n) := hK_real_ge_one n
      have hnonpos : -(1 / p.toReal) ≤ 0 := by
        have : 0 ≤ 1 / p.toReal := by positivity
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hge1 hnonpos
    dsimp only [c]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  let fTerm : ℕ → G → ℝ := fun n y => c n * (K n).indicator (fun _ => (1 : ℝ)) y
  have hfTerm_nn : ∀ n y, 0 ≤ fTerm n y := fun n y => by
    dsimp only [fTerm]
    by_cases hy : y ∈ K n
    · simp [hy, (hc_pos n).le]
    · simp [hy]
  have hfTerm_le : ∀ n y, fTerm n y ≤ (1 / 2 : ℝ) ^ n := fun n y => by
    dsimp only [fTerm]
    by_cases hy : y ∈ K n
    · simpa [hy] using hc_le n
    · simp [hy]
  have hf_summ : ∀ y, Summable (fun n => fTerm n y) := fun y =>
    Summable.of_nonneg_of_le (fun n => hfTerm_nn n y) (fun n => hfTerm_le n y)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let f : G → ℝ := fun y => ∑' n, fTerm n y
  have hfTerm_meas : ∀ n, Measurable (fTerm n) := fun n =>
    measurable_const.mul (measurable_const.indicator (hK_comp n).isClosed.measurableSet)
  have hf_meas : Measurable f := by
    have hm : Measurable (fun y => (∑' n, ENNReal.ofReal (fTerm n y)).toReal) :=
      (Measurable.tsum fun n => (hfTerm_meas n).ennreal_ofReal).ennreal_toReal
    have heq : f = fun y => (∑' n, ENNReal.ofReal (fTerm n y)).toReal := by
      ext y
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hfTerm_nn n y) (hf_summ y),
        ENNReal.toReal_ofReal (tsum_nonneg fun n => hfTerm_nn n y)]
    rwa [heq]
  have hf_mem : MemLp f p μ := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    by_cases hptop : p = ∞
    · subst hptop
      have hbd : ∀ y, ‖f y‖ ≤ 2 := by
        intro y
        rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun n => hfTerm_nn n y)]
        calc
          ∑' n, fTerm n y ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
            (hf_summ y).tsum_le_tsum (fun n => hfTerm_le n y)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))
          _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      rw [eLpNorm_exponent_top]
      exact (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hbd)).trans_lt ENNReal.ofReal_lt_top
    · have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
      have hterm_norm : ∀ n : ℕ, eLpNorm (fTerm n) p μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        intro n
        have heq : fTerm n = (K n).indicator (fun _ => c n) := by
          ext y; by_cases hy : y ∈ K n <;> simp [fTerm, hy]
        rw [heq, eLpNorm_indicator_const (hK_comp n).isClosed.measurableSet hp0 hptop,
          Real.enorm_eq_ofReal (hc_pos n).le]
        have hKtop : μ (K n) ≠ ⊤ := (hK_comp n).measure_lt_top.ne
        have hpos : 0 < μ.real (K n) := lt_of_lt_of_le zero_lt_one (hK_real_ge_one n)
        have hrpow : (μ (K n)) ^ (1 / p.toReal) = ENNReal.ofReal ((μ.real (K n)) ^ (1 / p.toReal)) := by
          rw [Measure.real_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ENNReal.ofReal_toReal hKtop]
        rw [hrpow, ← ENNReal.ofReal_mul (hc_pos n).le]
        dsimp only [c]
        rw [mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hle := MO496093.eLpNorm_tsum_le_of_nonneg μ hp.le hptop fTerm hfTerm_nn hfTerm_meas hf_summ
      have hsum_le : ∑' n : ℕ, eLpNorm (fTerm n) p μ ≤ ENNReal.ofReal 2 := by
        calc
          ∑' n, eLpNorm (fTerm n) p μ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
            ENNReal.tsum_le_tsum hterm_norm
          _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
          _ = ENNReal.ofReal 2 := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      exact (hle.trans hsum_le).trans_lt ENNReal.ofReal_lt_top
  let gTerm : ℕ → G → ℝ := fun n x => (1 / 2 : ℝ) ^ n * ψ n x
  have hgTerm_nn : ∀ n x, 0 ≤ gTerm n x := fun n x =>
    mul_nonneg (by positivity) (hψ_nn n x)
  have hgTerm_meas : ∀ n, Measurable (gTerm n) := fun n =>
    (continuous_const.mul (hψ_cont n)).measurable
  have hg_summ : ∀ x, Summable (fun n => gTerm n x) := by
    intro x
    by_cases hex : ∃ n₀ : ℕ, x ∈ S n₀
    · rcases hex with ⟨n₀, hn₀⟩
      refine summable_of_ne_finset_zero (s := {n₀}) fun n hn => ?_
      have hne : n ≠ n₀ := Finset.notMem_singleton.mp hn
      have hnotS : x ∉ S n := Set.disjoint_right.mp (hS_disj hne) hn₀
      have hnotT : x ∉ tsupport (ψ n) := fun ht => hnotS (hψ_supp n ht)
      simp [gTerm, image_eq_zero_of_notMem_tsupport hnotT]
    · push Not at hex
      refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
      have hnotT : x ∉ tsupport (ψ n) := fun ht => hex n (hψ_supp n ht)
      simp [gTerm, image_eq_zero_of_notMem_tsupport hnotT]
  let g : G → ℝ := fun x => ∑' n, gTerm n x
  have hg_meas : Measurable g := by
    have hm : Measurable (fun x => (∑' n, ENNReal.ofReal (gTerm n x)).toReal) :=
      (Measurable.tsum fun n => (hgTerm_meas n).ennreal_ofReal).ennreal_toReal
    have heq : g = fun x => (∑' n, ENNReal.ofReal (gTerm n x)).toReal := by
      ext x
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hgTerm_nn n x) (hg_summ x),
        ENNReal.toReal_ofReal (tsum_nonneg fun n => hgTerm_nn n x)]
    rwa [heq]
  have hg_mem : MemLp g 2 μ := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have hle := MO496093.eLpNorm_tsum_le_of_nonneg μ one_le_two ENNReal.ofNat_ne_top
      gTerm hgTerm_nn hgTerm_meas hg_summ
    have hterm_norm : ∀ n : ℕ, eLpNorm (gTerm n) 2 μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (9 / 8 : ℝ)) := by
      intro n
      have hsmul : gTerm n = ((1 / 2 : ℝ) ^ n) • ψ n := rfl
      rw [hsmul, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity), hψ_norm n]
      calc
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * eLpNorm (φ n) 2 μ
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * ENNReal.ofReal (9 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left (hφ_le n) zero_le
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (9 / 8 : ℝ)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
    have hsum_le : ∑' n : ℕ, eLpNorm (gTerm n) 2 μ ≤ ENNReal.ofReal (9 / 4 : ℝ) := by
      calc
        ∑' n, eLpNorm (gTerm n) 2 μ
          ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (9 / 8 : ℝ)) :=
          ENNReal.tsum_le_tsum hterm_norm
        _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (9 / 8 : ℝ)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)).symm
        _ = ENNReal.ofReal (9 / 4 : ℝ) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
    exact (hle.trans hsum_le).trans_lt ENNReal.ofReal_lt_top
  rcases hconv f g hf_mem hg_mem with ⟨hconv_int, hconv_mem⟩
  have hlower_all : ∀ n : ℕ, ENNReal.ofReal ((n : ℝ) + 1) ≤ eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ := by
    intro n
    have hpoint : ∀ᵐ x ∂μ,
        ((1 / 2 : ℝ) ^ n * c n) * (∫ y in K n, ψ n (y⁻¹ * x) ∂μ) ≤
        OMA.S_mo_496093.conv μ f g x := by
      filter_upwards [hconv_int] with x hx_int
      have hpiece_int : Integrable (fun y => ((1 / 2 : ℝ) ^ n * c n) *
          (K n).indicator (fun y => ψ n (y⁻¹ * x)) y) μ := by
        have hc_on : IntegrableOn (fun y => ψ n (y⁻¹ * x)) (K n) μ :=
          ((hψ_cont n).comp (continuous_inv.mul continuous_const)).continuousOn.integrableOn_compact (hK_comp n)
        exact (hc_on.integrable_indicator (hK_comp n).isClosed.measurableSet).const_mul _
      have hle_y : ∀ y : G,
          ((1 / 2 : ℝ) ^ n * c n) * (K n).indicator (fun y => ψ n (y⁻¹ * x)) y ≤
          f y * g (y⁻¹ * x) := by
        intro y
        have hf_ge : fTerm n y ≤ f y :=
          (hf_summ y).le_tsum n fun k _ => hfTerm_nn k y
        have hg_ge : gTerm n (y⁻¹ * x) ≤ g (y⁻¹ * x) :=
          (hg_summ (y⁻¹ * x)).le_tsum n fun k _ => hgTerm_nn k (y⁻¹ * x)
        have hmul_le : fTerm n y * gTerm n (y⁻¹ * x) ≤ f y * g (y⁻¹ * x) :=
          mul_le_mul hf_ge hg_ge (hgTerm_nn n _) (tsum_nonneg fun k => hfTerm_nn k y)
        refine le_trans ?_ hmul_le
        by_cases hy : y ∈ K n
        · simp [fTerm, gTerm, hy]; ring_nf; rfl
        · simp [fTerm, gTerm, hy]
      have hcongr : (∫ y, ((1 / 2 : ℝ) ^ n * c n) * (K n).indicator (fun y => ψ n (y⁻¹ * x)) y ∂μ) =
          ((1 / 2 : ℝ) ^ n * c n) * (∫ y in K n, ψ n (y⁻¹ * x) ∂μ) := by
        rw [integral_const_mul, integral_indicator (hK_comp n).isClosed.measurableSet]
      rw [← hcongr]
      exact integral_mono hpiece_int hx_int hle_y
    have hnorm_le :
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n * c n) * eLpNorm (fun x => ∫ y in K n, ψ n (y⁻¹ * x) ∂μ) 2 μ ≤
        eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ := by
      have hsmul : (fun x => ((1 / 2 : ℝ) ^ n * c n) * (∫ y in K n, ψ n (y⁻¹ * x) ∂μ)) =
          ((1 / 2 : ℝ) ^ n * c n) • (fun x => ∫ y in K n, ψ n (y⁻¹ * x) ∂μ) := rfl
      rw [← Real.enorm_eq_ofReal (mul_nonneg (by positivity) (hc_pos n).le), ← eLpNorm_const_smul]
      refine eLpNorm_mono_ae ?_
      filter_upwards [hpoint] with x hx
      have hnn_lhs : 0 ≤ ((1 / 2 : ℝ) ^ n * c n) * (∫ y in K n, ψ n (y⁻¹ * x) ∂μ) :=
        mul_nonneg (mul_nonneg (by positivity) (hc_pos n).le)
          (setIntegral_nonneg (hK_comp n).isClosed.measurableSet fun y _ => hψ_nn n _)
      change ‖((1 / 2 : ℝ) ^ n * c n) * (∫ y in K n, ψ n (y⁻¹ * x) ∂μ)‖ ≤
        ‖OMA.S_mo_496093.conv μ f g x‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn_lhs,
        abs_of_nonneg (hnn_lhs.trans hx)]
      exact hx
    have hcc_lb := MO496093.conv_lower_bound_cc μ (hK_comp n) (ψ n) (hψ_cont n) (hψ_cs n)
      (by rw [hψ_norm n]; exact hφ_ge n)
      (fun y hy => by rw [hψ_inv n y]; exact hφ_inv n y hy)
    have hstep1 :
        ENNReal.ofReal (((1 / 2 : ℝ) ^ n * c n) * ((1 / 4 : ℝ) * μ.real (K n))) ≤
        eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ := by
      rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (hc_pos n).le)]
      exact (mul_le_mul_of_nonneg_left hcc_lb zero_le).trans hnorm_le
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hstep1
    have hpos : 0 < μ.real (K n) := lt_of_lt_of_le zero_lt_one (hK_real_ge_one n)
    have halg : ((1 / 2 : ℝ) ^ n * c n) * ((1 / 4 : ℝ) * μ.real (K n)) =
        (1 / (4 * (4 : ℝ) ^ n)) * (μ.real (K n)) ^ θ := by
      dsimp only [c, θ]
      have hpow4 : (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 / (4 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
        rw [one_div, inv_pow]
      have hrpow_mul : (μ.real (K n)) ^ (-(1 / p.toReal)) * μ.real (K n) =
          (μ.real (K n)) ^ (1 - 1 / p.toReal) := by
        conv_lhs => rhs; rw [← Real.rpow_one (μ.real (K n))]
        rw [← Real.rpow_add hpos]
        congr 1; ring
      calc
        ((1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * μ.real (K n) ^ (-(1 / p.toReal)))) *
            ((1 / 4 : ℝ) * μ.real (K n))
          = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) *
            (μ.real (K n) ^ (-(1 / p.toReal)) * μ.real (K n)) := by ring
        _ = (1 / 4 : ℝ) * (1 / (4 : ℝ) ^ n) * (μ.real (K n)) ^ (1 - 1 / p.toReal) := by
          rw [hpow4, hrpow_mul]
        _ = (1 / (4 * (4 : ℝ) ^ n)) * (μ.real (K n)) ^ (1 - 1 / p.toReal) := by ring
    rw [halg]
    have hMge : (4 * (4 : ℝ) ^ n * ((n : ℝ) + 1)) ^ (1 / θ) ≤ μ.real (K n) :=
      (le_max_right 1 _).trans (hK_real_ge n)
    have hpow_ge : 4 * (4 : ℝ) ^ n * ((n : ℝ) + 1) ≤ (μ.real (K n)) ^ θ := by
      have hbase_nn : 0 ≤ 4 * (4 : ℝ) ^ n * ((n : ℝ) + 1) := by positivity
      have h1 := Real.rpow_le_rpow (by positivity) hMge hθ_pos.le
      rwa [← Real.rpow_mul hbase_nn, one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at h1
    have hden_pos : (0 : ℝ) < 4 * (4 : ℝ) ^ n := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ hden_pos]
    linarith
  have hlt_top : eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ < ⊤ := hconv_mem.eLpNorm_lt_top
  rcases exists_nat_gt (eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ).toReal with ⟨n, hn⟩
  have h1 := hlower_all n
  have h2 : ENNReal.ofReal ((n : ℝ) + 1) ≤
      ENNReal.ofReal (eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ).toReal := by
    rwa [ENNReal.ofReal_toReal hlt_top.ne]
  have h3 : (n : ℝ) + 1 ≤ (eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ).toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h2
  linarith
