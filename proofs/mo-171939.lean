import OMAStatements.S_mo_171939

open OMA.S_mo_171939 Set Filter TensorProduct
open scoped Topology TensorProduct Pointwise RealInnerProductSpace

namespace OMA.P_mo_171939

section General

universe u v w

variable {𝕜 : Type u} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {E : Type v} {F : Type w} [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
  [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]

private lemma preimage_smul_mem_nhds_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousSMul ℝ X] {A : Set X} (hA : A ∈ 𝓝 (0 : X)) (c : ℝ) :
    (fun x : X => c • x) ⁻¹' A ∈ 𝓝 (0 : X) := by
  have hcont : Continuous fun x : X => c • x := continuous_const.smul continuous_id
  have h0 : c • (0 : X) = 0 := smul_zero c
  exact (hcont.continuousAt (x := 0)).preimage_mem_nhds (by simpa [h0] using hA)

private lemma exists_pos_smul_mem {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousSMul ℝ X] {A : Set X} (hA : A ∈ 𝓝 (0 : X)) (x : X) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ A := by
  have hcont : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
  have h0 : (fun t : ℝ => t • x) ⁻¹' A ∈ 𝓝 (0 : ℝ) :=
    (hcont.continuousAt (x := 0)).preimage_mem_nhds (by simpa using hA)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h0
  refine ⟨r / 2, half_pos hr, hsub ?_⟩
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
  linarith

private lemma tmul_smul_real (r : ℝ) (x : E) (y : F) :
    r • (x ⊗ₜ[𝕜] y) = (r • x) ⊗ₜ[𝕜] y ∧ r • (x ⊗ₜ[𝕜] y) = x ⊗ₜ[𝕜] (r • y) := by
  have h1 : (r • x) ⊗ₜ[𝕜] y = r • (x ⊗ₜ[𝕜] y) := by
    rw [← algebraMap_smul 𝕜 r x, ← algebraMap_smul 𝕜 r (x ⊗ₜ[𝕜] y), ← TensorProduct.smul_tmul']
  have h2 : x ⊗ₜ[𝕜] (r • y) = r • (x ⊗ₜ[𝕜] y) := by
    rw [← algebraMap_smul 𝕜 r y, ← algebraMap_smul 𝕜 r (x ⊗ₜ[𝕜] y), TensorProduct.tmul_smul]
  exact ⟨h1.symm, h2.symm⟩

private lemma projectiveDisk_imp_inductiveDisk [ContinuousSMul ℝ E] [ContinuousSMul ℝ F]
    {D : Set (E ⊗[𝕜] F)} (hD : ProjectiveDisk D) : InductiveDisk D := by
  rcases hD with ⟨hAbs, A, B, hA, hB, hAB⟩
  refine ⟨hAbs, ?_, ?_⟩
  · intro x
    obtain ⟨t, ht, htx⟩ := exists_pos_smul_mem hA x
    refine Filter.mem_of_superset (preimage_smul_mem_nhds_zero hB t⁻¹) ?_
    intro y hy
    have hmem : (t • x) ⊗ₜ[𝕜] (t⁻¹ • y) ∈ D := hAB _ htx _ hy
    have heq : (t • x) ⊗ₜ[𝕜] (t⁻¹ • y) = x ⊗ₜ[𝕜] y := by
      rw [← (tmul_smul_real (𝕜 := 𝕜) t x (t⁻¹ • y)).1,
        ← (tmul_smul_real (𝕜 := 𝕜) t⁻¹ x y).2, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rwa [heq] at hmem
  · intro y
    obtain ⟨t, ht, hty⟩ := exists_pos_smul_mem hB y
    refine Filter.mem_of_superset (preimage_smul_mem_nhds_zero hA t⁻¹) ?_
    intro x hx
    have hmem : (t⁻¹ • x) ⊗ₜ[𝕜] (t • y) ∈ D := hAB _ hx _ hty
    have heq : (t⁻¹ • x) ⊗ₜ[𝕜] (t • y) = x ⊗ₜ[𝕜] y := by
      rw [← (tmul_smul_real (𝕜 := 𝕜) t⁻¹ x (t • y)).1,
        ← (tmul_smul_real (𝕜 := 𝕜) t x y).2, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rwa [heq] at hmem

private lemma tensorTopologiesAgree_iff_hullCriterion
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F] :
    TensorTopologiesAgree (𝕜 := 𝕜) (E := E) (F := F) ↔
      HullCriterion (𝕜 := 𝕜) (E := E) (F := F) := by
  constructor
  · intro hT U V hU hV
    set D : Set (E ⊗[𝕜] F) := absConvexHull ℝ (sliceTensors (𝕜 := 𝕜) U V)
    have hInd : InductiveDisk D := by
      refine ⟨absConvex_absConvexHull, ?_, ?_⟩
      · intro x
        refine Filter.mem_of_superset (hV x) ?_
        intro y hy
        exact (absConvexHull ℝ).le_closure (sliceTensors (𝕜 := 𝕜) U V) ⟨x, y, Or.inr hy, rfl⟩
      · intro y
        refine Filter.mem_of_superset (hU y) ?_
        intro x hx
        exact (absConvexHull ℝ).le_closure (sliceTensors (𝕜 := 𝕜) U V) ⟨x, y, Or.inl hx, rfl⟩
    exact ((hT D).mp hInd).2
  · intro hHull D
    refine ⟨fun hInd => ?_, projectiveDisk_imp_inductiveDisk⟩
    refine ⟨hInd.1, ?_⟩
    set U : F → Set E := fun y => {x : E | x ⊗ₜ[𝕜] y ∈ D}
    set V : E → Set F := fun x => {y : F | x ⊗ₜ[𝕜] y ∈ D}
    obtain ⟨A, B, hA, hB, hAB⟩ := hHull U V hInd.2.2 hInd.2.1
    refine ⟨A, B, hA, hB, fun x hx y hy => ?_⟩
    have hsub : sliceTensors (𝕜 := 𝕜) U V ⊆ D := by
      rintro z ⟨a, b, hab, rfl⟩
      rcases hab with ha | hb
      · exact ha
      · exact hb
    have hHullSub : absConvexHull ℝ (sliceTensors (𝕜 := 𝕜) U V) ⊆ D :=
      absConvexHull_min hsub hInd.1
    exact hHullSub (hAB x hx y hy)

private lemma continuous_linear_of_bounded_nhds
    {X G : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (f : X →ₗ[ℝ] G) {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hf : ∀ x ∈ U, ‖f x‖ ≤ 1) :
    Continuous f := by
  refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  refine Filter.mem_of_superset (preimage_smul_mem_nhds_zero hU (2 / ε)) ?_
  intro x hx
  have hle : ‖f ((2 / ε) • x)‖ ≤ 1 := hf _ hx
  rw [f.map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
  have h2 : ‖f x‖ ≤ ε / 2 := by
    have hmul : 2 / ε * ‖f x‖ ≤ 1 := hle
    have : ‖f x‖ ≤ (2 / ε)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    simpa [inv_div] using this
  change dist (f x) 0 < ε
  rw [dist_zero_right]
  linarith

private lemma continuous_bilinear_of_bounded_rect
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F]
    {G : Type*} [SeminormedAddCommGroup G] [Module 𝕜 G] [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G]
    (L : (E ⊗[𝕜] F) →ₗ[𝕜] G)
    (hL1 : ∀ x : E, Continuous fun y : F => L (x ⊗ₜ[𝕜] y))
    (hL2 : ∀ y : F, Continuous fun x : E => L (x ⊗ₜ[𝕜] y))
    {A : Set E} {B : Set F} (hA : A ∈ 𝓝 (0 : E)) (hB : B ∈ 𝓝 (0 : F))
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ‖L (x ⊗ₜ[𝕜] y)‖ ≤ 1) :
    Continuous fun z : E × F => L (z.1 ⊗ₜ[𝕜] z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ y in 𝓝 y₀, dist (L (x₀ ⊗ₜ[𝕜] y)) (L (x₀ ⊗ₜ[𝕜] y₀)) < ε / 3 :=
    Metric.tendsto_nhds.mp (hL1 x₀).continuousAt (ε / 3) (by positivity)
  have h2 : ∀ᶠ x in 𝓝 x₀, dist (L (x ⊗ₜ[𝕜] y₀)) (L (x₀ ⊗ₜ[𝕜] y₀)) < ε / 3 :=
    Metric.tendsto_nhds.mp (hL2 y₀).continuousAt (ε / 3) (by positivity)
  have h3x : (fun x : E => x - x₀) ⁻¹' ((fun u : E => (4 / ε) • u) ⁻¹' A) ∈ 𝓝 x₀ := by
    have hsub : Continuous fun x : E => x - x₀ := continuous_id.sub continuous_const
    exact (hsub.continuousAt (x := x₀)).preimage_mem_nhds
      (by simpa [sub_self] using preimage_smul_mem_nhds_zero hA (4 / ε))
  have h3y : (fun y : F => y - y₀) ⁻¹' B ∈ 𝓝 y₀ := by
    have hsub : Continuous fun y : F => y - y₀ := continuous_id.sub continuous_const
    exact (hsub.continuousAt (x := y₀)).preimage_mem_nhds (by simpa [sub_self] using hB)
  have hNx : ({x : E | dist (L (x ⊗ₜ[𝕜] y₀)) (L (x₀ ⊗ₜ[𝕜] y₀)) < ε / 3} ∩
      (fun x : E => x - x₀) ⁻¹' ((fun u : E => (4 / ε) • u) ⁻¹' A)) ∈ 𝓝 x₀ :=
    Filter.inter_mem h2 h3x
  have hNy : ({y : F | dist (L (x₀ ⊗ₜ[𝕜] y)) (L (x₀ ⊗ₜ[𝕜] y₀)) < ε / 3} ∩
      (fun y : F => y - y₀) ⁻¹' B) ∈ 𝓝 y₀ := Filter.inter_mem h1 h3y
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset (Filter.prod_mem_prod hNx hNy) ?_
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hdecomp : L (x ⊗ₜ[𝕜] y) - L (x₀ ⊗ₜ[𝕜] y₀) =
      (L (x₀ ⊗ₜ[𝕜] y) - L (x₀ ⊗ₜ[𝕜] y₀)) +
      (L (x ⊗ₜ[𝕜] y₀) - L (x₀ ⊗ₜ[𝕜] y₀)) +
      L ((x - x₀) ⊗ₜ[𝕜] (y - y₀)) := by
    rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub,
      map_sub, map_sub, map_sub]
    abel
  have h3bound : ‖L ((x - x₀) ⊗ₜ[𝕜] (y - y₀))‖ ≤ ε / 4 := by
    simp only [Set.mem_preimage] at hx2 hy2
    have hle := hAB _ hx2 _ hy2
    rw [← (tmul_smul_real (𝕜 := 𝕜) (4 / ε) (x - x₀) (y - y₀)).1,
      L.map_smul_of_tower (4 / ε), norm_smul, Real.norm_of_nonneg (by positivity)] at hle
    have : ‖L ((x - x₀) ⊗ₜ[𝕜] (y - y₀))‖ ≤ (4 / ε)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    simpa [inv_div] using this
  change dist (L (x ⊗ₜ[𝕜] y)) (L (x₀ ⊗ₜ[𝕜] y₀)) < ε
  rw [dist_eq_norm, hdecomp]
  calc ‖(L (x₀ ⊗ₜ[𝕜] y) - L (x₀ ⊗ₜ[𝕜] y₀)) + (L (x ⊗ₜ[𝕜] y₀) - L (x₀ ⊗ₜ[𝕜] y₀)) +
        L ((x - x₀) ⊗ₜ[𝕜] (y - y₀))‖
      ≤ ‖(L (x₀ ⊗ₜ[𝕜] y) - L (x₀ ⊗ₜ[𝕜] y₀)) + (L (x ⊗ₜ[𝕜] y₀) - L (x₀ ⊗ₜ[𝕜] y₀))‖ +
        ‖L ((x - x₀) ⊗ₜ[𝕜] (y - y₀))‖ := norm_add_le _ _
    _ ≤ ‖L (x₀ ⊗ₜ[𝕜] y) - L (x₀ ⊗ₜ[𝕜] y₀)‖ + ‖L (x ⊗ₜ[𝕜] y₀) - L (x₀ ⊗ₜ[𝕜] y₀)‖ +
        ‖L ((x - x₀) ⊗ₜ[𝕜] (y - y₀))‖ := by
        have htri := norm_add_le (L (x₀ ⊗ₜ[𝕜] y) - L (x₀ ⊗ₜ[𝕜] y₀)) (L (x ⊗ₜ[𝕜] y₀) - L (x₀ ⊗ₜ[𝕜] y₀))
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by
        simp only [Set.mem_ofPred_eq] at hx1 hy1
        rw [dist_eq_norm] at hx1 hy1
        linarith
    _ = ε := by ring

private lemma scalarFormsAgree_iff_polarCriterion
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F] :
    ScalarFormsAgree (𝕜 := 𝕜) (E := E) (F := F) ↔
      PolarCriterion (𝕜 := 𝕜) (E := E) (F := F) := by
  constructor
  · intro hS U V hU hV L hL
    have hL1 : ∀ x : E, Continuous fun y : F => L (x ⊗ₜ[𝕜] y) := by
      intro x
      let f : F →ₗ[ℝ] 𝕜 :=
        { toFun := fun y => L (x ⊗ₜ[𝕜] y)
          map_add' := fun y₁ y₂ => by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun r y => by
            simp only [RingHom.id_apply]
            rw [← (tmul_smul_real (𝕜 := 𝕜) r x y).2, L.map_smul_of_tower] }
      exact continuous_linear_of_bounded_nhds f (hV x) fun y hy =>
        hL (x ⊗ₜ[𝕜] y) ((absConvexHull ℝ).le_closure (sliceTensors (𝕜 := 𝕜) U V)
          ⟨x, y, Or.inr hy, rfl⟩)
    have hL2 : ∀ y : F, Continuous fun x : E => L (x ⊗ₜ[𝕜] y) := by
      intro y
      let f : E →ₗ[ℝ] 𝕜 :=
        { toFun := fun x => L (x ⊗ₜ[𝕜] y)
          map_add' := fun x₁ x₂ => by rw [TensorProduct.add_tmul, map_add]
          map_smul' := fun r x => by
            simp only [RingHom.id_apply]
            rw [← (tmul_smul_real (𝕜 := 𝕜) r x y).1, L.map_smul_of_tower] }
      exact continuous_linear_of_bounded_nhds f (hU y) fun x hx =>
        hL (x ⊗ₜ[𝕜] y) ((absConvexHull ℝ).le_closure (sliceTensors (𝕜 := 𝕜) U V)
          ⟨x, y, Or.inl hx, rfl⟩)
    have hcont := hS L hL1 hL2
    have h0 : L ((0 : E) ⊗ₜ[𝕜] (0 : F)) = 0 := by simp
    have hball : {z : E × F | ‖L (z.1 ⊗ₜ[𝕜] z.2)‖ < 1} ∈ 𝓝 ((0 : E), (0 : F)) := by
      have hpre := (hcont.continuousAt (x := ((0 : E), (0 : F)))).preimage_mem_nhds
        (show Metric.ball (0 : 𝕜) 1 ∈ 𝓝 (L ((0 : E) ⊗ₜ[𝕜] (0 : F))) by
          rw [h0]; exact Metric.ball_mem_nhds 0 zero_lt_one)
      refine Filter.mem_of_superset hpre fun z hz => ?_
      simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [nhds_prod_eq] at hball
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hball
    exact ⟨A, B, hA, hB, fun x hx y hy => le_of_lt (hAB (Set.mk_mem_prod hx hy))⟩
  · intro hP L hL1 hL2
    set U : F → Set E := fun y => {x : E | ‖L (x ⊗ₜ[𝕜] y)‖ ≤ 1}
    set V : E → Set F := fun x => {y : F | ‖L (x ⊗ₜ[𝕜] y)‖ ≤ 1}
    have hU : ∀ y, U y ∈ 𝓝 (0 : E) := fun y => by
      have h0 : L ((0 : E) ⊗ₜ[𝕜] y) = 0 := by simp
      have hpre := (hL2 y).continuousAt.preimage_mem_nhds
        (show Metric.closedBall (0 : 𝕜) 1 ∈ 𝓝 (L ((0 : E) ⊗ₜ[𝕜] y)) by
          rw [h0]; exact Metric.closedBall_mem_nhds 0 zero_lt_one)
      refine Filter.mem_of_superset hpre fun x hx => ?_
      simpa [U, Metric.mem_closedBall, dist_zero_right] using hx
    have hV : ∀ x, V x ∈ 𝓝 (0 : F) := fun x => by
      have h0 : L (x ⊗ₜ[𝕜] (0 : F)) = 0 := by simp
      have hpre := (hL1 x).continuousAt.preimage_mem_nhds
        (show Metric.closedBall (0 : 𝕜) 1 ∈ 𝓝 (L (x ⊗ₜ[𝕜] (0 : F))) by
          rw [h0]; exact Metric.closedBall_mem_nhds 0 zero_lt_one)
      refine Filter.mem_of_superset hpre fun y hy => ?_
      simpa [V, Metric.mem_closedBall, dist_zero_right] using hy
    have hD_abs : AbsConvex ℝ {z : E ⊗[𝕜] F | ‖L z‖ ≤ 1} := by
      constructor
      · intro r hr
        rintro _ ⟨z, hz, rfl⟩
        simp only [Set.mem_ofPred_eq] at hz ⊢
        rw [L.map_smul_of_tower, norm_smul]
        calc ‖r‖ * ‖L z‖ ≤ 1 * 1 := mul_le_mul hr hz (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
        rw [map_add, L.map_smul_of_tower, L.map_smul_of_tower]
        calc ‖a • L z₁ + b • L z₂‖ ≤ ‖a • L z₁‖ + ‖b • L z₂‖ := norm_add_le _ _
          _ = a * ‖L z₁‖ + b * ‖L z₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := by gcongr
          _ = 1 := by linarith
    have hsub : sliceTensors (𝕜 := 𝕜) U V ⊆ {z : E ⊗[𝕜] F | ‖L z‖ ≤ 1} := by
      rintro z ⟨x, y, hxy, rfl⟩
      rcases hxy with hx | hy
      · exact hx
      · exact hy
    obtain ⟨A, B, hA, hB, hAB⟩ := hP U V hU hV L (fun z hz => absConvexHull_min hsub hD_abs hz)
    exact continuous_bilinear_of_bounded_rect L hL1 hL2 hA hB hAB

private lemma hullCriterion_imp_polarCriterion :
    HullCriterion (𝕜 := 𝕜) (E := E) (F := F) →
      PolarCriterion (𝕜 := 𝕜) (E := E) (F := F) := by
  intro hHull U V hU hV L hL
  obtain ⟨A, B, hA, hB, hAB⟩ := hHull U V hU hV
  exact ⟨A, B, hA, hB, fun x hx y hy => hL _ (hAB x hx y hy)⟩

private lemma tensorTopologiesAgree_of_baire_firstCountable
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F]
    [BaireSpace E] [FirstCountableTopology F] :
    TensorTopologiesAgree (𝕜 := 𝕜) (E := E) (F := F) := by
  intro D
  refine ⟨fun hInd => ?_, projectiveDisk_imp_inductiveDisk⟩
  refine ⟨hInd.1, ?_⟩
  obtain ⟨V, hVbasis⟩ := Filter.exists_antitone_basis (𝓝 (0 : F))
  let S : ℕ → Set E := fun n => {x : E | ∀ y ∈ V n, x ⊗ₜ[𝕜] y ∈ D}
  have hcov : (⋃ n : ℕ, closure (S n)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, _, hn⟩ := hVbasis.toHasBasis.mem_iff.mp (hInd.2.1 x)
    exact ⟨n, subset_closure fun y hy => hn hy⟩
  have hnot_all_empty : ∃ n : ℕ, (interior (closure (S n))).Nonempty := by
    by_contra h
    push Not at h
    have hdense : Dense (⋂ n : ℕ, (closure (S n))ᶜ) := by
      refine dense_iInter_of_isOpen (fun n => isClosed_closure.isOpen_compl) (fun n => ?_)
      rw [Dense]
      intro x
      rw [closure_compl, h n, Set.compl_empty]
      trivial
    have hempty : (⋂ n : ℕ, (closure (S n))ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, hcov, Set.compl_univ]
    rw [hempty] at hdense
    exact Set.not_nonempty_empty (hdense.nonempty)
  obtain ⟨n, x₁, hx₁⟩ := hnot_all_empty
  have hmem_cl : x₁ ∈ closure (S n) := interior_subset hx₁
  obtain ⟨x₀, hx₀_int, hx₀_S⟩ := mem_closure_iff.mp hmem_cl _ isOpen_interior hx₁
  have hU₀ : {x : E | x₀ + x ∈ closure (S n)} ∈ 𝓝 (0 : E) := by
    have hcont : Continuous fun x : E => x₀ + x := continuous_const.add continuous_id
    have hcl_nhds : closure (S n) ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀_int
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hcl_nhds)
  refine ⟨(fun x : E => (3 : ℝ) • x) ⁻¹' {x : E | x₀ + x ∈ closure (S n)}, V n,
    preimage_smul_mem_nhds_zero hU₀ 3, hVbasis.mem n, ?_⟩
  intro x hx y hy
  have hx3 : x₀ + (3 : ℝ) • x ∈ closure (S n) := hx
  let W : Set E := {w : E | w ⊗ₜ[𝕜] y ∈ D}
  have hW : W ∈ 𝓝 (0 : E) := hInd.2.2 y
  have hWnhds : {u : E | x₀ + (3 : ℝ) • x - u ∈ W} ∈ 𝓝 (x₀ + (3 : ℝ) • x) := by
    have hcont : Continuous fun u : E => x₀ + (3 : ℝ) • x - u := continuous_const.sub continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (by simpa [sub_self] using hW)
  obtain ⟨u, huW, huS⟩ := mem_closure_iff_nhds.mp hx3 _ hWnhds
  have h1 : (x₀ + (3 : ℝ) • x - u) ⊗ₜ[𝕜] y ∈ D := huW
  have h2 : u ⊗ₜ[𝕜] y ∈ D := huS y hy
  have h3 : -(x₀ ⊗ₜ[𝕜] y) ∈ D := by
    have hneg := hInd.1.1 (-1 : ℝ) (by norm_num) (Set.smul_mem_smul_set (hx₀_S y hy))
    simpa using hneg
  have hconv : (1 / 3 : ℝ) • ((x₀ + (3 : ℝ) • x - u) ⊗ₜ[𝕜] y) +
      (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (u ⊗ₜ[𝕜] y) + (1 / 2 : ℝ) • (-(x₀ ⊗ₜ[𝕜] y))) ∈ D := by
    refine hInd.1.2 h1 (hInd.1.2 h2 h3 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 3 : ℝ) • ((x₀ + (3 : ℝ) • x - u) ⊗ₜ[𝕜] y) +
      (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (u ⊗ₜ[𝕜] y) + (1 / 2 : ℝ) • (-(x₀ ⊗ₜ[𝕜] y))) =
      x ⊗ₜ[𝕜] y := by
    rw [TensorProduct.sub_tmul, TensorProduct.add_tmul,
      ← (tmul_smul_real (𝕜 := 𝕜) 3 x y).1]
    module
  rwa [heq] at hconv

private lemma absorbent_of_inductiveDisk [ContinuousSMul ℝ E] [ContinuousSMul ℝ F]
    {D : Set (E ⊗[𝕜] F)} (hInd : InductiveDisk D) : Absorbent ℝ D := by
  have hmain : ∀ z : E ⊗[𝕜] F, ∀ᶠ c : ℝ in 𝓝 (0 : ℝ), c • z ∈ D := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      have h0D : (0 : E ⊗[𝕜] F) ∈ D := by
        have h0 := mem_of_mem_nhds (hInd.2.1 0)
        simpa using h0
      exact Filter.Eventually.of_forall fun c => by simpa using h0D
    | tmul x y =>
      have hcont : Continuous fun c : ℝ => c • y := continuous_id.smul continuous_const
      have hnhds : (fun c : ℝ => c • y) ⁻¹' {w : F | x ⊗ₜ[𝕜] w ∈ D} ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hInd.2.1 x)
      exact Filter.mem_of_superset hnhds fun c hc => by
        change c • (x ⊗ₜ[𝕜] y) ∈ D
        rw [(tmul_smul_real (𝕜 := 𝕜) c x y).2]
        exact hc
    | add z₁ z₂ ih₁ ih₂ =>
      rw [Metric.eventually_nhds_iff] at ih₁ ih₂ ⊢
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih₁
      obtain ⟨δ₂, hδ₂, h₂⟩ := ih₂
      refine ⟨min δ₁ δ₂ / 2, by positivity, fun c hc => ?_⟩
      have hc1 : dist (2 * c) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [Real.dist_eq, sub_zero] at hc
        have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
        linarith
      have hc2 : dist (2 * c) 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [Real.dist_eq, sub_zero] at hc
        have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
        linarith
      have hz1 : (2 * c) • z₁ ∈ D := h₁ hc1
      have hz2 : (2 * c) • z₂ ∈ D := h₂ hc2
      have hconv := hInd.1.2 hz1 hz2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have heq : (1 / 2 : ℝ) • ((2 * c) • z₁) + (1 / 2 : ℝ) • ((2 * c) • z₂) = c • (z₁ + z₂) := by
        rw [smul_smul, smul_smul, smul_add]
        have : (1 / 2 : ℝ) * (2 * c) = c := by ring
        rw [this]
      rwa [heq] at hconv
  rw [absorbent_iff_eventually_nhdsNE_zero]
  exact fun z => (hmain z).filter_mono nhdsWithin_le_nhds

private lemma seminorm_target_bound
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F]
    (hS : SeminormedTargetsAgree (𝕜 := 𝕜) (E := E) (F := F))
    (p : Seminorm ℝ (E ⊗[𝕜] F))
    (hL1 : ∀ x : E, {y : F | p (x ⊗ₜ[𝕜] y) ≤ 1} ∈ 𝓝 (0 : F))
    (hL2 : ∀ y : F, {x : E | p (x ⊗ₜ[𝕜] y) ≤ 1} ∈ 𝓝 (0 : E)) :
    ∃ (A : Set E) (B : Set F), A ∈ 𝓝 (0 : E) ∧ B ∈ 𝓝 (0 : F) ∧
      ∀ x ∈ A, ∀ y ∈ B, p (x ⊗ₜ[𝕜] y) < 1 := by
  let _ : SeminormedAddCommGroup (E ⊗[𝕜] F) := p.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (E ⊗[𝕜] F) :=
    { norm_smul_le := fun r z => le_of_eq (map_smul_eq_mul p r z) }
  have h1 : ∀ x : E, Continuous fun y : F => (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) := by
    intro x
    let f : F →ₗ[ℝ] (E ⊗[𝕜] F) :=
      { toFun := fun y => x ⊗ₜ[𝕜] y
        map_add' := fun y₁ y₂ => TensorProduct.tmul_add x y₁ y₂
        map_smul' := fun r y => (tmul_smul_real (𝕜 := 𝕜) r x y).2.symm }
    exact continuous_linear_of_bounded_nhds f (hL1 x) fun y hy => hy
  have h2 : ∀ y : F, Continuous fun x : E => (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) := by
    intro y
    let f : E →ₗ[ℝ] (E ⊗[𝕜] F) :=
      { toFun := fun x => x ⊗ₜ[𝕜] y
        map_add' := fun x₁ x₂ => TensorProduct.add_tmul x₁ x₂ y
        map_smul' := fun r x => (tmul_smul_real (𝕜 := 𝕜) r x y).1.symm }
    exact continuous_linear_of_bounded_nhds f (hL2 y) fun x hx => hx
  have hcont := hS (E ⊗[𝕜] F) (LinearMap.id : (E ⊗[𝕜] F) →ₗ[𝕜] (E ⊗[𝕜] F)) h1 h2
  have h0 : (0 : E) ⊗ₜ[𝕜] (0 : F) = (0 : E ⊗[𝕜] F) := by simp
  have hball : {z : E × F | p (z.1 ⊗ₜ[𝕜] z.2) < 1} ∈ 𝓝 ((0 : E), (0 : F)) := by
    have hpre := (hcont.continuousAt (x := ((0 : E), (0 : F)))).preimage_mem_nhds
      (show Metric.ball (0 : E ⊗[𝕜] F) 1 ∈ 𝓝 ((0 : E) ⊗ₜ[𝕜] (0 : F)) by
        rw [h0]; exact Metric.ball_mem_nhds 0 zero_lt_one)
    refine Filter.mem_of_superset hpre fun z hz => ?_
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hz
    exact hz
  rw [nhds_prod_eq] at hball
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hball
  exact ⟨A, B, hA, hB, fun x hx y hy => hAB (Set.mk_mem_prod hx hy)⟩

private lemma tensorTopologiesAgree_iff_seminormedTargetsAgree
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F] :
    TensorTopologiesAgree (𝕜 := 𝕜) (E := E) (F := F) ↔
      SeminormedTargetsAgree (𝕜 := 𝕜) (E := E) (F := F) := by
  constructor
  · intro hT G _ _ _ _ L hL1 hL2
    let D : Set (E ⊗[𝕜] F) := {z | ‖L z‖ ≤ 1}
    have hD_abs : AbsConvex ℝ D := by
      constructor
      · intro r hr
        rintro _ ⟨z, hz, rfl⟩
        simp only [D, Set.mem_ofPred_eq] at hz ⊢
        rw [L.map_smul_of_tower, norm_smul]
        calc ‖r‖ * ‖L z‖ ≤ 1 * 1 := mul_le_mul hr hz (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        simp only [D, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
        rw [map_add, L.map_smul_of_tower, L.map_smul_of_tower]
        calc ‖a • L z₁ + b • L z₂‖ ≤ ‖a • L z₁‖ + ‖b • L z₂‖ := norm_add_le _ _
          _ = a * ‖L z₁‖ + b * ‖L z₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := by gcongr
          _ = 1 := by linarith
    have hInd : InductiveDisk D := by
      refine ⟨hD_abs, ?_, ?_⟩
      · intro x
        have h0 : L (x ⊗ₜ[𝕜] (0 : F)) = 0 := by simp
        have hpre := (hL1 x).continuousAt.preimage_mem_nhds
          (show Metric.closedBall (0 : G) 1 ∈ 𝓝 (L (x ⊗ₜ[𝕜] (0 : F))) by
            rw [h0]; exact Metric.closedBall_mem_nhds 0 zero_lt_one)
        refine Filter.mem_of_superset hpre fun y hy => ?_
        simpa [D, Metric.mem_closedBall, dist_zero_right] using hy
      · intro y
        have h0 : L ((0 : E) ⊗ₜ[𝕜] y) = 0 := by simp
        have hpre := (hL2 y).continuousAt.preimage_mem_nhds
          (show Metric.closedBall (0 : G) 1 ∈ 𝓝 (L ((0 : E) ⊗ₜ[𝕜] y)) by
            rw [h0]; exact Metric.closedBall_mem_nhds 0 zero_lt_one)
        refine Filter.mem_of_superset hpre fun x hx => ?_
        simpa [D, Metric.mem_closedBall, dist_zero_right] using hx
    obtain ⟨_, A, B, hA, hB, hAB⟩ := (hT D).mp hInd
    exact continuous_bilinear_of_bounded_rect L hL1 hL2 hA hB hAB
  · intro hS D
    refine ⟨fun hInd => ?_, projectiveDisk_imp_inductiveDisk⟩
    refine ⟨hInd.1, ?_⟩
    have hAbs : Absorbent ℝ D := absorbent_of_inductiveDisk hInd
    let p : Seminorm ℝ (E ⊗[𝕜] F) := gaugeSeminorm hInd.1.1 hInd.1.2 hAbs
    have h1 : ∀ x : E, {y : F | p (x ⊗ₜ[𝕜] y) ≤ 1} ∈ 𝓝 (0 : F) := fun x =>
      Filter.mem_of_superset (hInd.2.1 x) fun y hy => gauge_le_one_of_mem hy
    have h2 : ∀ y : F, {x : E | p (x ⊗ₜ[𝕜] y) ≤ 1} ∈ 𝓝 (0 : E) := fun y =>
      Filter.mem_of_superset (hInd.2.2 y) fun x hx => gauge_le_one_of_mem hx
    obtain ⟨A, B, hA, hB, hAB⟩ := seminorm_target_bound hS p h1 h2
    have h0D : (0 : E ⊗[𝕜] F) ∈ D := by
      have h0 := mem_of_mem_nhds (hInd.2.1 0)
      simpa using h0
    exact ⟨A, B, hA, hB, fun x hx y hy =>
      setOfPred_gauge_lt_one_subset_self hInd.1.2 h0D hAbs (hAB x hx y hy)⟩

end General

section Counterexample

private abbrev L1 : Type := lp (fun _ : ℕ => ℝ) 1
private abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2
private abbrev Linf : Type := lp (fun _ : ℕ => ℝ) ⊤

private def c0Sub : Set (WeakDual ℝ L1) :=
  {φ | Tendsto (fun n : ℕ => φ (lp.single 1 n (1 : ℝ))) atTop (𝓝 0)}

private def MackeySet : Type :=
  {K : Set (WeakDual ℝ L1) // K ⊆ c0Sub ∧ IsCompact K ∧ AbsConvex ℝ K ∧ (0 : WeakDual ℝ L1) ∈ K}

private lemma mackeySet_bounded (K : MackeySet) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ ∈ K.1, ‖WeakDual.toStrongDual φ‖ ≤ M := by
  have hpt : ∀ y : L1, ∃ C : ℝ, ∀ φ : K.1, ‖(WeakDual.toStrongDual φ.1) y‖ ≤ C := by
    intro y
    have hcomp : IsCompact ((fun φ : WeakDual ℝ L1 => ‖φ y‖) '' K.1) :=
      K.2.2.1.image (WeakDual.eval_continuous y).norm
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall 0
    refine ⟨max C 0, fun φ => ?_⟩
    have hmem : ‖φ.1 y‖ ∈ Metric.closedBall (0 : ℝ) C := hC ⟨φ.1, φ.2, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hmem
    exact le_trans hmem (le_max_left _ _)
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun φ : K.1 => WeakDual.toStrongDual φ.1) hpt
  exact ⟨max M 0, le_max_right _ _, fun φ hφ => le_trans (hM ⟨φ, hφ⟩) (le_max_left _ _)⟩

private lemma mackeySet_bddAbove (K : MackeySet) (y : L1) :
    BddAbove ((fun φ : WeakDual ℝ L1 => |φ y|) '' K.1) := by
  obtain ⟨M, _, hM⟩ := mackeySet_bounded K
  refine ⟨M * ‖y‖, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  calc |φ y| = ‖(WeakDual.toStrongDual φ) y‖ := rfl
    _ ≤ ‖WeakDual.toStrongDual φ‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * ‖y‖ := by gcongr; exact hM φ hφ

private noncomputable def mackeySeminorm (K : MackeySet) : Seminorm ℝ L1 where
  toFun y := sSup ((fun φ : WeakDual ℝ L1 => |φ y|) '' K.1)
  map_zero' := by
    have hne : ((fun φ : WeakDual ℝ L1 => |φ 0|) '' K.1).Nonempty := ⟨0, ⟨0, K.2.2.2.2, by simp⟩⟩
    apply le_antisymm
    · exact csSup_le hne (by rintro _ ⟨φ, _, rfl⟩; simp)
    · exact le_csSup (mackeySet_bddAbove K 0) ⟨0, K.2.2.2.2, by simp⟩
  add_le' x y := by
    have hne : ((fun φ : WeakDual ℝ L1 => |φ (x + y)|) '' K.1).Nonempty :=
      ⟨0, ⟨0, K.2.2.2.2, by change |(0 : ℝ)| = 0; simp⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨φ, hφ, rfl⟩
    calc |φ (x + y)| = |φ x + φ y| := by rw [map_add]
      _ ≤ |φ x| + |φ y| := abs_add_le _ _
      _ ≤ sSup ((fun φ : WeakDual ℝ L1 => |φ x|) '' K.1) +
          sSup ((fun φ : WeakDual ℝ L1 => |φ y|) '' K.1) :=
        add_le_add (le_csSup (mackeySet_bddAbove K x) ⟨φ, hφ, rfl⟩)
          (le_csSup (mackeySet_bddAbove K y) ⟨φ, hφ, rfl⟩)
  neg' x := by
    congr 1
    ext r
    simp [map_neg, abs_neg]
  smul' c x := by
    have hset : ((fun φ : WeakDual ℝ L1 => |φ (c • x)|) '' K.1) =
        (fun t => |c| * t) '' ((fun φ : WeakDual ℝ L1 => |φ x|) '' K.1) := by
      ext r
      simp only [Set.mem_image, map_smul, smul_eq_mul, abs_mul]
      constructor
      · rintro ⟨φ, hφ, rfl⟩; exact ⟨|φ x|, ⟨φ, hφ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; exact ⟨φ, hφ, rfl⟩
    rw [hset, Real.norm_eq_abs]
    exact Real.sSup_smul_of_nonneg (abs_nonneg c) ((fun φ : WeakDual ℝ L1 => |φ x|) '' K.1)

private lemma mackeySeminorm_apply (K : MackeySet) (y : L1) :
    mackeySeminorm K y = sSup ((fun φ : WeakDual ℝ L1 => |φ y|) '' K.1) := rfl

private lemma le_mackeySeminorm (K : MackeySet) {φ : WeakDual ℝ L1} (hφ : φ ∈ K.1) (y : L1) :
    |φ y| ≤ mackeySeminorm K y :=
  le_csSup (mackeySet_bddAbove K y) ⟨φ, hφ, rfl⟩

private lemma mackeySeminorm_le_iff (K : MackeySet) (y : L1) {r : ℝ} (_hr : 0 ≤ r) :
    mackeySeminorm K y ≤ r ↔ ∀ φ ∈ K.1, |φ y| ≤ r := by
  constructor
  · intro h φ hφ
    exact le_trans (le_mackeySeminorm K hφ y) h
  · intro h
    refine csSup_le ⟨0, ⟨0, K.2.2.2.2, by change |(0 : ℝ)| = 0; simp⟩⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact h φ hφ

private lemma mackeySeminorm_le_norm (K : MackeySet) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : L1, mackeySeminorm K y ≤ M * ‖y‖ := by
  obtain ⟨M, hM0, hM⟩ := mackeySet_bounded K
  refine ⟨M, hM0, fun y => (mackeySeminorm_le_iff K y (by positivity)).mpr fun φ hφ => ?_⟩
  calc |φ y| = ‖(WeakDual.toStrongDual φ) y‖ := rfl
    _ ≤ ‖WeakDual.toStrongDual φ‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * ‖y‖ := by gcongr; exact hM φ hφ

private def L1Mackey : Type := L1

private def toL1 (y : L1Mackey) : L1 := y
private def ofL1 (y : L1) : L1Mackey := y

private noncomputable instance : AddCommGroup L1Mackey := inferInstanceAs (AddCommGroup L1)
private noncomputable instance : Module ℝ L1Mackey := inferInstanceAs (Module ℝ L1)

private noncomputable def mackeySeminorm' : SeminormFamily ℝ L1Mackey MackeySet :=
  fun K => mackeySeminorm K

private noncomputable instance : TopologicalSpace L1Mackey :=
  (SeminormFamily.moduleFilterBasis mackeySeminorm').topology

private lemma mackey_withSeminorms' :
    WithSeminorms (E := L1Mackey) mackeySeminorm' :=
  ⟨rfl⟩

private instance : IsTopologicalAddGroup L1Mackey := mackey_withSeminorms'.topologicalAddGroup
private instance : ContinuousSMul ℝ L1Mackey := mackey_withSeminorms'.continuousSMul
private instance : LocallyConvexSpace ℝ L1Mackey := mackey_withSeminorms'.toLocallyConvexSpace

private noncomputable def coordCLM (n : ℕ) : StrongDual ℝ L1 :=
  LinearMap.mkContinuous
    { toFun := fun y => y n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun y => by
      change |y n| ≤ 1 * ‖y‖
      simpa [one_mul] using lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) y n)

private lemma coordCLM_apply (n : ℕ) (y : L1) : coordCLM n y = y n := rfl

private lemma coordCLM_mem_c0 (n : ℕ) : StrongDual.toWeakDual (coordCLM n) ∈ c0Sub := by
  refine tendsto_atTop_of_eventually_const (i₀ := n + 1) ?_
  intro k hk
  change (lp.single 1 k (1 : ℝ) : L1) n = 0
  rw [lp.single_apply]
  exact Pi.single_eq_of_ne (M := fun _ : ℕ => ℝ) (by omega) (1 : ℝ)

private instance : T2Space L1Mackey := by
  rw [t2Space_iff_disjoint_nhds]
  intro y₁ y₂ hne
  have hdiff : toL1 (y₁ - y₂) ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  have hex : ∃ n : ℕ, (toL1 (y₁ - y₂)) n ≠ 0 := by
    by_contra h
    push Not at h
    exact hdiff (lp.ext (funext h))
  obtain ⟨n, hn⟩ := hex
  let ψ : WeakDual ℝ L1 := StrongDual.toWeakDual (coordCLM n)
  let Kset : Set (WeakDual ℝ L1) := (fun t : ℝ => t • ψ) '' Set.Icc (-1 : ℝ) 1
  have hKsub : Kset ⊆ c0Sub := by
    rintro _ ⟨t, _, rfl⟩
    have hψ : Tendsto (fun k : ℕ => ψ (lp.single 1 k (1 : ℝ))) atTop (𝓝 0) := coordCLM_mem_c0 n
    change Tendsto (fun k : ℕ => t * ψ (lp.single 1 k (1 : ℝ))) atTop (𝓝 0)
    simpa [mul_zero] using hψ.const_mul t
  have hKcomp : IsCompact Kset :=
    isCompact_Icc.image (continuous_id.smul continuous_const)
  have hKabs : AbsConvex ℝ Kset := by
    constructor
    · intro r hr
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨r * t, ?_, by dsimp only; rw [smul_smul]⟩
      rw [Set.mem_Icc] at ht ⊢
      rw [Real.norm_eq_abs, abs_le] at hr
      constructor <;> nlinarith
    · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
      refine ⟨a * t₁ + b * t₂, ?_, by dsimp only; rw [add_smul, smul_smul, smul_smul]⟩
      rw [Set.mem_Icc] at ht₁ ht₂ ⊢
      constructor <;> nlinarith
  have hK0 : (0 : WeakDual ℝ L1) ∈ Kset := ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ ψ⟩
  let K : MackeySet := ⟨Kset, hKsub, hKcomp, hKabs, hK0⟩
  let r : ℝ := |(toL1 (y₁ - y₂)) n|
  have hr : 0 < r := abs_pos.mpr hn
  have hge : r ≤ mackeySeminorm' K (y₁ - y₂) := by
    have h1 : ψ ∈ K.1 := ⟨1, ⟨by norm_num, by norm_num⟩, one_smul ℝ ψ⟩
    change r ≤ mackeySeminorm K (toL1 (y₁ - y₂))
    simpa [ψ, coordCLM_apply, r] using le_mackeySeminorm K h1 (toL1 (y₁ - y₂))
  have hball0 : {u : L1Mackey | mackeySeminorm' K u < r / 2} ∈ 𝓝 (0 : L1Mackey) := by
    rw [mackey_withSeminorms'.hasBasis_zero_ball.mem_iff]
    refine ⟨({K}, r / 2), half_pos hr, fun u hu => ?_⟩
    simpa [Seminorm.mem_ball_zero, Finset.sup_singleton] using hu
  have hU1 : (fun u : L1Mackey => u - y₁) ⁻¹' {u : L1Mackey | mackeySeminorm' K u < r / 2} ∈ 𝓝 y₁ :=
    ((continuous_sub_right y₁).continuousAt (x := y₁)).preimage_mem_nhds
      (by simpa [sub_self] using hball0)
  have hU2 : (fun u : L1Mackey => u - y₂) ⁻¹' {u : L1Mackey | mackeySeminorm' K u < r / 2} ∈ 𝓝 y₂ :=
    ((continuous_sub_right y₂).continuousAt (x := y₂)).preimage_mem_nhds
      (by simpa [sub_self] using hball0)
  rw [Filter.disjoint_iff]
  refine ⟨_, hU1, _, hU2, Set.disjoint_iff.mpr fun u ⟨hu1, hu2⟩ => ?_⟩
  have htri : mackeySeminorm' K (y₁ - y₂) ≤
      mackeySeminorm' K (u - y₁) + mackeySeminorm' K (u - y₂) := by
    have heq : y₁ - y₂ = -(u - y₁) + (u - y₂) := by abel
    rw [heq]
    calc mackeySeminorm' K (-(u - y₁) + (u - y₂))
        ≤ mackeySeminorm' K (-(u - y₁)) + mackeySeminorm' K (u - y₂) := map_add_le_add _ _ _
      _ = mackeySeminorm' K (u - y₁) + mackeySeminorm' K (u - y₂) := by rw [map_neg_eq_map]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu1 hu2
  linarith

private lemma linear_mem_span_of_ker_le {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ {m : ℕ} (f : Fin m → V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] ℝ),
      (∀ v : V, (∀ i, f i v = 0) → g v = 0) →
      ∃ c : Fin m → ℝ, ∀ v : V, g v = ∑ i, c i * f i v
  | 0, _, g, h =>
    ⟨Fin.elim0, fun v => by simpa using h v (fun i => Fin.elim0 i)⟩
  | m + 1, f, g, h => by
    by_cases hdep : ∀ v : V, (∀ i : Fin m, f i.succ v = 0) → f 0 v = 0
    · obtain ⟨c, hc⟩ := linear_mem_span_of_ker_le (fun i : Fin m => f i.succ) g
        (fun v hv => h v (Fin.cases (hdep v hv) hv))
      refine ⟨Fin.cons 0 c, fun v => ?_⟩
      rw [Fin.sum_univ_succ]
      simp [hc v]
    · push Not at hdep
      obtain ⟨v₀, hv₀, hf₀⟩ := hdep
      let c₀ : ℝ := g v₀ / f 0 v₀
      let g' : V →ₗ[ℝ] ℝ := g - c₀ • f 0
      have hg' : ∀ v : V, (∀ i : Fin m, f i.succ v = 0) → g' v = 0 := by
        intro v hv
        let w : V := v - (f 0 v / f 0 v₀) • v₀
        have hw : ∀ i : Fin (m + 1), f i w = 0 := by
          refine Fin.cases ?_ (fun i => ?_)
          · simp only [w, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hf₀, sub_self]
          · simp only [w, map_sub, map_smul, smul_eq_mul, hv i, hv₀ i, mul_zero, sub_self]
        have hgw : g w = 0 := h w hw
        simp only [w, map_sub, map_smul, smul_eq_mul] at hgw
        simp only [g', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c₀]
        have : g v = f 0 v / f 0 v₀ * g v₀ := sub_eq_zero.mp hgw
        rw [this]
        ring
      obtain ⟨c, hc⟩ := linear_mem_span_of_ker_le (fun i : Fin m => f i.succ) g' hg'
      refine ⟨Fin.cons c₀ c, fun v => ?_⟩
      rw [Fin.sum_univ_succ]
      have hsub := hc v
      simp only [g', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hsub
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith

private lemma weakDual_clm_eq_eval (g : WeakDual ℝ L1 →L[ℝ] ℝ) :
    ∃ y : L1, ∀ φ : WeakDual ℝ L1, g φ = φ y := by
  have hcont : Continuous (normSeminorm ℝ ℝ |>.comp g.toLinearMap) :=
    continuous_norm.comp g.continuous
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (WeakDual.withSeminorms ℝ L1) _ hcont
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let f : Fin (Fintype.card s) → WeakDual ℝ L1 →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun φ => φ (e i).1
      map_add' := fun φ₁ φ₂ => rfl
      map_smul' := fun r φ => rfl }
  have hker : ∀ φ : WeakDual ℝ L1, (∀ i, f i φ = 0) → g.toLinearMap φ = 0 := by
    intro φ hφ
    have hsup : (s.sup (WeakDual.seminormFamily ℝ L1)) φ = 0 := by
      have h0 : ∀ y ∈ s, φ y = 0 := fun y hy => by
        have := hφ (e.symm ⟨y, hy⟩)
        simpa [f] using this
      clear hφ f e hC hcont g
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert y s _ ih =>
        rw [Finset.sup_insert, Seminorm.sup_apply,
          ih (fun z hz => h0 z (Finset.mem_insert_of_mem hz))]
        simp [WeakDual.seminormFamily_apply, h0 y (Finset.mem_insert_self _ _)]
    have hle := hC φ
    simp only [Seminorm.comp_apply, coe_normSeminorm, smul_apply,
      NNReal.smul_def, smul_eq_mul, hsup, mul_zero] at hle
    exact norm_le_zero_iff.mp hle
  obtain ⟨c, hc⟩ := linear_mem_span_of_ker_le f g.toLinearMap hker
  refine ⟨∑ i : Fin (Fintype.card s), c i • (e i).1, fun φ => ?_⟩
  rw [show g φ = g.toLinearMap φ from rfl, hc φ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

private lemma mem_mackeySet_of_le (K : MackeySet) (ψ : WeakDual ℝ L1)
    (hψ : ∀ y : L1, |ψ y| ≤ mackeySeminorm K y) : ψ ∈ K.1 := by
  have _ : LocallyConvexSpace ℝ (WeakDual ℝ L1) :=
    (WeakDual.withSeminorms ℝ L1).toLocallyConvexSpace
  by_contra hnot
  obtain ⟨g, u, v, hgu, huv, hgv⟩ :=
    geometric_hahn_banach_compact_closed K.2.2.2.1.2 K.2.2.1 (convex_singleton ψ)
      isClosed_singleton (Set.disjoint_singleton_right.mpr hnot)
  obtain ⟨y, hy⟩ := weakDual_clm_eq_eval g
  have h0u : 0 < u := by
    have := hgu 0 K.2.2.2.2
    rw [hy] at this
    exact this
  have hle : mackeySeminorm K y ≤ u := by
    refine (mackeySeminorm_le_iff K y h0u.le).mpr fun φ hφ => ?_
    rw [abs_le]
    refine ⟨?_, le_of_lt (by simpa [hy] using hgu φ hφ)⟩
    have hneg : -φ ∈ K.1 := by
      have := K.2.2.2.1.1 (-1 : ℝ) (by norm_num) (Set.smul_mem_smul_set hφ)
      simpa using this
    have hlt := hgu (-φ) hneg
    rw [hy] at hlt
    change -(φ y) < u at hlt
    linarith
  have hlt : u < |ψ y| := by
    have hv : v < ψ y := by simpa [hy] using hgv ψ rfl
    calc u < v := huv
      _ < ψ y := hv
      _ ≤ |ψ y| := le_abs_self _
  linarith [hψ y]

private lemma mackeySet_finset_sum_bound (s : Finset MackeySet) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : MackeySet, ∀ y : L1, C * (s.sup mackeySeminorm) y ≤ mackeySeminorm K y := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨⟨{0}, ?_, isCompact_singleton, ?_, rfl⟩, fun y => ?_⟩
    · rintro _ rfl
      change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)
      exact tendsto_const_nhds
    · exact ⟨balanced_zero, convex_singleton 0⟩
    · simp only [Finset.sup_empty, Seminorm.bot_eq_zero, zero_apply, mul_zero]
      exact apply_nonneg _ _
  | @insert K₁ s hK₁ ih =>
    obtain ⟨K₂, hK₂⟩ := ih
    let Kset : Set (WeakDual ℝ L1) := (C • K₁.1) + K₂.1
    have hKsub : Kset ⊆ c0Sub := by
      rintro _ ⟨a, ⟨φ₁, hφ₁, rfl⟩, φ₂, hφ₂, rfl⟩
      have h1 : Tendsto (fun n : ℕ => C * φ₁ (lp.single 1 n (1 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (K₁.2.1 hφ₁).const_mul C
      have h2 : Tendsto (fun n : ℕ => φ₂ (lp.single 1 n (1 : ℝ))) atTop (𝓝 0) := K₂.2.1 hφ₂
      change Tendsto (fun n : ℕ => C * φ₁ (lp.single 1 n (1 : ℝ)) + φ₂ (lp.single 1 n (1 : ℝ)))
        atTop (𝓝 0)
      simpa [add_zero] using h1.add h2
    have hKcomp : IsCompact Kset := (K₁.2.2.1.smul C).add K₂.2.2.1
    have hKabs : AbsConvex ℝ Kset := by
      constructor
      · exact (K₁.2.2.2.1.1.smul C).add K₂.2.2.2.1.1
      · exact (K₁.2.2.2.1.2.smul C).add K₂.2.2.2.1.2
    have hK0 : (0 : WeakDual ℝ L1) ∈ Kset :=
      ⟨0, ⟨0, K₁.2.2.2.2, smul_zero C⟩, 0, K₂.2.2.2.2, add_zero 0⟩
    refine ⟨⟨Kset, hKsub, hKcomp, hKabs, hK0⟩, fun y => ?_⟩
    rw [Finset.sup_insert, Seminorm.sup_apply, mul_max_of_nonneg _ _ hC]
    refine max_le ?_ ?_
    · have hle : C * mackeySeminorm K₁ y ≤ mackeySeminorm ⟨Kset, hKsub, hKcomp, hKabs, hK0⟩ y := by
        by_cases hC0 : C = 0
        · simp [hC0, apply_nonneg]
        · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
          rw [← le_div_iff₀' hCpos]
          refine (mackeySeminorm_le_iff K₁ y (div_nonneg (apply_nonneg _ _) hC)).mpr fun φ hφ => ?_
          rw [le_div_iff₀' hCpos]
          have hmem : C • φ ∈ Kset := ⟨C • φ, ⟨φ, hφ, rfl⟩, 0, K₂.2.2.2.2, add_zero _⟩
          have hle' := le_mackeySeminorm ⟨Kset, hKsub, hKcomp, hKabs, hK0⟩ hmem y
          change |C * φ y| ≤ _ at hle'
          rwa [abs_mul, abs_of_nonneg hC] at hle'
      exact hle
    · refine le_trans (hK₂ y) ?_
      refine (mackeySeminorm_le_iff K₂ y (apply_nonneg _ _)).mpr fun φ hφ => ?_
      have hmem : φ ∈ Kset := ⟨0, ⟨0, K₁.2.2.2.2, smul_zero C⟩, φ, hφ, zero_add _⟩
      exact le_mackeySeminorm ⟨Kset, hKsub, hKcomp, hKabs, hK0⟩ hmem y

private lemma mackey_ball_mem_nhds (K : MackeySet) :
    {y : L1Mackey | mackeySeminorm' K y ≤ 1} ∈ 𝓝 (0 : L1Mackey) := by
  rw [mackey_withSeminorms'.hasBasis_zero_ball.mem_iff]
  refine ⟨({K}, 1), zero_lt_one, fun y hy => ?_⟩
  simp only [Seminorm.mem_ball_zero, Finset.sup_singleton] at hy
  exact le_of_lt hy

private lemma mackeySeminorm'_finset_sup (s : Finset MackeySet) (y : L1) :
    (s.sup mackeySeminorm') (ofL1 y) = (s.sup mackeySeminorm) y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert K s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Seminorm.sup_apply, Seminorm.sup_apply, ih]
    rfl

private lemma mackey_continuous_dual_mem_c0 (φ : L1Mackey →ₗ[ℝ] ℝ)
    (hφ : Continuous φ) :
    ∃ ψ : WeakDual ℝ L1, ψ ∈ c0Sub ∧ ∀ y : L1, φ (ofL1 y) = ψ y := by
  have hcont : Continuous (normSeminorm ℝ ℝ |>.comp φ) := continuous_norm.comp hφ
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous mackey_withSeminorms' _ hcont
  obtain ⟨K, hK⟩ := mackeySet_finset_sum_bound s (C : ℝ) C.coe_nonneg
  have hbound : ∀ y : L1, |φ (ofL1 y)| ≤ mackeySeminorm K y := fun y => by
    have h1 : |φ (ofL1 y)| ≤ (C : ℝ) * (s.sup mackeySeminorm') (ofL1 y) := by
      simpa [Seminorm.comp_apply, NNReal.smul_def] using hC (ofL1 y)
    rw [mackeySeminorm'_finset_sup] at h1
    exact le_trans h1 (hK y)
  obtain ⟨M, hM0, hM⟩ := mackeySeminorm_le_norm K
  let φ1 : L1 →ₗ[ℝ] ℝ :=
    { toFun := fun y => φ (ofL1 y)
      map_add' := fun y₁ y₂ => φ.map_add (ofL1 y₁) (ofL1 y₂)
      map_smul' := fun r y => φ.map_smul r (ofL1 y) }
  let ψ_strong : StrongDual ℝ L1 :=
    φ1.mkContinuous M (fun y => le_trans (hbound y) (hM y))
  let ψ : WeakDual ℝ L1 := StrongDual.toWeakDual ψ_strong
  have hψK : ψ ∈ K.1 := mem_mackeySet_of_le K ψ (fun y => hbound y)
  exact ⟨ψ, K.2.1 hψK, fun _ => rfl⟩

private noncomputable def mackeySetOfL2Map (T : L2 → WeakDual ℝ L1)
    (hTc0 : ∀ x : L2, T x ∈ c0Sub)
    (hT_lin : ∀ x₁ x₂ : L2, T (x₁ + x₂) = T x₁ + T x₂)
    (hT_smul : ∀ (r : ℝ) (x : L2), T (r • x) = r • T x)
    (hT_cont : ∀ y : L1, Continuous fun x : L2 => T x y) :
    {K : MackeySet // ∀ x : L2, ‖x‖ ≤ 1 → T x ∈ K.1} := by
  let Φ : WeakDual ℝ L2 → WeakDual ℝ L1 := fun x' =>
    T ((InnerProductSpace.toDual ℝ L2).symm (WeakDual.toStrongDual x'))
  have hΦ_cont : Continuous Φ := by
    refine WeakDual.continuous_of_continuous_eval fun y => ?_
    let g_lin : L2 →ₗ[ℝ] ℝ :=
      { toFun := fun x => T x y
        map_add' := fun x₁ x₂ => by rw [hT_lin]; rfl
        map_smul' := fun r x => by simp only [RingHom.id_apply]; rw [hT_smul]; rfl }
    let g_clm : StrongDual ℝ L2 := ⟨g_lin, hT_cont y⟩
    let v : L2 := (InnerProductSpace.toDual ℝ L2).symm g_clm
    have heq : (fun x' : WeakDual ℝ L2 => Φ x' y) = fun x' : WeakDual ℝ L2 => x' v := by
      ext x'
      change g_clm ((InnerProductSpace.toDual ℝ L2).symm (WeakDual.toStrongDual x')) = x' v
      have hv : g_clm = InnerProductSpace.toDual ℝ L2 v := by simp [v]
      rw [hv, InnerProductSpace.toDual_apply_apply, real_inner_comm,
        InnerProductSpace.toDual_symm_apply]
      rfl
    change Continuous (fun x' : WeakDual ℝ L2 => Φ x' y)
    rw [heq]
    exact WeakDual.eval_continuous v
  let B2 : Set (WeakDual ℝ L2) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ L2) 1
  have hB2_comp : IsCompact B2 := WeakDual.isCompact_closedBall (0 : StrongDual ℝ L2) 1
  let Kset : Set (WeakDual ℝ L1) := Φ '' B2
  have hKsub : Kset ⊆ c0Sub := by
    rintro _ ⟨x', _, rfl⟩
    exact hTc0 _
  have hKcomp : IsCompact Kset := hB2_comp.image hΦ_cont
  have hKabs : AbsConvex ℝ Kset := by
    constructor
    · intro r hr
      rintro _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨r • x', ?_, ?_⟩
      · simp only [B2, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hx' ⊢
        change ‖r • WeakDual.toStrongDual x'‖ ≤ 1
        rw [norm_smul]
        calc ‖r‖ * ‖WeakDual.toStrongDual x'‖ ≤ 1 * 1 :=
              mul_le_mul hr hx' (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · simp only [Φ]
        change T ((InnerProductSpace.toDual ℝ L2).symm (r • WeakDual.toStrongDual x')) = _
        rw [map_smul, hT_smul]
    · rintro _ ⟨x₁', hx₁', rfl⟩ _ ⟨x₂', hx₂', rfl⟩ a b ha hb hab
      refine ⟨a • x₁' + b • x₂', ?_, ?_⟩
      · simp only [B2, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hx₁' hx₂' ⊢
        change ‖a • WeakDual.toStrongDual x₁' + b • WeakDual.toStrongDual x₂'‖ ≤ 1
        calc ‖a • WeakDual.toStrongDual x₁' + b • WeakDual.toStrongDual x₂'‖
            ≤ ‖a • WeakDual.toStrongDual x₁'‖ + ‖b • WeakDual.toStrongDual x₂'‖ := norm_add_le _ _
          _ = a * ‖WeakDual.toStrongDual x₁'‖ + b * ‖WeakDual.toStrongDual x₂'‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := by gcongr
          _ = 1 := by linarith
      · simp only [Φ]
        change T ((InnerProductSpace.toDual ℝ L2).symm
          (a • WeakDual.toStrongDual x₁' + b • WeakDual.toStrongDual x₂')) = _
        rw [map_add, map_smul, map_smul, hT_lin, hT_smul, hT_smul]
  have hK0 : (0 : WeakDual ℝ L1) ∈ Kset := by
    refine ⟨0, by simp [B2], ?_⟩
    simp only [Φ]
    have h0 : T 0 = 0 := by
      have := hT_smul 0 0
      simpa using this
    simp [h0]
  refine ⟨⟨Kset, hKsub, hKcomp, hKabs, hK0⟩, fun x hx => ?_⟩
  have hx' : StrongDual.toWeakDual (InnerProductSpace.toDual ℝ L2 x) ∈ B2 := by
    simp only [B2, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ L2 x‖ ≤ 1
    rwa [LinearIsometryEquiv.norm_map]
  exact ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ L2 x), hx', by simp [Φ]⟩

private lemma scalarFormsAgree_L2_L1mackey :
    ScalarFormsAgree (𝕜 := ℝ) (E := L2) (F := L1Mackey) := by
  intro L hL1 hL2
  have hdual : ∀ x : L2, ∃ ψ : WeakDual ℝ L1, ψ ∈ c0Sub ∧
      ∀ y : L1, L (x ⊗ₜ[ℝ] ofL1 y) = ψ y := by
    intro x
    let φ : L1Mackey →ₗ[ℝ] ℝ :=
      { toFun := fun y => L (x ⊗ₜ[ℝ] y)
        map_add' := fun y₁ y₂ => by rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun r y => by
          simp only [RingHom.id_apply]
          rw [TensorProduct.tmul_smul, map_smul] }
    exact mackey_continuous_dual_mem_c0 φ (hL1 x)
  choose T hTc0 hTeq using hdual
  have hT_lin : ∀ x₁ x₂ : L2, T (x₁ + x₂) = T x₁ + T x₂ := by
    intro x₁ x₂
    refine DFunLike.ext _ _ fun y => ?_
    change T (x₁ + x₂) y = T x₁ y + T x₂ y
    rw [← hTeq, ← hTeq, ← hTeq, TensorProduct.add_tmul, map_add]
  have hT_smul : ∀ (r : ℝ) (x : L2), T (r • x) = r • T x := by
    intro r x
    refine DFunLike.ext _ _ fun y => ?_
    change T (r • x) y = r * T x y
    rw [← hTeq, ← hTeq, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
  have hT_cont : ∀ y : L1, Continuous fun x : L2 => T x y := fun y => by
    have : (fun x : L2 => T x y) = fun x : L2 => L (x ⊗ₜ[ℝ] ofL1 y) :=
      funext fun x => (hTeq x y).symm
    rw [this]
    exact hL2 (ofL1 y)
  obtain ⟨K, hKmem⟩ := mackeySetOfL2Map T hTc0 hT_lin hT_smul hT_cont
  have hA : Metric.closedBall (0 : L2) 1 ∈ 𝓝 (0 : L2) :=
    Metric.closedBall_mem_nhds 0 zero_lt_one
  have hB : {y : L1Mackey | mackeySeminorm' K y ≤ 1} ∈ 𝓝 (0 : L1Mackey) :=
    mackey_ball_mem_nhds K
  refine continuous_bilinear_of_bounded_rect L hL1 hL2 hA hB ?_
  intro x hx y hy
  change ‖L (x ⊗ₜ[ℝ] ofL1 (toL1 y))‖ ≤ 1
  rw [hTeq x (toL1 y)]
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact le_trans (le_mackeySeminorm K (hKmem x hx) (toL1 y)) hy

private lemma l1_summable (y : L1) : Summable (fun k : ℕ => y k) := by
  have h := lp.memℓp y
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)] at h
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  exact Summable.of_norm h

private lemma l1_tsum_norm_le (y : L1) : |∑' k : ℕ, y k| ≤ ‖y‖ := by
  have hsum : Summable (fun k : ℕ => ‖y k‖) := by
    have h := lp.memℓp y
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)] at h
    simpa using h
  have hnorm : ‖y‖ = ∑' k : ℕ, ‖y k‖ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp
  rw [hnorm]
  exact le_trans (norm_tsum_le_tsum_norm hsum) (le_refl _)

private lemma l1_finset_sum_le (y : L1) (n : ℕ) : |∑ k ∈ Finset.range n, y k| ≤ ‖y‖ := by
  have hsum : Summable (fun k : ℕ => ‖y k‖) := by
    have h := lp.memℓp y
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)] at h
    simpa using h
  have hnorm : ‖y‖ = ∑' k : ℕ, ‖y k‖ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp
  rw [hnorm]
  calc |∑ k ∈ Finset.range n, y k| ≤ ∑ k ∈ Finset.range n, |y k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range n, ‖y k‖ := rfl
    _ ≤ ∑' k : ℕ, ‖y k‖ := hsum.sum_le_tsum _ (fun _ _ => norm_nonneg _)

private noncomputable def partialSumCLM (n : ℕ) : StrongDual ℝ L1 :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑ k ∈ Finset.range n, y k
      map_add' := fun y₁ y₂ => by
        simp only [lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
    1 (fun y => by simpa [one_mul] using l1_finset_sum_le y n)

private noncomputable def totalSumCLM : StrongDual ℝ L1 :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' k : ℕ, y k
      map_add' := fun y₁ y₂ => by
        simp only [lp.coeFn_add, Pi.add_apply]
        exact (l1_summable y₁).tsum_add (l1_summable y₂)
      map_smul' := fun r y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left }
    1 (fun y => by simpa [one_mul] using l1_tsum_norm_le y)

private lemma partialSumCLM_norm_le (n : ℕ) : ‖partialSumCLM n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma partialSumCLM_single (n k : ℕ) :
    partialSumCLM n (lp.single 1 k (1 : ℝ)) = if k < n then 1 else 0 := by
  change ∑ j ∈ Finset.range n, (lp.single 1 k (1 : ℝ)) j = if k < n then 1 else 0
  simp only [lp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_range.mpr h) hk
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≠ k := by
      intro hEq
      subst hEq
      exact h (Finset.mem_range.mp hj)
    exact Pi.single_eq_of_ne (M := fun _ : ℕ => ℝ) hjk (1 : ℝ)

private lemma totalSumCLM_single (k : ℕ) :
    totalSumCLM (lp.single 1 k (1 : ℝ)) = 1 := by
  change ∑' j : ℕ, (lp.single 1 k (1 : ℝ)) j = 1
  simp only [lp.single_apply]
  rw [tsum_eq_single k]
  · simp
  · intro j hjk; simp [hjk]

private lemma tendsto_partialSumCLM :
    Tendsto (fun n : ℕ => StrongDual.toWeakDual (partialSumCLM n)) atTop
      (𝓝 (StrongDual.toWeakDual totalSumCLM)) := by
  rw [← tendsto_sub_nhds_zero_iff, (WeakDual.withSeminorms ℝ L1).hasBasis_zero_ball.tendsto_right_iff]
  rintro ⟨s, r⟩ hr
  have hpt : ∀ y ∈ s, ∀ᶠ n in atTop, ‖(StrongDual.toWeakDual (partialSumCLM n) -
      StrongDual.toWeakDual totalSumCLM) y‖ < r := by
    intro y _
    have ht := (l1_summable y).hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun n : ℕ => partialSumCLM n y - totalSumCLM y) atTop (𝓝 0) := by
      have := ht.sub (tendsto_const_nhds (x := ∑' k : ℕ, y k))
      rwa [sub_self] at this
    exact (Metric.tendsto_nhds.mp hsub r hr).mono fun n hn => by
      change |partialSumCLM n y - totalSumCLM y| < r
      simpa [dist_zero_right] using hn
  refine ((Filter.eventually_all_finset s).mpr hpt).mono fun n hn => ?_
  rw [Seminorm.mem_ball_zero]
  have hrpos : 0 < r := hr
  clear hr hpt
  classical
  induction s using Finset.induction with
  | empty => simpa using hrpos
  | insert y s _ ih =>
    rw [Finset.sup_insert, Seminorm.sup_apply]
    exact max_lt (hn y (Finset.mem_insert_self _ _)) (ih fun z hz => hn z (Finset.mem_insert_of_mem hz))

private lemma l2_sq_summable (x : L2) : Summable (fun n : ℕ => (x n) ^ 2) := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h
  simpa [Real.rpow_two] using h

private lemma l2_coord_le_norm (x : L2) (n : ℕ) : |x n| ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x n

private noncomputable def counterexampleBilin : (L2 ⊗[ℝ] L1Mackey) →ₗ[ℝ] Linf :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y =>
            ⟨fun n => x n * partialSumCLM n (toL1 y), memℓp_infty_iff.mpr <| by
              refine ⟨‖x‖ * ‖toL1 y‖, ?_⟩
              rintro _ ⟨n, rfl⟩
              dsimp only
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (l2_coord_le_norm x n) (l1_finset_sum_le (toL1 y) n)
                (abs_nonneg _) (norm_nonneg _)⟩
          map_add' := fun y₁ y₂ => by
            ext n
            change x n * partialSumCLM n (toL1 y₁ + toL1 y₂) =
              x n * partialSumCLM n (toL1 y₁) + x n * partialSumCLM n (toL1 y₂)
            rw [map_add, mul_add]
          map_smul' := fun r y => by
            ext n
            change x n * partialSumCLM n (r • toL1 y) = r * (x n * partialSumCLM n (toL1 y))
            rw [map_smul, smul_eq_mul]; ring }
      map_add' := fun x₁ x₂ => by
        ext y n; simp [add_mul]; rfl
      map_smul' := fun r x => by
        ext y n; simp [mul_assoc] }

private lemma counterexampleBilin_apply (x : L2) (y : L1Mackey) (n : ℕ) :
    (counterexampleBilin (x ⊗ₜ[ℝ] y)) n = x n * partialSumCLM n (toL1 y) := rfl

private noncomputable def mackeySetOfL2 (x : L2) :
    {K : MackeySet // ∀ n : ℕ, StrongDual.toWeakDual (x n • partialSumCLM n) ∈ K.1} := by
  let a : ℕ → ℝ := fun k => Real.sqrt (∑' m : ℕ, (x (k + 1 + m)) ^ 2)
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have htail : Tendsto (fun k : ℕ => ∑' m : ℕ, (x (k + 1 + m)) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ∑' m : ℕ, (x (m + N)) ^ 2) atTop (𝓝 0) := by
        have hsum := (l2_sq_summable x).hasSum
        have hsub : Tendsto (fun N : ℕ => (∑' n : ℕ, (x n) ^ 2) - ∑ n ∈ Finset.range N, (x n) ^ 2)
            atTop (𝓝 0) := by
          have h := (tendsto_const_nhds (x := ∑' n : ℕ, (x n) ^ 2)).sub hsum.tendsto_sum_nat
          rwa [sub_self] at h
        refine hsub.congr fun N => ?_
        have hsplit := (l2_sq_summable x).sum_add_tsum_nat_add N
        linarith
      have hcomp := h1.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun k => ?_
      change ∑' m : ℕ, (x (m + (k + 1))) ^ 2 = ∑' m : ℕ, (x (k + 1 + m)) ^ 2
      congr 1; ext m; rw [add_comm m (k + 1)]
    simpa [a] using htail.sqrt
  have ha_bound : ∀ k n : ℕ, k < n → |x n| ≤ a k := by
    intro k n hkn
    have hsq : (x n) ^ 2 ≤ ∑' m : ℕ, (x (k + 1 + m)) ^ 2 := by
      have hsum_shift : Summable (fun m : ℕ => (x (k + 1 + m)) ^ 2) :=
        (l2_sq_summable x).comp_injective (add_right_injective (k + 1))
      have hle := hsum_shift.le_tsum (n - (k + 1)) (fun _ _ => sq_nonneg _)
      have heq : k + 1 + (n - (k + 1)) = n := by omega
      rwa [heq] at hle
    calc |x n| = Real.sqrt ((x n) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑' m : ℕ, (x (k + 1 + m)) ^ 2) := Real.sqrt_le_sqrt hsq
  let Kset : Set (WeakDual ℝ L1) :=
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ L1) ‖x‖) ∩
    ⋂ k : ℕ, {φ : WeakDual ℝ L1 | |φ (lp.single 1 k (1 : ℝ))| ≤ a k}
  have hKsub : Kset ⊆ c0Sub := by
    intro φ hφ
    have hle : ∀ k : ℕ, ‖φ (lp.single 1 k (1 : ℝ))‖ ≤ a k := fun k =>
      Set.mem_iInter.mp hφ.2 k
    exact squeeze_zero_norm hle ha_tendsto
  have hKclosed : IsClosed Kset := by
    refine (WeakDual.isClosed_closedBall 0 ‖x‖).inter (isClosed_iInter fun k => ?_)
    exact isClosed_le (WeakDual.eval_continuous (𝕜 := ℝ) (E := L1) (lp.single 1 k (1 : ℝ))).abs
      continuous_const
  have hKcomp : IsCompact Kset :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ L1) ‖x‖).of_isClosed_subset hKclosed
      Set.inter_subset_left
  have hKabs : AbsConvex ℝ Kset := by
    constructor
    · intro r hr
      rintro _ ⟨φ, ⟨hφ1, hφ2⟩, rfl⟩
      refine ⟨?_, Set.mem_iInter.mpr fun k => ?_⟩
      · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hφ1 ⊢
        change ‖r • WeakDual.toStrongDual φ‖ ≤ ‖x‖
        rw [norm_smul]
        calc ‖r‖ * ‖WeakDual.toStrongDual φ‖ ≤ 1 * ‖x‖ :=
              mul_le_mul hr hφ1 (norm_nonneg _) zero_le_one
          _ = ‖x‖ := one_mul _
      · have hk : |φ (lp.single 1 k (1 : ℝ))| ≤ a k := Set.mem_iInter.mp hφ2 k
        change |r * φ (lp.single 1 k (1 : ℝ))| ≤ a k
        rw [abs_mul]
        calc |r| * |φ (lp.single 1 k (1 : ℝ))| ≤ 1 * a k :=
              mul_le_mul (by rwa [← Real.norm_eq_abs]) hk (abs_nonneg _) zero_le_one
          _ = a k := one_mul _
    · intro φ₁ hφ₁ φ₂ hφ₂ c₁ c₂ hc₁ hc₂ hc12
      refine ⟨?_, Set.mem_iInter.mpr fun k => ?_⟩
      · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hφ₁ hφ₂ ⊢
        change ‖c₁ • WeakDual.toStrongDual φ₁ + c₂ • WeakDual.toStrongDual φ₂‖ ≤ ‖x‖
        calc ‖c₁ • WeakDual.toStrongDual φ₁ + c₂ • WeakDual.toStrongDual φ₂‖
            ≤ ‖c₁ • WeakDual.toStrongDual φ₁‖ + ‖c₂ • WeakDual.toStrongDual φ₂‖ := norm_add_le _ _
          _ = c₁ * ‖WeakDual.toStrongDual φ₁‖ + c₂ * ‖WeakDual.toStrongDual φ₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
          _ ≤ c₁ * ‖x‖ + c₂ * ‖x‖ := by
              gcongr
              · simpa [Metric.mem_closedBall, dist_zero_right] using hφ₁.1
              · simpa [Metric.mem_closedBall, dist_zero_right] using hφ₂.1
          _ = ‖x‖ := by rw [← add_mul, hc12, one_mul]
      · have hk1 : |φ₁ (lp.single 1 k (1 : ℝ))| ≤ a k := Set.mem_iInter.mp hφ₁.2 k
        have hk2 : |φ₂ (lp.single 1 k (1 : ℝ))| ≤ a k := Set.mem_iInter.mp hφ₂.2 k
        change |c₁ * φ₁ (lp.single 1 k (1 : ℝ)) + c₂ * φ₂ (lp.single 1 k (1 : ℝ))| ≤ a k
        calc |c₁ * φ₁ (lp.single 1 k (1 : ℝ)) + c₂ * φ₂ (lp.single 1 k (1 : ℝ))|
            ≤ |c₁ * φ₁ (lp.single 1 k (1 : ℝ))| + |c₂ * φ₂ (lp.single 1 k (1 : ℝ))| := abs_add_le _ _
          _ = c₁ * |φ₁ (lp.single 1 k (1 : ℝ))| + c₂ * |φ₂ (lp.single 1 k (1 : ℝ))| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
          _ ≤ c₁ * a k + c₂ * a k := by gcongr
          _ = a k := by rw [← add_mul, hc12, one_mul]
  have hK0 : (0 : WeakDual ℝ L1) ∈ Kset := by
    refine ⟨by simp [norm_nonneg], Set.mem_iInter.mpr fun k => ?_⟩
    change |(0 : ℝ)| ≤ a k
    rw [abs_zero]
    exact Real.sqrt_nonneg _
  refine ⟨⟨Kset, hKsub, hKcomp, hKabs, hK0⟩, fun n => ?_⟩
  refine ⟨?_, Set.mem_iInter.mpr fun k => ?_⟩
  · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖x n • partialSumCLM n‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_eq_abs]
    calc |x n| * ‖partialSumCLM n‖ ≤ ‖x‖ * 1 :=
          mul_le_mul (l2_coord_le_norm x n) (partialSumCLM_norm_le n)
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖x‖ := mul_one _
  · change |x n * partialSumCLM n (lp.single 1 k (1 : ℝ))| ≤ a k
    rw [partialSumCLM_single]
    split_ifs with hkn
    · simpa using ha_bound k n hkn
    · simp [a, Real.sqrt_nonneg]

private lemma not_all_partialSumCLM_le (K : MackeySet)
    (h : ∀ n : ℕ, ∀ y : L1, |partialSumCLM n y| ≤ mackeySeminorm K y) : False := by
  have hmem : ∀ n : ℕ, StrongDual.toWeakDual (partialSumCLM n) ∈ K.1 := fun n =>
    mem_mackeySet_of_le K (StrongDual.toWeakDual (partialSumCLM n)) (h n)
  have hlim : StrongDual.toWeakDual totalSumCLM ∈ K.1 :=
    K.2.2.1.isClosed.mem_of_tendsto tendsto_partialSumCLM (Eventually.of_forall hmem)
  have hc0 : Tendsto (fun k : ℕ => totalSumCLM (lp.single 1 k (1 : ℝ))) atTop (𝓝 0) := K.2.1 hlim
  have h1 : Tendsto (fun k : ℕ => totalSumCLM (lp.single 1 k (1 : ℝ))) atTop (𝓝 1) := by
    simpa [totalSumCLM_single] using tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1 hc0)

private lemma counterexampleBilin_cont_right (x : L2) :
    Continuous fun y : L1Mackey => counterexampleBilin (x ⊗ₜ[ℝ] y) := by
  obtain ⟨K, hmemK⟩ := mackeySetOfL2 x
  let f : L1Mackey →ₗ[ℝ] Linf :=
    { toFun := fun y => counterexampleBilin (x ⊗ₜ[ℝ] y)
      map_add' := fun y₁ y₂ => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r y => by
        simp only [RingHom.id_apply]
        rw [TensorProduct.tmul_smul, map_smul] }
  exact continuous_linear_of_bounded_nhds f (mackey_ball_mem_nhds K) fun y hy => by
    rw [lp.norm_eq_ciSup]
    refine ciSup_le fun n => ?_
    change ‖(counterexampleBilin (x ⊗ₜ[ℝ] y)) n‖ ≤ 1
    rw [counterexampleBilin_apply, Real.norm_eq_abs]
    exact le_trans (le_mackeySeminorm K (hmemK n) (toL1 y)) hy

private lemma counterexampleBilin_cont_left (y : L1Mackey) :
    Continuous fun x : L2 => counterexampleBilin (x ⊗ₜ[ℝ] y) := by
  let y1 : L1 := toL1 y
  let f : L2 →ₗ[ℝ] Linf :=
    { toFun := fun x => counterexampleBilin (x ⊗ₜ[ℝ] y)
      map_add' := fun x₁ x₂ => by rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        rw [← TensorProduct.smul_tmul', map_smul] }
  exact (f.mkContinuous ‖y1‖ fun x => by
    rw [lp.norm_eq_ciSup]
    refine ciSup_le fun n => ?_
    change ‖(counterexampleBilin (x ⊗ₜ[ℝ] y)) n‖ ≤ ‖y1‖ * ‖x‖
    rw [counterexampleBilin_apply, Real.norm_eq_abs, abs_mul, mul_comm ‖y1‖ ‖x‖]
    exact mul_le_mul (l2_coord_le_norm x n) (l1_finset_sum_le y1 n)
      (abs_nonneg _) (norm_nonneg _)).continuous

private lemma counterexampleBilin_single_apply (r : ℝ) (n : ℕ) (t : ℝ) (y : L1) :
    |(counterexampleBilin (((r / 2) • lp.single 2 n (1 : ℝ)) ⊗ₜ[ℝ] ofL1 (t • y))) n| =
      |r / 2| * |t| * |partialSumCLM n y| := by
  rw [counterexampleBilin_apply]
  simp only [toL1, ofL1, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one, map_smul]
  rw [abs_mul, abs_mul, mul_assoc]

private lemma not_continuous_of_rect_bound (F : L2 → L1Mackey → Linf)
    (hF : ∀ r n t y, |(F ((r / 2) • lp.single 2 n (1 : ℝ)) (ofL1 (t • y))) n| =
      |r / 2| * |t| * |partialSumCLM n y|)
    (h0 : F 0 0 = 0)
    (hcont : Continuous fun z : L2 × L1Mackey => F z.1 z.2) : False := by
  have hball : {z : L2 × L1Mackey | ‖F z.1 z.2‖ < 1} ∈
      𝓝 ((0 : L2), (0 : L1Mackey)) := by
    have hpre := (hcont.continuousAt (x := ((0 : L2), (0 : L1Mackey)))).preimage_mem_nhds
      (show Metric.ball (0 : Linf) 1 ∈ 𝓝 (F 0 0) by
        rw [h0]; exact Metric.ball_mem_nhds 0 zero_lt_one)
    refine Filter.mem_of_superset hpre fun z hz => ?_
    simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [nhds_prod_eq] at hball
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hball
  have hAB' : ∀ x ∈ A, ∀ y ∈ B, ‖F x y‖ < 1 :=
    fun x hx y hy => hAB (Set.mk_mem_prod hx hy)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨⟨s, δ⟩, hδ, hδsub⟩ := mackey_withSeminorms'.hasBasis_zero_ball.mem_iff.mp hB
  have hδpos : 0 < δ := hδ
  obtain ⟨K, hK⟩ := mackeySet_finset_sum_bound s (4 / (r * δ)) (by positivity)
  refine not_all_partialSumCLM_le K fun n y => ?_
  have hbound : |partialSumCLM n y| ≤ (4 / (r * δ)) * (s.sup mackeySeminorm) y := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let η : ℝ := ε * (r * δ) / 4
    have hη : 0 < η := by positivity
    let M : ℝ := (s.sup mackeySeminorm) y + η
    have hM : 0 < M := add_pos_of_nonneg_of_pos (apply_nonneg _ _) hη
    let t : ℝ := (δ / 2) / M
    have ht : 0 < t := by positivity
    have hty : ofL1 (t • y) ∈ B := hδsub (by
      rw [Seminorm.mem_ball_zero, mackeySeminorm'_finset_sup, map_smul_eq_mul,
        Real.norm_of_nonneg ht.le]
      have hle : (s.sup mackeySeminorm) y ≤ M := le_add_of_nonneg_right hη.le
      calc t * (s.sup mackeySeminorm) y ≤ t * M := mul_le_mul_of_nonneg_left hle ht.le
        _ = δ / 2 := div_mul_cancel₀ _ hM.ne'
        _ < δ := by linarith)
    have hx : (r / 2) • lp.single 2 n (1 : ℝ) ∈ A := hrsub (by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul,
        lp.norm_single (by norm_num : (0 : ENNReal) < 2),
        Real.norm_of_nonneg (half_pos hr).le, norm_one, mul_one]
      linarith)
    have hlt := hAB' _ hx _ hty
    have hcoord : |(F ((r / 2) • lp.single 2 n (1 : ℝ)) (ofL1 (t • y))) n| ≤
        ‖F ((r / 2) • lp.single 2 n (1 : ℝ)) (ofL1 (t • y))‖ := by
      simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by simp : (⊤ : ENNReal) ≠ 0)
          (F ((r / 2) • lp.single 2 n (1 : ℝ)) (ofL1 (t • y))) n
    rw [hF, abs_of_pos (half_pos hr), abs_of_pos ht] at hcoord
    have hprod : (r / 2) * ((δ / 2) / M) * |partialSumCLM n y| < 1 := lt_of_le_of_lt hcoord hlt
    have hmul : |partialSumCLM n y| ≤ (4 / (r * δ)) * M := by
      have h1 : (r * δ / (4 * M)) * |partialSumCLM n y| < 1 := by
        convert hprod using 1
        field_simp [hM.ne']
        ring
      have hpos : 0 < r * δ / (4 * M) := by positivity
      have h2 : |partialSumCLM n y| < 1 / (r * δ / (4 * M)) := (lt_div_iff₀' hpos).mpr h1
      have h3 : 1 / (r * δ / (4 * M)) = (4 / (r * δ)) * M := by
        field_simp [hr.ne', hδpos.ne', hM.ne']
      linarith
    have hM_eq : (4 / (r * δ)) * M = (4 / (r * δ)) * (s.sup mackeySeminorm) y + ε := by
      dsimp [M, η]
      field_simp [hr.ne', hδpos.ne']
    linarith
  exact le_trans hbound (hK y)

private lemma not_continuous_counterexampleBilin :
    ¬ Continuous fun z : L2 × L1Mackey => counterexampleBilin (z.1 ⊗ₜ[ℝ] z.2) :=
  not_continuous_of_rect_bound (fun x y => counterexampleBilin (x ⊗ₜ[ℝ] y))
    counterexampleBilin_single_apply (by rw [TensorProduct.zero_tmul, map_zero])

private lemma not_seminormedTargetsAgree_L2_L1mackey :
    ¬ SeminormedTargetsAgree (𝕜 := ℝ) (E := L2) (F := L1Mackey) := fun hS =>
  not_continuous_counterexampleBilin
    (hS Linf counterexampleBilin counterexampleBilin_cont_right counterexampleBilin_cont_left)

private lemma scalarCounterexample_proof : ScalarCounterexample := by
  let E_lcs : RealLCS :=
    { carrier := L2
      addCommGroup := inferInstance
      module := inferInstance
      topology := inferInstance
      topologicalAddGroup := inferInstance
      continuousSMul := inferInstance
      locallyConvex := inferInstance
      hausdorff := inferInstance }
  let F_lcs : RealLCS :=
    { carrier := L1Mackey
      addCommGroup := inferInstance
      module := inferInstance
      topology := inferInstance
      topologicalAddGroup := inferInstance
      continuousSMul := inferInstance
      locallyConvex := inferInstance
      hausdorff := inferInstance }
  refine ⟨E_lcs, F_lcs, scalarFormsAgree_L2_L1mackey, ?_⟩
  rw [tensorTopologiesAgree_iff_seminormedTargetsAgree]
  exact not_seminormedTargetsAgree_L2_L1mackey

end Counterexample

end OMA.P_mo_171939

theorem OMA.solution : type_of% @OMA.S_mo_171939.main := by
  intro 𝕜 _ _ E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨OMA.P_mo_171939.tensorTopologiesAgree_iff_hullCriterion,
    OMA.P_mo_171939.scalarFormsAgree_iff_polarCriterion,
    OMA.P_mo_171939.hullCriterion_imp_polarCriterion,
    fun hB hF =>
      haveI := hB
      haveI := hF
      OMA.P_mo_171939.tensorTopologiesAgree_of_baire_firstCountable,
    OMA.P_mo_171939.tensorTopologiesAgree_iff_seminormedTargetsAgree,
    OMA.P_mo_171939.scalarCounterexample_proof⟩
