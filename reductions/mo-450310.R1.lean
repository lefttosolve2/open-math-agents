import OMAStatements.S_mo_450310

-- Credit: @para1lel

namespace OMA.R_mo_450310_R1

open Set OMA.S_mo_450310

open scoped NNReal
private noncomputable abbrev proj (θ : ℝ) (x : Plane) : ℝ :=
  x 0 * Real.cos θ + x 1 * Real.sin θ

private theorem continuous_proj (θ : ℝ) : Continuous (proj θ) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).mul continuous_const).add
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).mul continuous_const)

private theorem width_continuous {S : Set Plane} (hS : IsCompact S) : Continuous (width S) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  let M := max R 0
  have hM : 0 ≤ M := le_max_right _ _
  have hcoord (x : Plane) (hx : x ∈ S) (i : Fin 2) : |x i| ≤ M := by
    have hd := Metric.mem_closedBall.mp (hR hx)
    rw [dist_zero_right] at hd
    exact (PiLp.norm_apply_le x i).trans (hd.trans (le_max_left _ _))
  have hproj (a b : ℝ) (x : Plane) (hx : x ∈ S) :
      dist (proj a x) (proj b x) ≤ 2 * M * |a - b| := by
    rw [Real.dist_eq]
    change |x 0 * Real.cos a + x 1 * Real.sin a -
      (x 0 * Real.cos b + x 1 * Real.sin b)| ≤ _
    rw [show x 0 * Real.cos a + x 1 * Real.sin a - (x 0 * Real.cos b + x 1 * Real.sin b) =
      x 0 * (Real.cos a - Real.cos b) + x 1 * (Real.sin a - Real.sin b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hcos := mul_le_mul (hcoord x hx 0) (Real.abs_cos_sub_cos_le a b) (abs_nonneg _) hM
    have hsin := mul_le_mul (hcoord x hx 1) (Real.abs_sin_sub_sin_le a b) (abs_nonneg _) hM
    linarith
  have hbound (a b : ℝ) : width S a ≤ width S b + 4 * M * |a - b| := by
    unfold width
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy := Metric.dist_le_diam_of_mem ((hS.image (continuous_proj b)).isBounded)
      (mem_image_of_mem (proj b) hx) (mem_image_of_mem (proj b) hy)
    have hdist := dist_dist_dist_le (proj a x) (proj a y) (proj b x) (proj b y)
    rw [Real.dist_eq, abs_le] at hdist
    linarith [hdist.2, hproj a b x hx, hproj a b y hy]
  let C : ℝ≥0 := ⟨4 * M, by positivity⟩
  have hLip : LipschitzWith C (width S) := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    change -(4 * M * |a - b|) ≤ width S a - width S b ∧
      width S a - width S b ≤ 4 * M * |a - b|
    have h := hbound b a
    rw [abs_sub_comm b a] at h
    constructor <;> linarith [hbound a b]
  exact hLip.continuous

private theorem section_compact {K : Set Space} (hK : IsCompact K)
    (e : Plane →ₗᵢ[ℝ] Space) (p : Space) : IsCompact {x : Plane | p + e x ∈ K} := by
  have h : Isometry (fun x : Plane ↦ p + e x) :=
    Isometry.of_dist_eq fun x y ↦ by rw [dist_add_left, e.isometry.dist_eq]
  exact h.isClosedEmbedding.isCompact_preimage hK

private theorem central_width_domination {K : Set Space} (hK : IsCompact K) (hc : Convex ℝ K)
    {c : Space} (hs : ∀ x ∈ K, c + (c - x) ∈ K)
    (e : Plane →ₗᵢ[ℝ] Space) (p : Space) (θ : ℝ) :
    width {x : Plane | p + e x ∈ K} θ ≤ width {x : Plane | c + e x ∈ K} θ := by
  have hhalf (x y : Plane) (hx : p + e x ∈ K) (hy : p + e y ∈ K) :
      c + e ((1 / 2 : ℝ) • (x - y)) ∈ K := by
    have hm := hc hx (hs (p + e y) hy) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    rw [map_smul, map_sub]
    convert hm using 1; module
  unfold width
  refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change p + e x ∈ K at hx
  change p + e y ∈ K at hy
  have hU : proj θ ((1 / 2 : ℝ) • (x - y)) ∈
      proj θ '' {u : Plane | c + e u ∈ K} := mem_image_of_mem _ (hhalf x y hx hy)
  have hV : proj θ ((1 / 2 : ℝ) • (y - x)) ∈
      proj θ '' {u : Plane | c + e u ∈ K} := mem_image_of_mem _ (hhalf y x hy hx)
  have h := Metric.dist_le_diam_of_mem
    (((section_compact hK e c).image (continuous_proj θ)).isBounded) hU hV
  convert h using 1
  simp only [proj, Real.dist_eq, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  congr 1
  ring

private theorem central_perimeter_domination {K : Set Space} (hK : IsCompact K) (hc : Convex ℝ K)
    {c : Space} (hs : ∀ x ∈ K, c + (c - x) ∈ K)
    (e : Plane →ₗᵢ[ℝ] Space) (p : Space) : sectionPerimeter K e p ≤ sectionPerimeter K e c := by
  unfold sectionPerimeter
  exact intervalIntegral.integral_mono_on Real.pi_pos.le
    ((width_continuous (section_compact hK e p)).intervalIntegrable _ _)
    ((width_continuous (section_compact hK e c)).intervalIntegrable _ _)
    (fun θ _ ↦ central_width_domination hK hc hs e p θ)

/-- Recover a center of symmetry from direction-independent maximal section perimeters. -/
def H1 : Prop :=
  ∀ K : Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∃ P : ℝ, ∀ e : Plane →ₗᵢ[ℝ] Space,
      IsGreatest (Set.range (sectionPerimeter K e)) P) →
    ∃ c : Space, ∀ x ∈ K, c + (c - x) ∈ K

/-- Rigidity from perimeters of central sections of a centrally symmetric body. -/
def H2 : Prop :=
  ∀ (K : Set Space) (c : Space), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ x ∈ K, c + (c - x) ∈ K) →
    (∃ P : ℝ, ∀ e : Plane →ₗᵢ[ℝ] Space, sectionPerimeter K e c = P) →
    ∃ r : ℝ, 0 < r ∧ K = Metric.closedBall c r

theorem main : H1 → H2 → type_of% @OMA.S_mo_450310.main := by
  intro hSym hCentral K hK hc hi hmax
  obtain ⟨c, hsym⟩ := hSym K hK hc hi hmax
  obtain ⟨P, hP⟩ := hmax
  refine ⟨c, hCentral K c hK hc hi hsym ⟨P, fun e ↦ ?_⟩⟩
  apply le_antisymm ((hP e).2 (mem_range_self c))
  obtain ⟨p, hp⟩ := (hP e).1
  rw [← hp]
  exact central_perimeter_domination hK hc hsym e p

end OMA.R_mo_450310_R1
