import OMAStatements.S_mo_314348
namespace OMA.X_mo_314348

open OMA.S_mo_314348 MeasureTheory Set Filter
open scoped ENNReal

private abbrev E := ℝ × ℝ
private def square : Set E := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
private abbrev corner (s : ℝ) : E := (1, s)
private noncomputable abbrev diagonal (s : ℝ) : Measure E :=
  Measure.dirac (corner s) + Measure.dirac (-corner s)

private theorem square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc
private theorem square_convex : Convex ℝ square := (convex_Icc _ _).prod (convex_Icc _ _)

private theorem corners_in (s : ℝ) (hs : s = 1 ∨ s = -1) :
    corner s ∈ square ∧ -corner s ∈ square := by
  rcases hs with rfl | rfl <;> norm_num [square, corner]

private theorem diagonal_integral (s : ℝ) (f : E → ℝ) :
    (∫ x, f x ∂diagonal s) = f (corner s) + f (-corner s) := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]

private def linear (s : ℝ) : E →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ + s • LinearMap.snd ℝ ℝ ℝ

private theorem linear_apply (s : ℝ) (x : E) : linear s x = x.1 + s * x.2 := rfl

private theorem bounds_linear {s : ℝ} (hs : s = 1 ∨ s = -1)
    {x : E} (hx : x ∈ square) : -2 ≤ linear s x ∧ linear s x ≤ 2 := by
  have h : (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2 ∧ x.2 ≤ 1) := hx
  rw [linear_apply]
  rcases hs with rfl | rfl <;> constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

private theorem linear_square_max {s : ℝ} (hs : s = 1 ∨ s = -1)
    {x : E} (hx : x ∈ square) (hm : (linear s x)^2 = 4) :
    x ∈ ({corner s, -corner s} : Set E) := by
  have h : (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2 ∧ x.2 ≤ 1) := hx
  have he : (linear s x - 2) * (linear s x + 2) = 0 := by nlinarith
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases mul_eq_zero.mp he with he | he
  · left
    rw [linear_apply] at he
    rcases hs with rfl | rfl <;> apply Prod.ext <;>
      simp [corner] <;> linarith [h.1.2, h.2.1, h.2.2]
  · right
    rw [linear_apply] at he
    rcases hs with rfl | rfl <;> apply Prod.ext <;>
      simp [corner] <;> linarith [h.1.1, h.2.1, h.2.2]

private theorem diagonal_maximal (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Maximal square (diagonal s) := by
  classical
  refine ⟨?_, ?_⟩
  · have hM : MeasurableSet {x : E | x ∈ square} := square_compact.measurableSet
    simpa only [ae_add_measure_iff, ae_dirac_iff hM] using corners_in s hs
  intro ν _ hν hdom
  have hc (r : ℝ) := hdom (fun _ => r) continuousOn_const (convexOn_const _ square_convex)
  have h₁ := hc 1
  have h₂ := hc (-1)
  rw [diagonal_integral, integral_const, smul_eq_mul, mul_one] at h₁
  rw [diagonal_integral, integral_const, smul_eq_mul] at h₂
  have hmass : ν.real univ = 2 := by linarith
  let f : E → ℝ := fun x => (linear s x)^2
  have hfc : Continuous f := by unfold f; simp only [linear_apply]; fun_prop
  have hfi : Integrable f ν := by
    have hh := hfc.continuousOn.integrableOn_compact (μ := ν) square_compact
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hν] at hh
  have hfconv : ConvexOn ℝ square f := by
    have hh := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).comp_linearMap (linear s)
    exact hh.subset (by simp) square_convex
  have hfdom := hdom f hfc.continuousOn hfconv
  rw [diagonal_integral] at hfdom
  have hpeaks : f (corner s) = 4 ∧ f (-corner s) = 4 := by
    rcases hs with rfl | rfl <;> norm_num [f, linear_apply, corner]
  rw [hpeaks.1, hpeaks.2] at hfdom
  have hnonneg : ∀ᵐ x ∂ν, 0 ≤ 4 - f x := by
    filter_upwards [hν] with x hx
    obtain ⟨h₁, h₂⟩ := bounds_linear hs hx
    have hprod := mul_nonneg (show 0 ≤ 2 - linear s x by linarith)
      (show 0 ≤ 2 + linear s x by linarith)
    dsimp [f]
    nlinarith
  have hgi : Integrable (fun x => 4 - f x) ν := (integrable_const _).sub hfi
  have hzero : (∫ x, (4 - f x) ∂ν) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnonneg)
    rw [integral_sub (integrable_const _) hfi, integral_const, smul_eq_mul, hmass]
    linarith
  have htwo : ∀ᵐ x ∂ν, x ∈ ({corner s, -corner s} : Set E) := by
    filter_upwards [hν, (integral_eq_zero_iff_of_nonneg_ae hnonneg hgi).mp hzero] with x hx hk
    apply linear_square_max hs hx
    change 4 - (linear s x)^2 = 0 at hk
    linarith
  let a := ν {corner s}
  let b := ν {-corner s}
  have hab : ν = a • Measure.dirac (corner s) + b • Measure.dirac (-corner s) := by
    have he := (Measure.restrict_eq_self_of_ae_mem htwo).symm
    rw [show ({corner s, -corner s} : Set E) = {corner s} ∪ {-corner s} by ext x; simp [or_comm],
      Measure.restrict_union (Set.disjoint_singleton_right.mpr (by norm_num [corner]))
        (measurableSet_singleton _), Measure.restrict_singleton, Measure.restrict_singleton] at he
    exact he
  have hint (g : E → ℝ) : (∫ x, g x ∂ν) =
      a.toReal * g (corner s) + b.toReal * g (-corner s) := by
    rw [hab, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · rfl
    · exact (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
    · exact (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
  have hsum := hint (fun _ => 1)
  rw [integral_const, smul_eq_mul, hmass, mul_one, mul_one, mul_one] at hsum
  have hlin (q : ℝ) := hdom (fun x => q * x.1) (by fun_prop)
    ((q • LinearMap.fst ℝ ℝ ℝ).convexOn square_convex)
  have hm₁ := hlin 1
  have hm₂ := hlin (-1)
  rw [diagonal_integral, hint] at hm₁ hm₂
  norm_num [corner] at hm₁ hm₂
  have ha : a = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by exact measure_ne_top _ _) (by simp)).mp
    rw [ENNReal.toReal_one]
    linarith
  have hb : b = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by exact measure_ne_top _ _) (by simp)).mp
    rw [ENNReal.toReal_one]
    linarith
  rw [hab, ha, hb, one_smul, one_smul]

private noncomputable def J (s : ℝ) : JordanDecomposition E :=
  ⟨diagonal s, 0, Measure.MutuallySingular.zero_right⟩

private theorem boundary (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Boundary square (J s).toSignedMeasure := by
  rw [Boundary, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change OMA.S_mo_314348.Maximal square (diagonal s + 0)
  simpa using diagonal_maximal s hs

private theorem evaluation (s : ℝ) (hs : s = 1 ∨ s = -1) (g : E → ℝ) (hg : AffineOn square g) :
    Evaluation (J s).toSignedMeasure g = 2 * g 0 := by
  rw [Evaluation, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change (∫ x, g x ∂diagonal s) - (∫ x, g x ∂(0 : Measure E)) = _
  rw [integral_zero_measure, sub_zero, diagonal_integral]
  obtain ⟨hv, hn⟩ := corners_in s hs
  have h := hg (corner s) hv (-corner s) hn (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_neg, add_neg_cancel] at h
  linarith

private theorem measures_distinct : (J 1).toSignedMeasure ≠ (J (-1)).toSignedMeasure := by
  intro h
  have hh := congrArg (fun m : SignedMeasure E => m {corner 1}) h
  simp only [JordanDecomposition.toSignedMeasure, J, Measure.toSignedMeasure_zero,
    sub_zero, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
    measureReal_add_apply, measureReal_def] at hh
  norm_num [corner, Measure.dirac_apply' _ (measurableSet_singleton _)] at hh

end OMA.X_mo_314348

open OMA.S_mo_314348 OMA.X_mo_314348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314348.main) := by
  intro h
  exact measures_distinct (h E square square_compact square_convex
    (J 1).toSignedMeasure (J (-1)).toSignedMeasure (boundary _ (Or.inl rfl))
    (boundary _ (Or.inr rfl)) (fun f _ hf =>
      (evaluation _ (Or.inl rfl) f hf).trans (evaluation _ (Or.inr rfl) f hf).symm))
