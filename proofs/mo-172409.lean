import OMAStatements.S_mo_172409
import Mathlib

/-!
# Proof for MathOverflow 172409: Distribution of the random convex hull

Proves `OMA.S_mo_172409.main`:
1. Characterizes the event `sampleHull loc draw ω = H` as the independent
   intersection over `i : V` where `draw i ω = true` on `H.extremePoints ℝ`,
   `draw i ω = false` outside `H`, and unrestricted elsewhere, using Krein–Milman
   (`closure_convexHull_extremePoints`) on the finite polytope `H`.
2. Factorizes the probability of the intersection via `iIndepFun.meas_iInter`
   and evaluates the complement probability `1 - p` on `{false}`.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set

/-- Exact product formula for the distribution of the random convex hull. -/
theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  intro V Ω _ _ loc hloc μ _ draw p hmeas hindep hp S
  classical
  dsimp only
  let H : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (loc '' (S : Set V))
  change μ.real {ω | OMA.S_mo_172409.sampleHull loc draw ω = H} =
    ∏ i : V, if loc i ∈ H.extremePoints ℝ then p else if loc i ∉ H then 1 - p else 1
  have hSfin : (loc '' (S : Set V)).Finite := S.finite_toSet.image loc
  have hHcomp : IsCompact H := hSfin.isCompact_convexHull ℝ
  have hHconv : Convex ℝ H := convex_convexHull ℝ _
  have hext_fin : (H.extremePoints ℝ).Finite :=
    hSfin.subset extremePoints_convexHull_subset
  have hext_hull : convexHull ℝ (H.extremePoints ℝ) = H := by
    have hcl := closure_convexHull_extremePoints hHcomp hHconv
    rwa [(hext_fin.isCompact_convexHull ℝ).isClosed.closure_eq] at hcl
  let s : V → Set Bool := fun i =>
    if loc i ∈ H.extremePoints ℝ then {true}
    else if loc i ∉ H then {false}
    else Set.univ
  have hevent :
      {ω | OMA.S_mo_172409.sampleHull loc draw ω = H} = ⋂ i : V, draw i ⁻¹' s i := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    constructor
    · intro hω i
      by_cases h1 : loc i ∈ H.extremePoints ℝ
      · simp only [s, if_pos h1, mem_singleton_iff]
        rw [← hω, OMA.S_mo_172409.sampleHull] at h1
        obtain ⟨j, hj, hlocj⟩ := extremePoints_convexHull_subset h1
        rw [hloc hlocj] at hj
        exact hj
      · by_cases h2 : loc i ∉ H
        · simp only [s, if_neg h1, if_pos h2, mem_singleton_iff]
          by_contra htf
          have htrue : draw i ω = true := by cases h : draw i ω <;> simp_all
          apply h2
          rw [← hω, OMA.S_mo_172409.sampleHull]
          exact subset_convexHull ℝ _ ⟨i, htrue, rfl⟩
        · simp only [s, if_neg h1, if_neg h2, mem_univ]
    · intro hω
      apply Subset.antisymm
      · rw [OMA.S_mo_172409.sampleHull]
        refine convexHull_min ?_ hHconv
        rintro _ ⟨i, hi, rfl⟩
        by_contra h2
        have h1 : loc i ∉ H.extremePoints ℝ := fun h => h2 (extremePoints_subset h)
        have hmem := hω i
        simp only [s, if_neg h1, if_pos h2, mem_singleton_iff] at hmem
        rw [hi] at hmem
        exact Bool.noConfusion hmem
      · rw [← hext_hull, OMA.S_mo_172409.sampleHull]
        apply convexHull_mono
        intro y hy
        obtain ⟨i, _, rfl⟩ := extremePoints_convexHull_subset hy
        have hmem := hω i
        simp only [s, if_pos hy, mem_singleton_iff] at hmem
        exact ⟨i, hmem, rfl⟩
  rw [hevent, measureReal_def]
  have hmeas_pre : ∀ i : V,
      MeasurableSet[MeasurableSpace.comap (draw i) inferInstance] (draw i ⁻¹' s i) :=
    fun i => ⟨s i, MeasurableSet.of_discrete, rfl⟩
  have hprod := hindep.meas_iInter hmeas_pre
  rw [hprod, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : loc i ∈ H.extremePoints ℝ
  · simp only [s, if_pos h1]
    exact hp i
  · by_cases h2 : loc i ∉ H
    · simp only [s, if_neg h1, if_pos h2]
      have hcompl : draw i ⁻¹' {false} = (draw i ⁻¹' {true})ᶜ := by
        ext ω
        cases draw i ω <;> simp
      have hle : μ (draw i ⁻¹' {true}) ≤ 1 :=
        (measure_mono (subset_univ (draw i ⁻¹' {true})) :
          μ (draw i ⁻¹' {true}) ≤ μ Set.univ).trans_eq measure_univ
      rw [hcompl, measure_compl ((hmeas i) (measurableSet_singleton true)) (measure_ne_top _ _),
        measure_univ, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def, hp i]
    · simp only [s, if_neg h1, if_neg h2, preimage_univ, measure_univ, ENNReal.toReal_one]
