import OMAStatements.S_mo_251511
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_251511.main := by
  intro x
  have hc2 : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcpos : 0 < Real.exp (x / 2) := Real.exp_pos _
  generalize Real.exp (x / 2) = c at hc2 hcpos
  haveI : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have h0 : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := measure_singleton 0
  have h0r : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
    simp [measureReal_def, h0]
  -- Step 1: away from the null point 0 the set is the interval [-c, c]
  have hA : {z : ℝ | Real.log (z ^ 2) ≤ x} \ {0} = Set.Icc (-c) c \ {0} := by
    ext z
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hz⟩
      refine ⟨?_, hz⟩
      have hpos : 0 < z ^ 2 := lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz))
      rw [Real.log_le_iff_le_exp hpos, ← hc2] at h
      exact abs_le_of_sq_le_sq' h hcpos.le
    · rintro ⟨h, hz⟩
      refine ⟨?_, hz⟩
      have hpos : 0 < z ^ 2 := lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz))
      rw [Real.log_le_iff_le_exp hpos, ← hc2]
      exact sq_le_sq' h.1 h.2
  have h1 : (gaussianReal 0 1).real {z : ℝ | Real.log (z ^ 2) ≤ x} =
      (gaussianReal 0 1).real (Set.Icc (-c) c) := by
    rw [← measureReal_sdiff_null (s₁ := {z : ℝ | Real.log (z ^ 2) ≤ x}) h0r, hA,
      measureReal_sdiff_null h0r]
  -- Step 2: [-c, c] = (-inf, c] minus (-inf, -c)
  have hIcc : Set.Icc (-c) c = Set.Iic c \ Set.Iio (-c) := by
    ext z
    simp only [Set.mem_Icc, Set.mem_diff, Set.mem_Iic, Set.mem_Iio, not_lt]
    exact and_comm
  have hsub : Set.Iio (-c) ⊆ Set.Iic c := by
    intro z hz
    simp only [Set.mem_Iio] at hz
    simp only [Set.mem_Iic]
    linarith
  have h2 : (gaussianReal 0 1).real (Set.Icc (-c) c) =
      (gaussianReal 0 1).real (Set.Iic c) - (gaussianReal 0 1).real (Set.Iio (-c)) := by
    rw [hIcc]
    exact measureReal_sdiff hsub measurableSet_Iio
  -- Step 3: symmetry of the standard Gaussian
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : (fun z : ℝ => -z) ⁻¹' Set.Iio (-c) = Set.Ioi c := by
    ext z
    simp
  have h3e : (gaussianReal 0 1) (Set.Iio (-c)) = (gaussianReal 0 1) (Set.Ioi c) := by
    conv_lhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Iio, hpre]
  have h3 : (gaussianReal 0 1).real (Set.Iio (-c)) =
      1 - (gaussianReal 0 1).real (Set.Iic c) := by
    rw [measureReal_def, h3e, ← measureReal_def, ← Set.compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic]
  rw [h1, h2, h3, cdf_eq_real]
  ring
