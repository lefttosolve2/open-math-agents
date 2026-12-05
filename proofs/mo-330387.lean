import OMAStatements.S_mo_330387
import Mathlib

open Set MeasureTheory

private noncomputable def primitive (a t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, (Iic a).indicator (fun _ : ℝ => (1 : ℝ)) s

/-- The indicator cuts the interval of integration down to its intersection with the half-line. -/
private theorem primitive_nonneg_time {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    primitive a t = min a t := by
  unfold primitive
  rw [intervalIntegral.integral_of_le ht,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have eq : Iic a ∩ Ioc 0 t = Ioc 0 (min a t) := by
    ext s
    simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
    tauto
  rw [eq,integral_const]
  simp [ha, ht]

theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  have left (t : ℝ) (ht : t ∈ Icc 0 1) : primitive 1 t = t :=
    (primitive_nonneg_time (by norm_num) ht.1).trans (min_eq_right ht.2)
  have right (t : ℝ) (ht : 1 ≤ t) : primitive 1 t = 1 :=
    (primitive_nonneg_time (by norm_num) (by linarith)).trans (min_eq_left ht)
  refine ⟨left,right,?_⟩
  change ¬ DifferentiableAt ℝ (primitive 1) 1
  intro diff
  have dl : HasDerivWithinAt (primitive 1) 1 (Icc 0 1) 1 :=
    (hasDerivAt_id (1:ℝ)).hasDerivWithinAt.congr_of_mem (fun t ht => left t ht) (by simp)
  have dr : HasDerivWithinAt (primitive 1) 0 (Ici 1) 1 :=
    (hasDerivAt_const (1:ℝ) (1:ℝ)).hasDerivWithinAt.congr_of_mem (fun t ht => right t ht) (by simp)
  have l := dl.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) 1 (by simp))
  have r := dr.derivWithin (uniqueDiffWithinAt_Ici (1:ℝ))
  rw [diff.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) 1 (by simp))] at l
  rw [diff.derivWithin (uniqueDiffWithinAt_Ici (1:ℝ))] at r
  linarith
