import OMAStatements.S_mo_467391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  intro f
  refine ⟨fun ξ => ?_, fun hc => ?_⟩
  · apply MeasureTheory.integral_eq_zero_of_ae
    have h : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ∉ ({0} : Set ℝ) :=
      (Set.countable_singleton (0:ℝ)).ae_notMem _
    filter_upwards [h] with x hx
    have hx' : x ≠ 0 := by simpa using hx
    simp [f, hx']
  · have h1 : IsOpen (f ⁻¹' Set.Ioi (1/2)) := hc.isOpen_preimage _ isOpen_Ioi
    have h2 : f ⁻¹' Set.Ioi (1/2) = {0} := by
      ext x
      by_cases hx : x = 0
      · subst hx
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, f]
        norm_num
      · simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, f, hx]
        norm_num
    rw [h2] at h1
    exact not_isOpen_singleton (0:ℝ) h1
