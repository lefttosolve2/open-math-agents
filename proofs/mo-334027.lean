import OMAStatements.S_mo_334027
import Mathlib

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334027.main) := by
  intro h
  let N : Set ℝ := Set.Ioi 0
  have hN : IsOpen N := isOpen_Ioi
  let v : ℝ → ℝ := fun _ => 1
  have hv : IntegrableOn v (Icc (0 : ℝ) 1) := by
    refine integrableOn_const (hs := ?_)
    rw [Real.volume_Icc]
    norm_num
  have hz : volume ({a : ℝ | a ≤ 0} ∩ Icc 0 1) = 0 := by
    have he : ({a : ℝ | a ≤ 0} ∩ Icc (0 : ℝ) 1) = ({0} : Set ℝ) := by
      ext a
      constructor
      · intro ha
        simp only [mem_inter_iff, mem_setOf_eq, mem_Icc] at ha
        simp [le_antisymm ha.1 ha.2.1]
      · intro ha
        subst a
        simp
    rw [he]
    simp
  have ha : ∀ᵐ x ∂volume.restrict (Icc 0 1),
      OMA.S_mo_334027.rep 0 v x ∈ N := by
    rw [ae_iff]
    simp [OMA.S_mo_334027.rep, v, N, hz]
  have hend := h N hN 0 v hv ha
  have hz' : OMA.S_mo_334027.rep 0 v 0 ∈ N := hend.1
  simpa [OMA.S_mo_334027.rep, N] using hz'
