import OMAStatements.S_mo_263861
import Mathlib

theorem W246_cont (q : OMA.S_mo_263861.Plane) : ∀ k : ℕ,
    Continuous (fun z : OMA.S_mo_263861.Plane × (Fin k → OMA.S_mo_263861.Plane) =>
      OMA.S_mo_263861.pathLength k z.1 q z.2) := by
  intro k
  induction k with
  | zero =>
    simp only [OMA.S_mo_263861.pathLength]
    exact continuous_fst.dist continuous_const
  | succ k ih =>
    simp only [OMA.S_mo_263861.pathLength]
    have h0 : Continuous (fun z : OMA.S_mo_263861.Plane × (Fin (k+1) → OMA.S_mo_263861.Plane) =>
        z.2 0) := (continuous_apply 0).comp continuous_snd
    have hs : Continuous (fun z : OMA.S_mo_263861.Plane × (Fin (k+1) → OMA.S_mo_263861.Plane) =>
        (z.2 0, fun j : Fin k => z.2 j.succ)) :=
      h0.prodMk (continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd)
    exact (continuous_fst.dist h0).add (ih.comp hs)

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  refine ⟨?_, ?_⟩
  · intro p q L
    unfold OMA.S_mo_263861.hopVolume
    simp only [OMA.S_mo_263861.pathLength]
    split_ifs with h
    · simp only [h, Set.ofPred_true]
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]
      simp
    · simp [h]
  · intro k p q L
    unfold OMA.S_mo_263861.hopVolume
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => OMA.S_mo_263861.Plane) 0
    rw [← hmp.symm.measure_preimage_equiv]
    set T := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => OMA.S_mo_263861.Plane) 0).symm
      ⁻¹' {xs : Fin (k+1) → OMA.S_mo_263861.Plane |
        OMA.S_mo_263861.pathLength (k+1) p q xs ≤ L} with hT
    have hT' : T = {z : OMA.S_mo_263861.Plane × (Fin k → OMA.S_mo_263861.Plane) |
        dist p z.1 + OMA.S_mo_263861.pathLength k z.1 q z.2 ≤ L} := by
      rw [hT]
      ext z
      simp [OMA.S_mo_263861.pathLength, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hTm : MeasurableSet T := by
      rw [hT']
      exact measurableSet_le
        ((continuous_const.dist continuous_fst).add (W246_cont q k)).measurable
        measurable_const
    rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
    apply lintegral_congr
    intro x
    congr 1
    rw [hT']
    ext ys
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
