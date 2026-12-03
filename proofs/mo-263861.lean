import OMAStatements.S_mo_263861
import Mathlib

namespace OMA.P_mo_263861

open OMA.S_mo_263861 MeasureTheory
open scoped ENNReal

private lemma continuous_pathLength (k : ℕ) :
    Continuous (fun t : Plane × Plane × (Fin k → Plane) => pathLength k t.1 t.2.1 t.2.2) := by
  induction k with
  | zero =>
    change Continuous (fun t : Plane × Plane × (Fin 0 → Plane) => dist t.1 t.2.1)
    exact continuous_fst.dist (continuous_fst.comp continuous_snd)
  | succ k ih =>
    change Continuous (fun t : Plane × Plane × (Fin (k + 1) → Plane) =>
      dist t.1 (t.2.2 0) + pathLength k (t.2.2 0) t.2.1 (fun j => t.2.2 j.succ))
    have h0 : Continuous (fun t : Plane × Plane × (Fin (k + 1) → Plane) => t.2.2 0) :=
      (continuous_apply (0 : Fin (k + 1))).comp (continuous_snd.comp continuous_snd)
    have htail : Continuous (fun t : Plane × Plane × (Fin (k + 1) → Plane) =>
        fun j : Fin k => t.2.2 j.succ) :=
      continuous_pi fun j => (continuous_apply j.succ).comp (continuous_snd.comp continuous_snd)
    have h1 : Continuous (fun t : Plane × Plane × (Fin (k + 1) → Plane) => dist t.1 (t.2.2 0)) :=
      continuous_fst.dist h0
    have h2 : Continuous (fun t : Plane × Plane × (Fin (k + 1) → Plane) =>
        pathLength k (t.2.2 0) t.2.1 (fun j => t.2.2 j.succ)) :=
      ih.comp (h0.prodMk ((continuous_fst.comp continuous_snd).prodMk htail))
    exact h1.add h2

theorem solution :
    (∀ (p q : Plane) (L : ℝ), hopVolume 0 p q L = if dist p q ≤ L then 1 else 0) ∧
    (∀ (k : ℕ) (p q : Plane) (L : ℝ), hopVolume (k + 1) p q L =
      ∫⁻ x : Plane, hopVolume k x q (L - dist p x)) := by
  constructor
  · intro p q L
    unfold hopVolume pathLength
    split_ifs with h
    · have huniv : {xs : Fin 0 → Plane | dist p q ≤ L} = Set.univ := by
        ext xs; simp [h]
      rw [huniv]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure Plane))) Set.univ = 1
      simp
    · have hempty : {xs : Fin 0 → Plane | dist p q ≤ L} = ∅ := by
        ext xs; simp [h]
      rw [hempty, measure_empty]
  · intro k p q L
    unfold hopVolume
    let S : Set (Fin (k + 1) → Plane) := {xs | pathLength (k + 1) p q xs ≤ L}
    let e : (Fin (k + 1) → Plane) ≃ᵐ Plane × (Fin k → Plane) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
    let T : Set (Plane × (Fin k → Plane)) :=
      {z | pathLength k z.1 q z.2 ≤ L - dist p z.1}
    have hT_meas : MeasurableSet T := by
      have hcont : Continuous (fun z : Plane × (Fin k → Plane) =>
          pathLength k z.1 q z.2 + dist p z.1) := by
        have h1 : Continuous (fun z : Plane × (Fin k → Plane) => pathLength k z.1 q z.2) :=
          (continuous_pathLength k).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
        have h2 : Continuous (fun z : Plane × (Fin k → Plane) => dist p z.1) :=
          continuous_const.dist continuous_fst
        exact h1.add h2
      have hEq : T = {z : Plane × (Fin k → Plane) | pathLength k z.1 q z.2 + dist p z.1 ≤ L} := by
        ext z; simp only [T, Set.mem_setOf_eq]; exact ⟨fun h => by linarith, fun h => by linarith⟩
      rw [hEq]
      exact (isClosed_le hcont continuous_const).measurableSet
    have hpre : e ⁻¹' T = S := by
      ext xs
      have h1 : (e xs).1 = xs 0 := rfl
      have h2 : (e xs).2 = fun j : Fin k => xs j.succ := by
        ext j; rfl
      simp only [Set.mem_preimage, T, S, Set.mem_setOf_eq, pathLength, h1, h2]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    change volume S = _
    rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply hT_meas]
    rfl

end OMA.P_mo_263861

theorem OMA.solution : type_of% @OMA.S_mo_263861.main :=
  OMA.P_mo_263861.solution
