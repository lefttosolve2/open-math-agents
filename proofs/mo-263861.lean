import OMAStatements.S_mo_263861
import Mathlib

open MeasureTheory
open scoped ENNReal
open OMA.S_mo_263861

lemma OMA.cont_pl (k : ℕ) (q : Plane) :
    Continuous (fun z : Plane × (Fin k → Plane) => pathLength k z.1 q z.2) := by
  induction k with
  | zero =>
    simp only [pathLength]
    exact continuous_fst.dist continuous_const
  | succ k ih =>
    simp only [pathLength]
    have hg : Continuous (fun z : Plane × (Fin (k + 1) → Plane) =>
        ((z.2 0, fun j : Fin k => z.2 j.succ) : Plane × (Fin k → Plane))) := by
      fun_prop
    exact (continuous_fst.dist ((continuous_apply 0).comp continuous_snd)).add (ih.comp hg)

theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  refine ⟨?_, ?_⟩
  · intro p q L
    by_cases h : dist p q ≤ L
    · have : {xs : Fin 0 → Plane | pathLength 0 p q xs ≤ L} = Set.univ := by
        ext xs; simp [pathLength, h]
      rw [hopVolume, this, if_pos h, volume_pi, Measure.pi_univ]
      simp
    · have : {xs : Fin 0 → Plane | pathLength 0 p q xs ≤ L} = ∅ := by
        ext xs; simp [pathLength, h]
      rw [hopVolume, this, if_neg h, measure_empty]
  · intro k p q L
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0 with he
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
    set S' : Set (Plane × (Fin k → Plane)) :=
      {z | dist p z.1 + pathLength k z.1 q z.2 ≤ L} with hS'
    have hmeas : MeasurableSet S' := by
      have hc : Continuous (fun z : Plane × (Fin k → Plane) =>
          dist p z.1 + pathLength k z.1 q z.2) :=
        (continuous_const.dist continuous_fst).add (OMA.cont_pl k q)
      exact (isClosed_le hc continuous_const).measurableSet
    have hpre : {xs : Fin (k + 1) → Plane | pathLength (k + 1) p q xs ≤ L} = e ⁻¹' S' := by
      ext xs
      have h1 : (e xs).1 = xs 0 := rfl
      have h2 : (e xs).2 = fun j : Fin k => xs j.succ := by
        funext j
        simp [he, Fin.tail]
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hS', h1, h2, pathLength]
    rw [hopVolume, hpre, hmp.measure_preimage_equiv]
    have hv : (volume : Measure (Plane × (Fin k → Plane))) = (volume : Measure Plane).prod volume := rfl
    rw [hv, Measure.prod_apply hmeas]
    refine lintegral_congr fun x => ?_
    rw [hopVolume]
    congr 1
    ext ys
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hS']
    constructor <;> intro h <;> linarith
