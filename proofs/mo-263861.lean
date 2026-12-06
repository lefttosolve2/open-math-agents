import OMAStatements.S_mo_263861

/-!
# Proof of Slice Formula for k-Hop Ellipse Volumes (`mo-263861`)

We prove both parts of `OMA.S_mo_263861.main`:
1. For `k = 0`, `Fin 0 → Plane` carries the empty product measure with total volume `1`,
   so `hopVolume 0 p q L` equals `1` when `dist p q ≤ L` and `0` otherwise.
2. For `k + 1`, the measurable equivalence `MeasurableEquiv.piFinSuccAbove (fun _ => Plane) 0`
   preserves Lebesgue `volume` (`volume_preserving_piFinSuccAbove`), reducing the
   `(k + 1)`-hop region to a measurable product region in `Plane × (Fin k → Plane)`.
   Applying `Measure.prod_apply` slices by the first waypoint `x : Plane` and yields
   `∫⁻ x : Plane, hopVolume k x q (L - dist p x)`.
-/

namespace OMA.Proof_mo_263861

open MeasureTheory OMA.S_mo_263861

private theorem continuous_pathLength (k : ℕ) (q : Plane) :
    Continuous (fun z : Plane × (Fin k → Plane) => pathLength k z.1 q z.2) := by
  induction k with
  | zero =>
    simpa [pathLength] using continuous_fst.dist continuous_const
  | succ k ih =>
    have h0 : Continuous (fun z : Plane × (Fin (k + 1) → Plane) => z.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have htail : Continuous (fun z : Plane × (Fin (k + 1) → Plane) =>
        fun j : Fin k => z.2 j.succ) :=
      continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd
    change Continuous (fun z : Plane × (Fin (k + 1) → Plane) =>
      dist z.1 (z.2 0) + pathLength k (z.2 0) q (fun j => z.2 j.succ))
    exact (continuous_fst.dist h0).add (ih.comp (h0.prodMk htail))

end OMA.Proof_mo_263861

open MeasureTheory OMA.S_mo_263861 OMA.Proof_mo_263861 in
/-- Slices `(k+1)`-hop ellipse volume by the first waypoint, starting from the `0`-hop
indicator. -/
theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  constructor
  · intro p q L
    unfold hopVolume pathLength
    by_cases h : dist p q ≤ L
    · have hset : {xs : Fin 0 → Plane | dist p q ≤ L} = Set.univ := by
        ext xs
        simp [h]
      rw [hset, if_pos h]
      have hvol : (volume : Measure (Fin 0 → Plane)) = Measure.pi (fun _ : Fin 0 => volume) := rfl
      rw [hvol, Measure.pi_univ]
      simp
    · have hset : {xs : Fin 0 → Plane | dist p q ≤ L} = ∅ := by
        ext xs
        simp [h]
      rw [hset, if_neg h, measure_empty]
  · intro k p q L
    unfold hopVolume
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
    let S : Set (Plane × (Fin k → Plane)) :=
      {z | dist p z.1 + pathLength k z.1 q z.2 ≤ L}
    have hcont : Continuous (fun z : Plane × (Fin k → Plane) =>
        dist p z.1 + pathLength k z.1 q z.2) :=
      (continuous_const.dist continuous_fst).add (continuous_pathLength k q)
    have hS : MeasurableSet S := measurableSet_Iic.preimage hcont.measurable
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
    have hpre : e ⁻¹' S = {xs : Fin (k + 1) → Plane | pathLength (k + 1) p q xs ≤ L} := by
      ext xs
      simp [e, S, pathLength]
      rfl
    rw [← hpre, hmp.measure_preimage hS.nullMeasurableSet]
    have hprod : (volume : Measure (Plane × (Fin k → Plane))) = volume.prod volume := rfl
    rw [hprod, Measure.prod_apply hS]
    refine lintegral_congr fun x => ?_
    congr 1
    ext ys
    simp [S, le_sub_iff_add_le']
