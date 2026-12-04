import OMAStatements.S_mo_263861

open MeasureTheory OMA.S_mo_263861 Set

private lemma path_cont (q : Plane) (k : ℕ) :
    Continuous (fun z : Plane × (Fin k → Plane) => pathLength k z.1 q z.2) := by
  induction k with
  | zero => exact continuous_fst.dist continuous_const
  | succ k ih =>
    exact (continuous_fst.dist ((continuous_apply 0).comp continuous_snd)).add
      (ih.comp (show Continuous (fun z : Plane × (Fin (k+1) → Plane) =>
        (z.2 0,fun j : Fin k => z.2 j.succ)) by fun_prop))

theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  constructor
  · intro p q L
    have hv : (volume : Measure (Fin 0 → Plane)) univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure Plane)) univ = 1
      simp [Measure.pi_univ]
    by_cases h : dist p q ≤ L <;> simp [hopVolume, pathLength, h, hv]
  · intro k p q L
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Plane) 0
    let S : Set (Plane × (Fin k → Plane)) :=
      {z | dist p z.1 + pathLength k z.1 q z.2 ≤ L}
    have hm : MeasurableSet S := isClosed_le
      ((continuous_const.dist continuous_fst).add (path_cont q k)) continuous_const |>.measurableSet
    have he : {z : Fin (k+1) → Plane | pathLength (k+1) p q z ≤ L} = e ⁻¹' S := by
      ext z
      change (_ + pathLength k (z 0) q (fun j => z j.succ) ≤ L) ↔
        (_ + pathLength k (z 0) q (fun j => z ((0 : Fin (k+1)).succAbove j)) ≤ L)
      simp [e, MeasurableEquiv.piFinSuccAbove]
    unfold hopVolume
    rw [he, (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => Plane) 0).measure_preimage hm.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply hm]
    apply lintegral_congr
    intro z
    congr 1
    ext x
    change (dist p z + pathLength k z q x ≤ L) ↔ pathLength k z q x ≤ L-dist p z
    constructor <;> intro h <;> linarith
