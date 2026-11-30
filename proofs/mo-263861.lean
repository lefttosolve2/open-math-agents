import OMAStatements.S_mo_263861

open OMA.S_mo_263861 MeasureTheory Set

private theorem pathCont {A : Type*} [TopologicalSpace A] (k : ℕ)
    (p q : A → Plane) (xs : A → Fin k → Plane)
    (hp : Continuous p) (hq : Continuous q) (hx : Continuous xs) :
    Continuous (fun a => pathLength k (p a) (q a) (xs a)) := by
  induction k generalizing p q with
  | zero => exact hp.dist hq
  | succ k ih =>
    have h0 : Continuous (fun a => xs a 0) := (continuous_apply 0).comp hx
    have ht : Continuous (fun a (j : Fin k) => xs a j.succ) :=
      continuous_pi fun j => (continuous_apply j.succ).comp hx
    exact (hp.dist h0).add (ih _ _ _ h0 hq ht)

theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  constructor
  · intro p q L
    by_cases h : dist p q ≤ L
    · simp [hopVolume, pathLength, h]
      change Measure.pi (fun _ : Fin 0 => (volume : Measure Plane)) univ = 1
      exact Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure Plane))
    · simp [hopVolume, pathLength, h]
  · intro k p q L
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
    let s : Set (Plane × (Fin k → Plane)) :=
      {xy | dist p xy.1 + pathLength k xy.1 q xy.2 ≤ L}
    have hS : MeasurableSet s :=
      measurableSet_le (((continuous_const.dist continuous_fst).add
        (pathCont k Prod.fst (fun _ => q) Prod.snd continuous_fst
          continuous_const continuous_snd)).measurable) measurable_const
    have hm := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
    change MeasurePreserving e volume (volume.prod volume) at hm
    have hs : e ⁻¹' s = {xs | pathLength (k + 1) p q xs ≤ L} := by
      ext xs
      rfl
    unfold hopVolume
    rw [← hs, ← Measure.map_apply hm.measurable hS, hm.map_eq, Measure.prod_apply hS]
    apply lintegral_congr
    intro x
    congr 1
    ext ys
    change dist p x + pathLength k x q ys ≤ L ↔ pathLength k x q ys ≤ L - dist p x
    exact le_sub_iff_add_le'.symm
