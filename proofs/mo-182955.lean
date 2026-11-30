import OMAStatements.S_mo_182955

open MeasureTheory ProbabilityTheory OMA.S_mo_182955
open scoped ENNReal

namespace OMA

private def separated (r : ℝ) (k : ℕ) (D : Set Plane) : Set (Fin k → Plane) :=
  {x | (∀ i, x i ∈ D) ∧ ∀ i j, i < j → 2 * r ≤ dist (x i) (x j)}

private theorem measurableSet_separated (r : ℝ) (k : ℕ) {D : Set Plane}
    (hD : MeasurableSet D) : MeasurableSet (separated r k D) := by
  change MeasurableSet ({x : Fin k → Plane | ∀ i, x i ∈ D} ∩
    {x : Fin k → Plane | ∀ i j, i < j → 2 * r ≤ dist (x i) (x j)})
  apply MeasurableSet.inter
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hD
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ : i < j => ?_
    exact measurableSet_le measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply j))

private theorem insertion_eq_measure (μ : Measure Plane) [IsProbabilityMeasure μ] (r : ℝ)
    (k : ℕ) (D : Set Plane) (hD : MeasurableSet D) :
    (Measure.pi fun _ : Fin k => μ) (separated r k D) = insertion μ r k D := by
  induction k generalizing D with
  | zero =>
    have h : separated r 0 D = Set.univ := by ext; simp [separated]
    rw [h, measure_univ]
    rfl
  | succ k ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0).symm
    have he : MeasurePreserving e
        (μ.prod (Measure.pi fun _ : Fin k => μ)) (Measure.pi fun _ : Fin (k + 1) => μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm
    have hmeas := measurableSet_separated r (k + 1) hD
    rw [← he.map_eq, Measure.map_apply he.measurable hmeas, Measure.prod_apply (e.measurable hmeas)]
    change (∫⁻ x, (Measure.pi fun _ : Fin k => μ)
        (Prod.mk x ⁻¹' (e ⁻¹' separated r (k + 1) D)) ∂μ) =
      ∫⁻ x in D, insertion μ r k (D \ Metric.ball x (2 * r)) ∂μ
    rw [← lintegral_indicator hD]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx, ← ih _ (hD.diff Metric.isOpen_ball.measurableSet)]
      congr 1
      ext v
      have h0 : e (x, v) 0 = x := by simp [e]
      have hs (i : Fin k) : e (x, v) i.succ = v i := by
        simp [e]
      change ((∀ i, e (x, v) i ∈ D) ∧ _) ↔ ((∀ i, v i ∈ D \ Metric.ball x (2 * r)) ∧ _)
      constructor
      · rintro ⟨hmem, hdist⟩
        refine ⟨fun i => ⟨hs i ▸ hmem i.succ, ?_⟩, ?_⟩
        · have hi := hdist 0 i.succ (Fin.succ_pos i)
          simpa [h0, hs, Metric.mem_ball, dist_comm, not_lt] using hi
        · intro i j hij
          simpa [hs] using hdist i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
      · rintro ⟨hmem, hdist⟩
        constructor
        · intro i
          refine Fin.cases (by simpa [h0] using hx) (fun j => by simpa [hs] using (hmem j).1) i
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (by simp) (fun j' _ => ?_) j
            simpa [h0, hs, Metric.mem_ball, dist_comm, not_lt] using (hmem j').2
          · refine Fin.cases (by simp) (fun j' hij => ?_) j
            simpa [hs] using hdist i' j' (Fin.succ_lt_succ_iff.mp hij)
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' (e ⁻¹' separated r (k + 1) D) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact hx (by simpa [e] using hv.1 0)
      rw [hempty, measure_empty]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_182955.main := by
  intro S _ h₀ htop k r _
  dsimp only
  let μ := ProbabilityTheory.cond volume S
  let : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite h₀ htop
  simpa [separated] using insertion_eq_measure μ r k Set.univ MeasurableSet.univ
