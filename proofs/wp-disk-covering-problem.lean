import OMAStatements.S_wp_disk_covering_problem

open Set Metric OMA.S_wp_disk_covering_problem

private theorem q1 (n : ℕ) (hn : 0 < n) :
    ∃ r : ℝ, IsLeast {radius | IsCoveringRadius n radius} r := by
  classical
  let K : Set (ℝ × (Fin n → Plane)) :=
    Icc 0 1 ×ˢ pi univ (fun _ : Fin n => closedBall (0 : Plane) 2)
  let C : Set (ℝ × (Fin n → Plane)) :=
    {q | ∀ x ∈ closedBall (0 : Plane) 1, ∃ i : Fin n, dist x (q.2 i) ≤ q.1}
  have z1 : IsCompact K :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have z4 : IsClosed C := by
    have z7 : C = ⋂ x : Plane, ⋂ _ : x ∈ closedBall (0 : Plane) 1,
        ⋃ i : Fin n, {q : ℝ × (Fin n → Plane) | dist x (q.2 i) ≤ q.1} := by
      ext q
      simp [C]
    rw [z7]
    refine isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iUnion_of_finite fun i => ?_
    exact isClosed_le (continuous_const.dist ((continuous_apply i).comp continuous_snd))
      continuous_fst
  have z2 : (K ∩ C).Nonempty := by
    refine ⟨(1, fun _ => 0), ⟨?_, ?_⟩⟩
    · simp [K]
    · exact fun x hx => ⟨⟨0, hn⟩, hx⟩
  obtain ⟨r, hr⟩ := ((z1.inter_right z4).image continuous_fst).exists_isLeast
    (z2.image Prod.fst)
  obtain ⟨q, ⟨z8, hqC⟩, rfl⟩ := hr.1
  refine ⟨q.1, ⟨⟨q.2, ?_⟩, ?_⟩⟩
  · intro x hx
    exact mem_iUnion.mpr (hqC x hx)
  · intro r' z9
    by_cases hle : r' ≤ 1
    · obtain ⟨z0, hcover⟩ := z9
      have z10 : 0 ≤ r' := by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (show (0 : Plane) ∈ closedBall 0 1 by simp))
        exact dist_nonneg.trans hi
      let boundedCenters (i : Fin n) : Plane :=
        if z0 i ∈ closedBall (0 : Plane) 2 then z0 i else 0
      have z3 : (r', boundedCenters) ∈ K := by
        refine ⟨⟨z10, hle⟩, ?_⟩
        intro i hi
        dsimp [boundedCenters]
        split
        · assumption
        · simp
      have z6 : (r', boundedCenters) ∈ C := by
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
        refine ⟨i, ?_⟩
        have z5 : z0 i ∈ closedBall (0 : Plane) 2 := by
          have z11 : dist (z0 i) x ≤ r' := by simpa [dist_comm] using hi
          change dist (z0 i) 0 ≤ 2
          change dist x 0 ≤ 1 at hx
          linarith [dist_triangle (z0 i) x (0 : Plane)]
        simpa only [boundedCenters, if_pos z5] using (mem_closedBall.mp hi)
      exact hr.2 ⟨(r', boundedCenters), ⟨z3, z6⟩, rfl⟩
    · exact le_trans z8.1.2 (le_of_not_ge hle)

theorem OMA.solution : type_of% @OMA.S_wp_disk_covering_problem.main := by
  classical
  choose r hr using q1
  exact ⟨fun n => if hn : 0 < n then r n hn else 0, fun n hn => by simpa [hn] using hr n hn⟩