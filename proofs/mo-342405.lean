import OMAStatements.S_mo_342405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342405.main := by
  intro C _ hCc hCi
  obtain ⟨p, hp⟩ := hCi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have hballC : Metric.ball p r ⊆ C := hball.trans interior_subset
  obtain ⟨R, hR⟩ := hCc.isBounded.subset_closedBall p
  obtain ⟨T, -, hTf, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall p (2 * R)) (half_pos hr)
  refine ⟨T.ncard, ?_⟩
  intro ι φ hdisj i
  classical
  have hq : ∀ j, ((φ i '' C) ∩ (φ j '' C)).Nonempty →
      (φ i).symm (φ j p) ∈ Metric.closedBall p (2 * R) := by
    rintro j ⟨y, ⟨c1, hc1, rfl⟩, ⟨c2, hc2, hc2e⟩⟩
    rw [Metric.mem_closedBall]
    have e1 : dist ((φ i).symm (φ j p)) p = dist (φ j p) (φ i p) := by
      rw [← (φ i).dist_eq ((φ i).symm (φ j p)) p, (φ i).apply_symm_apply]
    rw [e1]
    have h1 : dist c2 p ≤ R := Metric.mem_closedBall.1 (hR hc2)
    have h2 : dist c1 p ≤ R := Metric.mem_closedBall.1 (hR hc1)
    have d1 : dist (φ j p) (φ j c2) = dist c2 p := by rw [(φ j).dist_eq, dist_comm]
    have d2 : dist (φ i c1) (φ i p) = dist c1 p := (φ i).dist_eq c1 p
    calc dist (φ j p) (φ i p) ≤ dist (φ j p) (φ j c2) + dist (φ j c2) (φ i p) :=
          dist_triangle _ _ _
      _ = dist c2 p + dist c1 p := by rw [d1, hc2e, d2]
      _ ≤ 2 * R := by linarith
  have hS : ∀ j ∈ { j : ι | j ≠ i ∧ ((φ i '' C) ∩ (φ j '' C)).Nonempty },
      ∃ t ∈ T, (φ i).symm (φ j p) ∈ Metric.ball t (r / 2) := by
    rintro j ⟨_, hj⟩
    have := hcover (hq j hj)
    simpa using this
  let f : ι → OMA.S_mo_342405.Plane := fun j =>
    if h : ∃ t ∈ T, (φ i).symm (φ j p) ∈ Metric.ball t (r / 2) then h.choose else p
  have hf : ∀ j ∈ { j : ι | j ≠ i ∧ ((φ i '' C) ∩ (φ j '' C)).Nonempty },
      f j ∈ T ∧ (φ i).symm (φ j p) ∈ Metric.ball (f j) (r / 2) := by
    intro j hj
    have h := hS j hj
    simp only [f, dif_pos h]
    exact h.choose_spec
  have hint : ∀ k, Metric.ball (φ k p) r ⊆ interior (φ k '' C) := by
    intro k
    apply interior_maximal _ Metric.isOpen_ball
    rw [← (φ k).image_ball]
    exact Set.image_mono hballC
  apply Set.ncard_le_ncard_of_injOn f (fun j hj => (hf j hj).1) _ hTf
  intro j hj j' hj' hjj
  by_contra hne
  have h1 := (hf j hj).2
  have h2 := (hf j' hj').2
  rw [hjj] at h1
  rw [Metric.mem_ball] at h1 h2
  have hd : dist ((φ i).symm (φ j' p)) ((φ i).symm (φ j p)) < r := by
    calc dist ((φ i).symm (φ j' p)) ((φ i).symm (φ j p))
        ≤ dist ((φ i).symm (φ j' p)) (f j') + dist (f j') ((φ i).symm (φ j p)) :=
          dist_triangle _ _ _
      _ < r / 2 + r / 2 := by rw [dist_comm (f j') _]; exact add_lt_add h2 h1
      _ = r := by ring
  rw [(φ i).symm.dist_eq] at hd
  have hm1 : φ j' p ∈ interior (φ j '' C) := hint j (Metric.mem_ball.2 hd)
  have hm2 : φ j' p ∈ interior (φ j' '' C) := hint j' (Metric.mem_ball_self hr)
  exact Set.disjoint_left.1 (hdisj j j' hne) hm1 hm2
