import OMAStatements.S_mo_124919

theorem OMA.solution : type_of% @OMA.S_mo_124919.main := by
  intro V _ _ _ A B C hnc
  have hBACnc : ¬ Collinear ℝ ({B, A, C} : Set V) := by
    simpa [Set.insert_comm] using hnc
  have hBCAnc : ¬ Collinear ℝ ({B, C, A} : Set V) := by
    rwa [Set.insert_comm, Set.pair_comm] at hnc
  have hCABnc : ¬ Collinear ℝ ({C, A, B} : Set V) := by
    rwa [Set.insert_comm, Set.pair_comm] at hBCAnc
  have hCBAnc : ¬ Collinear ℝ ({C, B, A} : Set V) := by
    simpa [Set.insert_comm] using hBCAnc
  constructor
  · intro hg
    constructor
    · have hle : EuclideanGeometry.angle C B A ≤ EuclideanGeometry.angle C A B := by
        rw [EuclideanGeometry.angle_comm C B A, EuclideanGeometry.angle_comm C A B]
        exact hg.1
      have hd := (EuclideanGeometry.angle_le_iff_dist_le hCABnc).mp hle
      rw [dist_comm C A, dist_comm C B] at hd
      exact hd
    · have hle : EuclideanGeometry.angle B C A ≤ EuclideanGeometry.angle B A C := by
        rw [EuclideanGeometry.angle_comm B C A]
        exact hg.2
      have hd := (EuclideanGeometry.angle_le_iff_dist_le hBACnc).mp hle
      rw [dist_comm B A] at hd
      exact hd
  · intro hl
    constructor
    · have hle : EuclideanGeometry.angle C A B ≤ EuclideanGeometry.angle C B A := by
        rw [EuclideanGeometry.angle_comm C A B, EuclideanGeometry.angle_comm C B A]
        exact hl.1
      have hd := (EuclideanGeometry.angle_le_iff_dist_le hCBAnc).mp hle
      rw [dist_comm C B, dist_comm C A] at hd
      exact hd
    · have hle : EuclideanGeometry.angle B A C ≤ EuclideanGeometry.angle B C A := by
        rw [EuclideanGeometry.angle_comm B C A]
        exact hl.2
      have hd := (EuclideanGeometry.angle_le_iff_dist_le hBCAnc).mp hle
      rw [dist_comm B A] at hd
      exact hd


