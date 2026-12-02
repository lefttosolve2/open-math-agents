import OMAReductions.R_oeis_a299794_R1

open OMA.S_oeis_a299794

lemma finite_P_a299794 (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply Set.Finite.subset (Set.finite_Icc (0, 0, 0, 0) (n * n, n * n, n * n, n * n))
  intro t ht
  rcases ht with ⟨hsum, hyx, hzw, hp1, hp2⟩
  rcases t with ⟨x, y, z, w⟩
  simp only [Set.mem_Icc] at *
  constructor
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · have hx2 : x * x ≤ n * n := by nlinarith
    have hy2 : y * y ≤ n * n := by nlinarith
    have hz2 : z * z ≤ n * n := by nlinarith
    have hw2 : w * w ≤ n * n := by nlinarith
    exact ⟨le_trans (Nat.le_mul_self x) hx2, le_trans (Nat.le_mul_self y) hy2,
      le_trans (Nat.le_mul_self z) hz2, le_trans (Nat.le_mul_self w) hw2⟩

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a299794_R1.H1 := by
  unfold OMA.R_oeis_a299794_R1.H1
  intro n hn0 hn
  interval_cases n
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 1)).mpr
    refine ⟨(1, 0, 0, 0), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 2)).mpr
    refine ⟨(1, 1, 1, 1), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 3)).mpr
    refine ⟨(1, 0, 2, 2), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 4)).mpr
    refine ⟨(4, 0, 0, 0), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 5)).mpr
    refine ⟨(4, 0, 0, 3), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 6)).mpr
    refine ⟨(1, 1, 3, 5), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 7)).mpr
    refine ⟨(4, 4, 1, 4), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 8)).mpr
    refine ⟨(4, 4, 4, 4), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 9)).mpr
    refine ⟨(1, 0, 4, 8), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 10)).mpr
    refine ⟨(1, 1, 7, 7), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 11)).mpr
    refine ⟨(4, 4, 5, 8), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 12)).mpr
    refine ⟨(4, 0, 8, 8), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 13)).mpr
    refine ⟨(4, 0, 3, 12), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 14)).mpr
    refine ⟨(1, 1, 5, 13), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 15)).mpr
    refine ⟨(4, 4, 7, 12), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 16)).mpr
    refine ⟨(16, 0, 0, 0), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 17)).mpr
    refine ⟨(1, 0, 12, 12), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 18)).mpr
    refine ⟨(4, 4, 6, 16), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 19)).mpr
    refine ⟨(1, 0, 6, 18), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 20)).mpr
    refine ⟨(16, 0, 0, 12), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 21)).mpr
    refine ⟨(4, 0, 5, 20), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 22)).mpr
    refine ⟨(1, 1, 11, 19), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 23)).mpr
    refine ⟨(16, 16, 1, 4), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 24)).mpr
    refine ⟨(4, 4, 12, 20), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 25)).mpr
    refine ⟨(4, 4, 8, 23), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 26)).mpr
    refine ⟨(1, 1, 7, 25), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 27)).mpr
    refine ⟨(4, 4, 11, 24), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 28)).mpr
    refine ⟨(16, 16, 4, 16), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 29)).mpr
    refine ⟨(4, 4, 5, 28), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 30)).mpr
    refine ⟨(1, 1, 13, 27), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 31)).mpr
    refine ⟨(4, 4, 20, 23), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 32)).mpr
    refine ⟨(16, 16, 16, 16), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 33)).mpr
    refine ⟨(1, 0, 8, 32), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 34)).mpr
    refine ⟨(1, 1, 23, 25), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 35)).mpr
    refine ⟨(1, 0, 18, 30), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 36)).mpr
    refine ⟨(4, 0, 16, 32), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 37)).mpr
    refine ⟨(16, 16, 4, 29), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 38)).mpr
    refine ⟨(4, 4, 16, 34), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 39)).mpr
    refine ⟨(4, 4, 20, 33), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 40)).mpr
    refine ⟨(4, 4, 28, 28), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 41)).mpr
    refine ⟨(4, 0, 12, 39), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 42)).mpr
    refine ⟨(1, 1, 9, 41), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 43)).mpr
    refine ⟨(34, 2, 8, 25), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 44)).mpr
    refine ⟨(16, 16, 20, 32), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 45)).mpr
    refine ⟨(4, 0, 28, 35), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 46)).mpr
    refine ⟨(4, 4, 22, 40), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 47)).mpr
    refine ⟨(16, 16, 4, 41), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 48)).mpr
    refine ⟨(16, 0, 32, 32), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 49)).mpr
    refine ⟨(4, 0, 9, 48), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 50)).mpr
    refine ⟨(1, 1, 17, 47), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 51)).mpr
    refine ⟨(1, 0, 10, 50), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 52)).mpr
    refine ⟨(16, 0, 12, 48), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 53)).mpr
    refine ⟨(4, 4, 29, 44), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 54)).mpr
    refine ⟨(4, 0, 14, 52), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 55)).mpr
    refine ⟨(4, 4, 17, 52), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 56)).mpr
    refine ⟨(4, 4, 20, 52), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 57)).mpr
    refine ⟨(4, 0, 23, 52), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 58)).mpr
    refine ⟨(1, 1, 31, 49), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 59)).mpr
    refine ⟨(4, 4, 40, 43), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 60)).mpr
    refine ⟨(16, 16, 28, 48), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 61)).mpr
    refine ⟨(16, 16, 20, 53), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 62)).mpr
    refine ⟨(1, 1, 11, 61), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 63)).mpr
    refine ⟨(16, 16, 39, 44), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 64)).mpr
    refine ⟨(64, 0, 0, 0), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 65)).mpr
    refine ⟨(16, 0, 0, 63), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 66)).mpr
    refine ⟨(16, 0, 2, 64), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 67)).mpr
    refine ⟨(4, 4, 19, 64), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 68)).mpr
    refine ⟨(4, 0, 48, 48), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 69)).mpr
    refine ⟨(4, 0, 11, 68), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 70)).mpr
    refine ⟨(4, 4, 32, 62), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 71)).mpr
    refine ⟨(4, 4, 28, 65), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 72)).mpr
    refine ⟨(16, 16, 24, 64), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 73)).mpr
    refine ⟨(1, 0, 12, 72), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 74)).mpr
    refine ⟨(4, 4, 40, 62), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 75)).mpr
    refine ⟨(16, 16, 48, 53), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 76)).mpr
    refine ⟨(4, 0, 24, 72), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 77)).mpr
    refine ⟨(4, 0, 27, 72), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 78)).mpr
    refine ⟨(1, 1, 51, 59), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 79)).mpr
    refine ⟨(16, 16, 20, 73), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 80)).mpr
    refine ⟨(64, 0, 0, 48), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 81)).mpr
    refine ⟨(1, 0, 28, 76), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 82)).mpr
    refine ⟨(1, 1, 41, 71), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 83)).mpr
    refine ⟨(4, 4, 56, 61), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 84)).mpr
    refine ⟨(16, 0, 20, 80), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 85)).mpr
    refine ⟨(4, 0, 45, 72), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 86)).mpr
    refine ⟨(1, 1, 13, 85), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 87)).mpr
    refine ⟨(4, 4, 36, 79), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 88)).mpr
    refine ⟨(4, 4, 44, 76), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 89)).mpr
    refine ⟨(34, 2, 19, 80), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 90)).mpr
    refine ⟨(1, 1, 23, 87), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 91)).mpr
    refine ⟨(4, 4, 32, 85), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 92)).mpr
    refine ⟨(64, 64, 4, 16), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩, ⟨5, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 93)).mpr
    refine ⟨(4, 0, 13, 92), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 94)).mpr
    refine ⟨(4, 0, 42, 84), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 95)).mpr
    refine ⟨(4, 4, 23, 92), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 96)).mpr
    refine ⟨(16, 16, 48, 80), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 97)).mpr
    refine ⟨(4, 4, 56, 79), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 98)).mpr
    refine ⟨(1, 1, 41, 89), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 99)).mpr
    refine ⟨(1, 0, 14, 98), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · unfold a
    apply (Set.ncard_pos (finite_P_a299794 100)).mpr
    refine ⟨(16, 16, 32, 92), ?_⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨2, by norm_num⟩, ⟨4, by norm_num⟩⟩
