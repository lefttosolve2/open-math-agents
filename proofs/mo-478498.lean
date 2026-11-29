import OMAStatements.S_mo_478498

private def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 => a)

private lemma dist_vec1 (a b : ℝ) : dist (vec1 a) (vec1 b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp [vec1, Real.dist_eq]
  exact Real.sqrt_sq_eq_abs (a - b)

private lemma vec1_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x.ofLp 0 = y.ofLp 0) : x = y := by
  ext i
  fin_cases i
  exact h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478498.main) := by
  intro hmain
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 < 1}
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 = 0 ∨ 1 < x.ofLp 0}
  have hP : OMA.S_mo_478498.IsSemialgebraic P := by
    refine ⟨1, fun _ => [], fun _ => [1 - MvPolynomial.X 0], ?_⟩
    ext x
    simp [P, sub_pos]
  have hQ : OMA.S_mo_478498.IsSemialgebraic Q := by
    refine ⟨2, ![([MvPolynomial.X 0]), []], ![[], [MvPolynomial.X 0 - 1]], ?_⟩
    ext x
    simp [Q, Fin.exists_fin_two, sub_pos]
  have hPQ : P ∩ Q = {vec1 0} := by
    ext x
    constructor
    · rintro ⟨hxP, hxQ | hxQ⟩
      · exact vec1_ext hxQ
      · exact absurd hxQ (not_lt.mpr (le_of_lt hxP))
    · rintro rfl
      refine ⟨?_, Or.inl rfl⟩
      show (0 : ℝ) < 1
      norm_num
  have hne : (P ∩ Q).Nonempty := by
    rw [hPQ]
    exact ⟨vec1 0, rfl⟩
  obtain ⟨C, _, θ, _, hbound⟩ := hmain 1 P Q hP hQ hne
  have h1 := hbound (vec1 1)
  have hdistPQ : Metric.infDist (vec1 1) (P ∩ Q) = 1 := by
    rw [hPQ, Metric.infDist_singleton, dist_vec1]
    norm_num
  have hdistP : Metric.infDist (vec1 1) P = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hmem : vec1 (1 - ε) ∈ P := by
      show 1 - ε < 1
      linarith
    calc Metric.infDist (vec1 1) P
        ≤ dist (vec1 1) (vec1 (1 - ε)) := Metric.infDist_le_dist_of_mem hmem
      _ = |1 - (1 - ε)| := dist_vec1 1 (1 - ε)
      _ = ε := by rw [sub_sub_cancel, abs_of_pos hε]
  have hdistQ : Metric.infDist (vec1 1) Q = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hmem : vec1 (1 + ε) ∈ Q := Or.inr (by show (1 : ℝ) < 1 + ε; linarith)
    calc Metric.infDist (vec1 1) Q
        ≤ dist (vec1 1) (vec1 (1 + ε)) := Metric.infDist_le_dist_of_mem hmem
      _ = |1 - (1 + ε)| := dist_vec1 1 (1 + ε)
      _ = ε := by rw [sub_add_cancel_left, abs_neg, abs_of_pos hε]
  rw [hdistPQ, hdistP, hdistQ, Real.one_rpow, max_self, mul_zero] at h1
  linarith
