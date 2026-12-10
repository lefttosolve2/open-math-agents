import OMAStatements.S_mo_410198

noncomputable def mo410198F (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 0 * y 1, y 0 * y 2]

lemma mo410198F_apply0 (y : EuclideanSpace ℝ (Fin 3)) : mo410198F y 0 = y 0 * y 1 := rfl

lemma mo410198F_apply1 (y : EuclideanSpace ℝ (Fin 3)) : mo410198F y 1 = y 0 * y 2 := rfl

lemma mo410198F_affine (j : Fin 3) (u v : EuclideanSpace ℝ (Fin 3))
    (h : ∀ i : Fin 3, i ≠ j → u i = v i) (t : ℝ) :
    mo410198F ((1 - t) • u + t • v) = (1 - t) • mo410198F u + t • mo410198F v := by
  have key : ∀ i, ((1 - t) • u + t • v) i = (1 - t) * u i + t * v i := fun i => by simp
  ext k
  fin_cases k
  · show mo410198F ((1 - t) • u + t • v) 0 = (1 - t) * mo410198F u 0 + t * mo410198F v 0
    rw [mo410198F_apply0, mo410198F_apply0, mo410198F_apply0, key, key]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [h 1 (by decide)]; ring
    · rw [h 0 (by decide)]; ring
    · rw [h 0 (by decide), h 1 (by decide)]; ring
  · show mo410198F ((1 - t) • u + t • v) 1 = (1 - t) * mo410198F u 1 + t * mo410198F v 1
    rw [mo410198F_apply1, mo410198F_apply1, mo410198F_apply1, key, key]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [h 2 (by decide)]; ring
    · rw [h 0 (by decide), h 2 (by decide)]; ring
    · rw [h 0 (by decide)]; ring

lemma mo410198F_surj : Function.Surjective mo410198F := by
  intro z
  refine ⟨WithLp.toLp 2 ![1, z 0, z 1], ?_⟩
  ext k
  fin_cases k
  · show (1 : ℝ) * z 0 = z 0
    ring
  · show (1 : ℝ) * z 1 = z 1
    ring

theorem OMA.solution : type_of% @OMA.S_mo_410198.main := by
  refine ⟨2, 3, by norm_num, mo410198F, mo410198F_affine, WithLp.toLp 2 ![0, 1, 0], ?_,
    1 / 2, by norm_num, ?_⟩
  · rw [Set.range_eq_univ.mpr mo410198F_surj, frontier_univ]
    exact Set.notMem_empty _
  · rintro ⟨ε, hε, hsub⟩
    have hx0 : mo410198F (WithLp.toLp 2 ![0, 1, 0]) = 0 := by
      ext k
      fin_cases k
      · show (0 : ℝ) * 1 = 0
        ring
      · show (0 : ℝ) * 0 = 0
        ring
    set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, ε / 2] with hp
    have hpball : p ∈ Metric.ball (mo410198F (WithLp.toLp 2 ![0, 1, 0])) ε := by
      rw [hx0, Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : p 0 = 0 := rfl
      have h1 : p 1 = ε / 2 := rfl
      rw [h0, h1, norm_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [show (0:ℝ) ^ 2 + (ε / 2) ^ 2 = (ε / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      linarith
    obtain ⟨y, hy, hyp⟩ := hsub hpball
    rw [Metric.mem_ball] at hy
    have hd := PiLp.dist_apply_le y (WithLp.toLp 2 ![0, 1, 0]) 1
    have hx1 : (WithLp.toLp 2 ![(0:ℝ), 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 = 1 := rfl
    rw [hx1, Real.dist_eq] at hd
    have hy1 : 0 < y 1 := by
      have := abs_lt.mp (lt_of_le_of_lt hd hy)
      linarith [this.1]
    have e0 : y 0 * y 1 = 0 := by
      rw [← mo410198F_apply0, hyp]; rfl
    have e1 : y 0 * y 2 = ε / 2 := by
      rw [← mo410198F_apply1, hyp]; rfl
    have hy0 : y 0 = 0 := by
      rcases mul_eq_zero.mp e0 with h | h
      · exact h
      · linarith
    rw [hy0, zero_mul] at e1
    linarith
