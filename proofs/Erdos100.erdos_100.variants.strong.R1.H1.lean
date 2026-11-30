import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1

open Filter EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1.H1 := by
  unfold OMA.R_Erdos100_erdos_100_variants_strong_R1.H1
  rintro ⟨N₀, hN⟩
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  intro A hA hsep
  have hN0 : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  subst hA
  set e : Fin A.card ≃ {p // p ∈ A} := A.equivFin.symm with he
  have hd : ∀ p q : EuclideanSpace ℝ (Fin 2),
      dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    intro p q
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  obtain ⟨i, j, hij⟩ := hN A.card hN0 (fun i => (e i : EuclideanSpace ℝ (Fin 2)) 0)
    (fun i => (e i : EuclideanSpace ℝ (Fin 2)) 1) (by
      intro i j hne heq
      apply hne
      apply e.injective
      apply Subtype.ext
      apply PiLp.ext
      intro k
      simp only [Prod.mk.injEq] at heq
      fin_cases k
      · exact heq.1
      · exact heq.2) (by
      intro i₁ j₁ i₂ j₂ hne
      rw [← hd, ← hd] at hne ⊢
      exact hsep _ _ _ _ (e i₁).2 (e j₁).2 (e i₂).2 (e j₂).2 hne)
  have hdist : (((A.card - 1 : ℕ) : ℝ)) ≤ dist (e i : EuclideanSpace ℝ (Fin 2)) (e j) := by
    rw [hd]
    exact Real.le_sqrt_of_sq_le hij
  have hb : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 2))) := A.finite_toSet.isBounded
  have hdiam := Metric.dist_le_diam_of_mem hb (e i).2 (e j).2
  have hc : (((A.card - 1 : ℕ) : ℝ)) = (A.card : ℝ) - 1 := by
    rw [Nat.cast_sub hn1]; simp
  rw [hc] at hdist
  rw [ge_iff_le]
  linarith
