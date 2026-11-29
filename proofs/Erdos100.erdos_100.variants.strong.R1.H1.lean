import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1

open scoped EuclideanGeometry

private lemma dist_eq_sqrt_coords (p q : ℝ²) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1.H1 := by
  rintro ⟨N₀, hN₀⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun n hn A hcard hsep => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  let e : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let x : Fin n → ℝ := fun i => (e i : ℝ²) 0
  let y : Fin n → ℝ := fun i => (e i : ℝ²) 1
  have hdist : ∀ i j : Fin n,
      dist (e i : ℝ²) (e j : ℝ²) = Real.sqrt ((x i - x j) ^ 2 + (y i - y j) ^ 2) :=
    fun i j => dist_eq_sqrt_coords (e i : ℝ²) (e j : ℝ²)
  have hdistinct : ∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j) := by
    intro i j hij heq
    apply hij
    apply e.injective
    apply Subtype.ext
    ext k
    fin_cases k
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  have hsep' : ∀ i₁ j₁ i₂ j₂ : Fin n,
      Real.sqrt ((x i₁ - x j₁) ^ 2 + (y i₁ - y j₁) ^ 2) ≠
        Real.sqrt ((x i₂ - x j₂) ^ 2 + (y i₂ - y j₂) ^ 2) →
      1 ≤ |Real.sqrt ((x i₁ - x j₁) ^ 2 + (y i₁ - y j₁) ^ 2) -
        Real.sqrt ((x i₂ - x j₂) ^ 2 + (y i₂ - y j₂) ^ 2)| := by
    intro i₁ j₁ i₂ j₂ hne
    rw [← hdist i₁ j₁, ← hdist i₂ j₂] at hne ⊢
    exact hsep (e i₁) (e j₁) (e i₂) (e j₂) (e i₁).2 (e j₁).2 (e i₂).2 (e j₂).2 hne
  obtain ⟨i, j, hij⟩ := hN₀ n hn0 x y hdistinct hsep'
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    rw [← hsub]
    exact Nat.cast_nonneg _
  have hle_dist : (n : ℝ) - 1 ≤ dist (e i : ℝ²) (e j : ℝ²) := by
    rw [hdist i j]
    calc
      (n : ℝ) - 1 = Real.sqrt (((n : ℝ) - 1) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ = Real.sqrt (((n - 1 : ℕ) : ℝ) ^ 2) := by rw [hsub]
      _ ≤ Real.sqrt ((x i - x j) ^ 2 + (y i - y j) ^ 2) := Real.sqrt_le_sqrt hij
  have hdiam : dist (e i : ℝ²) (e j : ℝ²) ≤ Metric.diam (A : Set ℝ²) :=
    Metric.dist_le_diam_of_mem (Finset.finite_toSet A).isBounded (e i).2 (e j).2
  exact le_trans hle_dist hdiam
