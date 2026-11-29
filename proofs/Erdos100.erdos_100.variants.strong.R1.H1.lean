import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1

/-!
# Proof of `OMA.R_Erdos100_erdos_100_variants_strong_R1.H1`

Enumerates `A : Finset ℝ²` into coordinates `(x i, y i)` via `Fintype.equivFinOfCardEq`,
expresses `dist p q = √((x i - x j)^2 + (y i - y j)^2)`, and transfers the
attained pair lower bound `((n - 1 : ℕ) : ℝ)^2 ≤ (x i - x j)^2 + (y i - y j)^2`
to `Metric.diam (A : Set ℝ²) ≥ n - 1` via `Metric.dist_le_diam_of_mem`.
-/

open scoped EuclideanGeometry Classical

private lemma dist_eq_sqrt_coords (p q : ℝ²) :
    dist p q = Real.sqrt ((p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1.H1 := by
  rintro ⟨N₀, hN₀⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun n hn A hcard hsep => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  let e : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let x : Fin n → ℝ := fun i => (e i).1.ofLp 0
  let y : Fin n → ℝ := fun i => (e i).1.ofLp 1
  have hdist_eq : ∀ i j : Fin n,
      dist (e i).1 (e j).1 = Real.sqrt ((x i - x j) ^ 2 + (y i - y j) ^ 2) :=
    fun i j => dist_eq_sqrt_coords (e i).1 (e j).1
  have hinj : ∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j) := by
    intro i j hij hxy
    apply hij
    apply e.injective
    apply Subtype.ext
    ext coord
    fin_cases coord
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  have hsep' : ∀ i₁ j₁ i₂ j₂ : Fin n,
      Real.sqrt ((x i₁ - x j₁) ^ 2 + (y i₁ - y j₁) ^ 2) ≠
        Real.sqrt ((x i₂ - x j₂) ^ 2 + (y i₂ - y j₂) ^ 2) →
      1 ≤ |Real.sqrt ((x i₁ - x j₁) ^ 2 + (y i₁ - y j₁) ^ 2) -
        Real.sqrt ((x i₂ - x j₂) ^ 2 + (y i₂ - y j₂) ^ 2)| := by
    intro i₁ j₁ i₂ j₂ hne
    rw [← hdist_eq i₁ j₁, ← hdist_eq i₂ j₂] at hne ⊢
    exact hsep (e i₁).1 (e j₁).1 (e i₂).1 (e j₂).1 (e i₁).2 (e j₁).2 (e i₂).2 (e j₂).2 hne
  obtain ⟨i, j, hsq⟩ := hN₀ n hnN₀ x y hinj hsep'
  have hd_ge : ((n - 1 : ℕ) : ℝ) ≤ dist (e i).1 (e j).1 := by
    rw [hdist_eq]
    have hnn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  have hle_diam : dist (e i).1 (e j).1 ≤ Metric.diam (A : Set ℝ²) :=
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr (e i).2)
      (Finset.mem_coe.mpr (e j).2)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  linarith
