import OMAStatements.S_arxiv_2104_07492

open OMA.S_arxiv_2104_07492

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07492.main := by
  intro ι eigen q n a₀ a heigen hanti ⟨c, C, hc, hq⟩
  have hpos_n : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  let δ : ℝ := c / (2 * (n + 1 : ℕ))
  have hδ : 0 < δ := by positivity
  let noise : Fin (n + 1) → ι → ℝ := fun i k => Real.sqrt (δ * eigen k ^ (a i))
  let q₀ : ι → ℝ := fun k => Real.sqrt ((q k)^2 - ∑ i : Fin (n + 1), (noise i k)^2)
  have heigen_pos : ∀ k (x : ℝ), 0 < eigen k ^ x := fun k x =>
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (heigen k)) x
  have hnoise_sq : ∀ i k, (noise i k)^2 = δ * eigen k ^ (a i) := fun i k =>
    Real.sq_sqrt (mul_nonneg hδ.le (heigen_pos k (a i)).le)
  have ha_lt : ∀ i : Fin (n + 1), a i < a₀ := fun i => by
    have h0 : (0 : Fin (n + 2)) < i.succ := Fin.succ_pos i
    simpa [Fin.cons_zero, Fin.cons_succ] using hanti h0
  have hsum_le : ∀ k, ∑ i : Fin (n + 1), (noise i k)^2 ≤ (c / 2) * eigen k ^ a₀ := fun k => by
    calc ∑ i : Fin (n + 1), (noise i k)^2
        = ∑ i : Fin (n + 1), δ * eigen k ^ (a i) := Finset.sum_congr rfl fun i _ => hnoise_sq i k
      _ ≤ ∑ _i : Fin (n + 1), δ * eigen k ^ a₀ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (heigen k) (ha_lt i).le) hδ.le
      _ = (n + 1 : ℕ) * (δ * eigen k ^ a₀) := by simp
      _ = (c / 2) * eigen k ^ a₀ := by
          dsimp [δ]
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hpos_n.ne'
          field_simp [hne]
  have hq0_sq : ∀ k, (q₀ k)^2 = (q k)^2 - ∑ i : Fin (n + 1), (noise i k)^2 := fun k => by
    refine Real.sq_sqrt ?_
    have hpos_pow : 0 < (c / 2) * eigen k ^ a₀ := mul_pos (half_pos hc) (heigen_pos k a₀)
    linarith [(hq k).1, hsum_le k]
  refine ⟨q₀, noise, ⟨c / 2, C, by positivity, fun k => ?_⟩, fun i => ⟨δ, δ, hδ, fun k => ?_⟩, fun k => ?_⟩
  · rw [hq0_sq k]
    constructor
    · linarith [(hq k).1, hsum_le k]
    · have hnn : 0 ≤ ∑ i : Fin (n + 1), (noise i k)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith [(hq k).2]
  · rw [hnoise_sq i k]
    exact ⟨le_rfl, le_rfl⟩
  · rw [hq0_sq k]
    ring
