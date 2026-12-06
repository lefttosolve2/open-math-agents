import OMAStatements.S_mo_431657

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r s => if (r, s) = (i, j) then 1 else 0
  let A : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![E 0 0, E 0 1, E 1 0, -E 0 1, -E 1 0]
  let b : Fin 5 → ℝ := ![0, 1, 1, -1, -1]
  refine ⟨2, 2, 5, A, b, by decide, ?_⟩
  have cost (x y : Fin 2 → ℝ) :
      (∑ i, (b i - x ⬝ᵥ (A i *ᵥ y)) ^ 2) =
        (x 0 * y 0) ^ 2 + 2 * (1 - x 0 * y 1) ^ 2 + 2 * (1 - x 1 * y 0) ^ 2 := by
    simp [A, b, E, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rintro ⟨x, y, h⟩
  let c := (x 0 * y 0) ^ 2 + 2 * (1 - x 0 * y 1) ^ 2 + 2 * (1 - x 1 * y 0) ^ 2
  have hc : 0 < c := by
    by_contra! hn
    have h00 : x 0 * y 0 = 0 := by dsimp [c] at hn; nlinarith
    have h01 : x 0 * y 1 = 1 := by dsimp [c] at hn; nlinarith
    have h10 : x 1 * y 0 = 1 := by dsimp [c] at hn; nlinarith
    rcases mul_eq_zero.mp h00 with hx | hy
    · simp [hx] at h01
    · simp [hy] at h10
  obtain ⟨t, ht, htc⟩ : ∃ t : ℝ, 0 < t ∧ t < min 1 c :=
    exists_between (lt_min zero_lt_one hc)
  have ht1 := lt_of_lt_of_le htc (min_le_left _ _)
  have ht2 := lt_of_lt_of_le htc (min_le_right _ _)
  have h' := h (![t, t⁻¹]) (![t, t⁻¹])
  rw [cost, cost] at h'
  simp [ht.ne'] at h'
  change c ≤ (t * t) ^ 2 at h'
  have hh : (t * t) ^ 2 ≤ t := by
    have hsq : t * t ≤ t := mul_le_of_le_one_right ht.le ht1.le
    calc
      (t * t) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (mul_nonneg ht.le ht.le) hsq 2
      _ ≤ t := by simpa [pow_two] using hsq
  exact (not_le_of_gt ht2) (h'.trans hh)
