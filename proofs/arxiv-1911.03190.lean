import OMAStatements.S_arxiv_1911_03190

open Real Finset

theorem OMA191103190.part1 (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ (Icc 1 (N - 1) ×ˢ Icc 1 (N - 1)).filter (fun p => p.1 + p.2 = N),
        1 / ((p.1 : ℝ) * p.2) * sin (p.1 * π / N) * sin (p.2 * π / N)) =
      ∑ k ∈ Icc 1 (N - 1), 1 / ((k : ℝ) * (N - k)) * sin (k * π / N) * sin (π - k * π / N) := by
  apply Finset.sum_nbij' (fun p => p.1) (fun k => (k, N - k))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [Finset.mem_Icc]
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    ext
    · rfl
    · simp only; omega
  · intro k _
    rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have h2 : (p.2 : ℝ) = N - p.1 := by
      have : p.2 = N - p.1 := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [h2]
    congr 2
    rw [show ((N : ℝ) - p.1) * π / N = π - p.1 * π / N by
      have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp]

theorem OMA191103190.part2 (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 (N - 1), 1 / ((k : ℝ) * (N - k)) * sin (k * π / N) * sin (π - k * π / N) =
      2 / N * ∑ k ∈ Icc 1 N, 1 / (k : ℝ) * sin (k * π / N) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have key : ∀ k ∈ Icc 1 (N - 1),
      1 / ((k : ℝ) * (N - k)) * sin (k * π / N) * sin (π - k * π / N) =
        1 / N * (1 / (k : ℝ) * sin (k * π / N) ^ 2) +
          1 / N * (1 / ((N : ℝ) - k) * sin (k * π / N) ^ 2) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [sin_pi_sub]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hNk : (N : ℝ) - k ≠ 0 := by
      have : (k : ℝ) < N := by exact_mod_cast (show k < N by omega)
      linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hrefl : ∑ k ∈ Icc 1 (N - 1), 1 / ((N : ℝ) - k) * sin (k * π / N) ^ 2 =
      ∑ k ∈ Icc 1 (N - 1), 1 / (k : ℝ) * sin (k * π / N) ^ 2 := by
    apply Finset.sum_nbij' (fun k => N - k) (fun k => N - k)
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [Nat.cast_sub (by omega : k ≤ N)]
      congr 1
      rw [show ((N : ℝ) - k) * π / N = π - k * π / N by field_simp, sin_pi_sub]
  rw [hrefl]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
  simp only [Nat.add_sub_cancel]
  have hs : sin (((M + 1 : ℕ) : ℝ) * π / ((M + 1 : ℕ) : ℝ)) = 0 := by
    rw [mul_div_assoc, mul_comm, div_mul_cancel₀ π hN0, sin_pi]
  rw [hs]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03190.main := by
  intro N hN
  exact ⟨OMA191103190.part1 N hN, OMA191103190.part2 N hN⟩
