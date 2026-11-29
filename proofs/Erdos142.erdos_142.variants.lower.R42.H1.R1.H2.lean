import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R42.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H1.R1
-- Credit: @zanperko
-- Olivier's theorem: a nonnegative antitone sequence with bounded partial sums satisfies n * a n → 0.

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1.H2 := by
  intro a ha hanti hM
  obtain ⟨M, hM⟩ := hM
  have hsum : Summable a := summable_of_sum_range_le ha hM
  have hs : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, a j) atTop (𝓝 (∑' j, a j)) :=
    hsum.hasSum.tendsto_sum_nat
  have hhalf : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨2 * b, fun n hn => by omega⟩)
  have hs2 := hs.comp hhalf
  have hdiff : Tendsto (fun n : ℕ => 2 * ((∑ j ∈ Finset.range n, a j) -
      (∑ j ∈ Finset.range (n / 2), a j))) atTop (𝓝 0) := by
    have := (hs.sub hs2).const_mul 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun n => mul_nonneg (Nat.cast_nonneg n) (ha n)) (fun n => ?_)
  have hle : n / 2 ≤ n := Nat.div_le_self n 2
  have hsplit : (∑ j ∈ Finset.range n, a j) - (∑ j ∈ Finset.range (n / 2), a j) =
      ∑ j ∈ Finset.Ico (n / 2) n, a j := by
    rw [Finset.sum_Ico_eq_sub _ hle]
  have hlow : ((n - n / 2 : ℕ) : ℝ) * a n ≤ ∑ j ∈ Finset.Ico (n / 2) n, a j := by
    have h := Finset.card_nsmul_le_sum (Finset.Ico (n / 2) n) a (a n)
      (fun j hj => hanti (Finset.mem_Ico.mp hj).2.le)
    simpa [nsmul_eq_mul] using h
  have hn : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - n / 2) := by omega
    exact_mod_cast this
  show (n : ℝ) * a n ≤ 2 * ((∑ j ∈ Finset.range n, a j) - (∑ j ∈ Finset.range (n / 2), a j))
  rw [hsplit]
  calc (n : ℝ) * a n ≤ 2 * ((n - n / 2 : ℕ) : ℝ) * a n :=
        mul_le_mul_of_nonneg_right hn (ha n)
    _ = 2 * (((n - n / 2 : ℕ) : ℝ) * a n) := by ring
    _ ≤ 2 * ∑ j ∈ Finset.Ico (n / 2) n, a j := by linarith
