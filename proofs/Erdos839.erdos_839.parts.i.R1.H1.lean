import OMAReductions.R_Erdos839_erdos_839_parts_i_R1

-- Credit: @Oceanswave
/-! Cumulative prefix-sum convex chord-avoidance transformation and `ℝ≥0∞` limsup-top bridge
(`Erdos839.erdos_839.parts.i.R1.H1`). -/

open Filter
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R1.H1 := by
  intro h2 a ha1 hmono hfree
  let S : ℕ → ℕ := fun m => ∑ l ∈ Finset.range m, a l
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : 1 ≤ S 1 := by simpa [S] using ha1 0
  have hS_step : ∀ n : ℕ, S (n + 1) - S n = a n := by
    intro n
    dsimp only [S]
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
  have hS_conv : ∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1) := by
    intro n
    rw [hS_step n, hS_step (n + 1)]
    exact hmono (Nat.lt_succ_self n)
  have hS_chord : ∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j := by
    intro i j k hjk hki
    rw [hS_step i]
    have hsum_eq : S (k + 1) - S j = ∑ l ∈ Finset.Icc j k, a l := by
      have hsplit : Finset.range (k + 1) = Finset.range j ∪ Finset.Icc j k := by
        ext l
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.range j) (Finset.Icc j k) := by
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        rw [Finset.mem_range] at hl1
        rw [Finset.mem_Icc] at hl2
        omega
      dsimp only [S]
      rw [hsplit, Finset.sum_union hdisj, Nat.add_sub_cancel_left]
    rw [hsum_eq]
    exact hfree i j k hjk hki
  have hunb := h2 S hS0 hS1 hS_conv hS_chord
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  cases c with
  | top => exact (lt_irrefl ⊤ hc).elim
  | coe r =>
    obtain ⟨M, hM⟩ := exists_nat_gt (r : ℝ)
    have hfreq : ∃ᶠ n : ℕ in atTop, (M : ℝ≥0∞) ≤ (a n : ℝ≥0∞) / (n : ℝ≥0∞) := by
      rw [frequently_atTop]
      intro N
      obtain ⟨n, hn, hgt⟩ := hunb M (max N 1)
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      rw [hS_step n] at hgt
      refine ⟨n, hnN, ?_⟩
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (by omega : n ≠ 0)))
        (Or.inl (ENNReal.natCast_ne_top n))]
      exact_mod_cast (le_of_lt hgt)
    have hle : (M : ℝ≥0∞) ≤ atTop.limsup (fun n : ℕ => (a n : ℝ≥0∞) / (n : ℝ≥0∞)) :=
      Filter.le_limsup_of_frequently_le hfreq
    have hlt : (r : ℝ≥0∞) < (M : ℝ≥0∞) := by
      have hr : (r : ℝ) < (M : ℝ) := hM
      have hr' : r < (M : NNReal) := by exact_mod_cast hr
      exact_mod_cast hr'
    exact lt_of_lt_of_le hlt hle
