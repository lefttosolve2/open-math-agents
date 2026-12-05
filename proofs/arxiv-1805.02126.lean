import OMAStatements.S_arxiv_1805_02126
import Mathlib

-- Column diagonal dominance: in column j (paper index J = j + 1, n = 2 J) the off-diagonal
-- entries are differences of two binomial coefficients C(n, 2 i') and C(n, N - 2 - 2 i'), so
-- their absolute values sum to at most (2 ^ n - 2) + (2 ^ n - 1), since the indices 2 i' avoid
-- 0 and n and the indices N - 2 - 2 i' avoid 0. The diagonal entry is
-- 2 - C(n, N - 2 - n) - 2 ^ (n + 1), of absolute value at least 2 ^ (n + 1) - 2.

/-- A sum of binomial coefficients `C(n, k)` over any finite set of `k` is at most `2 ^ n`. -/
theorem OMA.aux_sum_choose_le (n : ℕ) (T : Finset ℕ) : ∑ k ∈ T, n.choose k ≤ 2 ^ n := by
  calc ∑ k ∈ T, n.choose k ≤ ∑ k ∈ T ∪ Finset.range (n + 1), n.choose k :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ k ∈ Finset.range (n + 1), n.choose k := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro k _ hk
        apply Nat.choose_eq_zero_of_lt
        simp only [Finset.mem_range] at hk
        omega
    _ = 2 ^ n := Nat.sum_range_choose n

theorem OMA.aux_sum_choose_add_one {ι : Type} [DecidableEq ι] (n : ℕ) (s : Finset ι)
    (f : ι → ℕ) (hf : Set.InjOn f s) (h0 : ∀ i ∈ s, f i ≠ 0) :
    ∑ i ∈ s, n.choose (f i) + 1 ≤ 2 ^ n := by
  have h1 : ∑ i ∈ s, n.choose (f i) = ∑ k ∈ s.image f, n.choose k :=
    (Finset.sum_image hf).symm
  have h2 : (0 : ℕ) ∉ s.image f := by
    intro h
    obtain ⟨i, hi, hi0⟩ := Finset.mem_image.mp h
    exact h0 i hi hi0
  have h3 := OMA.aux_sum_choose_le n (insert 0 (s.image f))
  rw [Finset.sum_insert h2, Nat.choose_zero_right] at h3
  omega

theorem OMA.aux_sum_choose_add_two {ι : Type} [DecidableEq ι] (n : ℕ) (hn : n ≠ 0)
    (s : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f s) (h0 : ∀ i ∈ s, f i ≠ 0)
    (hn' : ∀ i ∈ s, f i ≠ n) :
    ∑ i ∈ s, n.choose (f i) + 2 ≤ 2 ^ n := by
  have h1 : ∑ i ∈ s, n.choose (f i) = ∑ k ∈ s.image f, n.choose k :=
    (Finset.sum_image hf).symm
  have h2 : n ∉ s.image f := by
    intro h
    obtain ⟨i, hi, hi0⟩ := Finset.mem_image.mp h
    exact hn' i hi hi0
  have h2' : (0 : ℕ) ∉ insert n (s.image f) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hn h.symm
    · obtain ⟨i, hi, hi0⟩ := Finset.mem_image.mp h
      exact h0 i hi hi0
  have h3 := OMA.aux_sum_choose_le n (insert 0 (insert n (s.image f)))
  rw [Finset.sum_insert h2', Finset.sum_insert h2, Nat.choose_zero_right, Nat.choose_self] at h3
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126.main := by
  intro N hN h6
  have key : ∀ j : Fin (N / 2 - 2),
      ∑ i ∈ Finset.univ.erase j, |OMA.S_arxiv_1805_02126.M N i j|
        < |OMA.S_arxiv_1805_02126.M N j j| := by
    intro j
    obtain ⟨m, hm⟩ := hN
    have hj := j.isLt
    have hx : ∑ i ∈ Finset.univ.erase j, (2 * (j.val + 1)).choose (2 * (i.val + 1)) + 2
        ≤ 2 ^ (2 * (j.val + 1)) := by
      apply OMA.aux_sum_choose_add_two (2 * (j.val + 1)) (by omega)
        (Finset.univ.erase j) (fun i : Fin (N / 2 - 2) => 2 * (i.val + 1))
      · intro a _ b _ hab
        dsimp only at hab
        exact Fin.ext (by omega)
      · intro i _
        omega
      · intro i hi
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        omega
    have hy : ∑ i ∈ Finset.univ.erase j,
        (2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) + 1 ≤ 2 ^ (2 * (j.val + 1)) := by
      apply OMA.aux_sum_choose_add_one (2 * (j.val + 1))
        (Finset.univ.erase j) (fun i : Fin (N / 2 - 2) => N - 2 - 2 * (i.val + 1))
      · intro a _ b _ hab
        have ha := a.isLt
        have hb := b.isLt
        dsimp only at hab
        exact Fin.ext (by omega)
      · intro i _
        have hi := i.isLt
        omega
    have hoff : ∀ i ∈ Finset.univ.erase j, |OMA.S_arxiv_1805_02126.M N i j|
        ≤ ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ)
          + ((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
      intro i hi
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      have hne' : ¬ (2 * (i.val + 1) = 2 * (j.val + 1)) := by
        intro h
        exact hne (Fin.ext (by omega))
      simp only [OMA.S_arxiv_1805_02126.M, Matrix.of_apply, if_neg hne', add_zero]
      have h1 : (0 : ℝ) ≤ ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ ((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℝ) :=
        Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    have hdiag : (2 : ℝ) ^ (2 * (j.val + 1) + 1) - 2 ≤ |OMA.S_arxiv_1805_02126.M N j j| := by
      have hM : OMA.S_arxiv_1805_02126.M N j j
          = 1 - ((2 * (j.val + 1)).choose (N - 2 - 2 * (j.val + 1)) : ℝ)
            + (1 - (2 : ℝ) ^ (2 * (j.val + 1) + 1)) := by
        simp only [OMA.S_arxiv_1805_02126.M, Matrix.of_apply, if_true, Nat.choose_self,
          Nat.cast_one]
      rw [hM]
      have h2 : (0 : ℝ) ≤ ((2 * (j.val + 1)).choose (N - 2 - 2 * (j.val + 1)) : ℝ) :=
        Nat.cast_nonneg _
      have h3 := neg_le_abs (1 - ((2 * (j.val + 1)).choose (N - 2 - 2 * (j.val + 1)) : ℝ)
            + (1 - (2 : ℝ) ^ (2 * (j.val + 1) + 1)))
      linarith
    have hx' : ((∑ i ∈ Finset.univ.erase j, (2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℕ) : ℝ)
        + 2 ≤ (2 : ℝ) ^ (2 * (j.val + 1)) := by
      exact_mod_cast hx
    have hy' : ((∑ i ∈ Finset.univ.erase j,
        (2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℕ) : ℝ)
        + 1 ≤ (2 : ℝ) ^ (2 * (j.val + 1)) := by
      exact_mod_cast hy
    rw [Nat.cast_sum] at hx' hy'
    have hsum := Finset.sum_le_sum hoff
    rw [Finset.sum_add_distrib] at hsum
    have hpow : (2 : ℝ) ^ (2 * (j.val + 1) + 1) = 2 * (2 : ℝ) ^ (2 * (j.val + 1)) := by
      rw [pow_succ]
      ring
    linarith
  refine ⟨key, det_ne_zero_of_sum_col_lt_diag (fun k => ?_)⟩
  simp only [Real.norm_eq_abs]
  exact key k
