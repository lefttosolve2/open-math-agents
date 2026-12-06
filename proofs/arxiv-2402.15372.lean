import OMAStatements.S_arxiv_2402_15372

-- Problem: The sandpile model on the complete split graph: $q,t$-Schröder polynomials, sawtooth polyominoes, and a cycle lemma
-- Upstream: formal-conjectures statements/arxiv-2402.15372.lean:0 (declaration OMA.S_arxiv_2402_15372.main)
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u hu hdiff
  unfold OMA.S_arxiv_2402_15372.cliqueWeight
  have hmpos : (0 : ℤ) < (n : ℤ) + d + 1 := by omega
  -- the first and last indices
  have h0 : ∀ j : Fin n, u j ≤ u ⟨0, by omega⟩ := by
    intro j
    apply hu
    show (0 : ℕ) ≤ j.val
    omega
  have h1 : ∀ j : Fin n, u ⟨n - 1, by omega⟩ ≤ u j := by
    intro j
    apply hu
    show j.val ≤ n - 1
    have := j.isLt
    omega
  constructor
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    exact Int.ediv_eq_zero_of_lt (h i).1 (by have := (h i).2; omega)
  · intro hs i
    by_contra hne
    rcases (show (n : ℤ) + d + 1 ≤ u i ∨ u i < 0 by omega) with hA | hB
    · -- Case A: some height is at least m
      have hu0 : (n : ℤ) + d + 1 ≤ u ⟨0, by omega⟩ := le_trans hA (h0 i)
      have hq0 : 1 ≤ u ⟨0, by omega⟩ / ((n : ℤ) + d + 1) := by
        have := Int.ediv_le_ediv hmpos hu0
        rw [Int.ediv_self hmpos.ne'] at this
        exact this
      have hu1 : 0 ≤ u ⟨n - 1, by omega⟩ := by
        have := hdiff ⟨0, by omega⟩ ⟨n - 1, by omega⟩
        omega
      have hnn : ∀ j : Fin n, 0 ≤ u j / ((n : ℤ) + d + 1) := fun j =>
        Int.ediv_nonneg (le_trans hu1 (h1 j)) hmpos.le
      have hsum : u ⟨0, by omega⟩ / ((n : ℤ) + d + 1) ≤ ∑ j, u j / ((n : ℤ) + d + 1) :=
        Finset.single_le_sum (f := fun j => u j / ((n : ℤ) + d + 1))
          (fun j _ => hnn j) (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      omega
    · -- Case B: some height is negative
      have hu1 : u ⟨n - 1, by omega⟩ < 0 := lt_of_le_of_lt (h1 i) hB
      have hq1 : u ⟨n - 1, by omega⟩ / ((n : ℤ) + d + 1) < 0 :=
        Int.ediv_neg_of_neg_of_pos hu1 hmpos
      have hu0 : u ⟨0, by omega⟩ ≤ (n : ℤ) + d := by
        have := hdiff ⟨0, by omega⟩ ⟨n - 1, by omega⟩
        omega
      have hnp : ∀ j : Fin n, u j / ((n : ℤ) + d + 1) ≤ 0 := by
        intro j
        have h2 := Int.ediv_le_ediv hmpos (le_trans (h0 j) hu0)
        rw [Int.ediv_eq_zero_of_lt (a := (n : ℤ) + d) (b := (n : ℤ) + d + 1) (by omega) (by omega)] at h2
        exact h2
      have hsum : -(u ⟨n - 1, by omega⟩ / ((n : ℤ) + d + 1)) ≤
          ∑ j, -(u j / ((n : ℤ) + d + 1)) :=
        Finset.single_le_sum (f := fun j => -(u j / ((n : ℤ) + d + 1)))
          (fun j _ => by have := hnp j; omega) (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))
      rw [Finset.sum_neg_distrib] at hsum
      omega
