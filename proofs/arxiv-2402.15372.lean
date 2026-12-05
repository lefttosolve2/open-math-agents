import OMAStatements.S_arxiv_2402_15372

-- Problem: The sandpile model on the complete split graph: $q,t$-Schröder polynomials, sawtooth polyominoes, and a cycle lemma
-- Upstream: formal-conjectures statements/arxiv-2402.15372.lean:0 (declaration OMA.S_arxiv_2402_15372.main)
-- Credit: @jerry102039 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2402_15372

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u hanti hspread
  have hm : (0 : ℤ) < (n : ℤ) + d + 1 := by
    have : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    linarith
  constructor
  · -- forward direction: heights in [0, n+d] => every quotient 0 => sum 0
    intro h
    have hkey : ∀ i, u i / ((n : ℤ) + d + 1) = 0 := by
      intro i
      have h1 : 0 ≤ u i := (h i).1
      have h2 : u i ≤ (n : ℤ) + d := (h i).2
      exact Int.ediv_eq_zero_of_lt h1 (by linarith)
    have hsum : ∀ i ∈ (Finset.univ : Finset (Fin n)), u i / ((n : ℤ) + d + 1) = 0 := by
      intro i _; exact hkey i
    rw [cliqueWeight]
    simpa using Finset.sum_eq_zero hsum
  · -- backward direction
    intro h
    simp only [cliqueWeight] at h
    by_cases hneg : ∃ k, u k ≤ -1
    · -- case (a): some height is negative; spread bound then caps every height by m-1
      obtain ⟨k, hk⟩ := hneg
      have hle : ∀ j, u j ≤ (n : ℤ) + d := by
        intro j
        by_contra hj
        have hj' : (n : ℤ) + d + 1 ≤ u j := by
          by_contra hj''
          push_neg at hj''
          linarith
        have := hspread j k
        linarith
      -- every quotient is <= 0
      have hq : ∀ i, u i / ((n : ℤ) + d + 1) ≤ 0 := by
        intro i
        by_contra hqi
        have hqi' : 1 ≤ u i / ((n : ℤ) + d + 1) := by linarith
        have hdiv := Int.mul_ediv_add_emod (u i) ((n : ℤ) + d + 1)
        have hmod : 0 ≤ u i % ((n : ℤ) + d + 1) :=
          Int.emod_nonneg (u i) (by linarith : ((n : ℤ) + d + 1) ≠ 0)
        have hmul : (n : ℤ) + d + 1 ≤ ((n : ℤ) + d + 1) * (u i / ((n : ℤ) + d + 1)) := by
          have := mul_le_mul_of_nonneg_left hqi' (show (0 : ℤ) ≤ (n : ℤ) + d + 1 by linarith)
          linarith
        linarith [hle i]
      -- sum = 0 with all terms <= 0 forces the k-th term = 0
      have hz : u k / ((n : ℤ) + d + 1) = 0 := by
        by_contra hzk
        have hzk' : u k / ((n : ℤ) + d + 1) < 0 :=
          lt_of_le_of_ne (hq k) hzk
        have hsumlt : (∑ j : Fin n, u j / ((n : ℤ) + d + 1)) < ∑ j : Fin n, (0 : ℤ) :=
          Finset.sum_lt_sum (fun j _ => hq j) ⟨k, Finset.mem_univ k, hzk'⟩
        simp at hsumlt
        linarith [h]
      -- quotient 0 forces the height >= 0, contradiction
      have hdiv := Int.mul_ediv_add_emod (u k) ((n : ℤ) + d + 1)
      rw [hz] at hdiv
      simp at hdiv
      have hmod : 0 ≤ u k % ((n : ℤ) + d + 1) :=
        Int.emod_nonneg (u k) (by linarith : ((n : ℤ) + d + 1) ≠ 0)
      linarith
    · -- case (b): every height is >= 0
      push_neg at hneg
      have hnn : ∀ i, 0 ≤ u i := by intro i; linarith [hneg i]
      have hq : ∀ i, 0 ≤ u i / ((n : ℤ) + d + 1) := by
        intro i; exact Int.ediv_nonneg (hnn i) (by linarith)
      -- sum = 0 with all terms >= 0 forces every term = 0
      have hz : ∀ i, u i / ((n : ℤ) + d + 1) = 0 := by
        intro i
        by_contra hzi
        have hzi' : 0 < u i / ((n : ℤ) + d + 1) :=
          lt_of_le_of_ne (hq i) (Ne.symm hzi)
        have hsumgt : ∑ j : Fin n, (0 : ℤ) < (∑ j : Fin n, u j / ((n : ℤ) + d + 1)) :=
          Finset.sum_lt_sum (fun j _ => hq j) ⟨i, Finset.mem_univ i, hzi'⟩
        simp at hsumgt
        linarith [h]
      -- quotient 0 forces height < m, i.e. height <= n + d
      intro i
      have h1 : 0 ≤ u i := hnn i
      have h2 : u i ≤ (n : ℤ) + d := by
        have hdiv := Int.mul_ediv_add_emod (u i) ((n : ℤ) + d + 1)
        have hzi0 := hz i
        rw [hzi0] at hdiv
        simp at hdiv
        have hmod : u i % ((n : ℤ) + d + 1) < (n : ℤ) + d + 1 :=
          Int.emod_lt_of_pos (u i) (by linarith)
        have hlt : u i < (n : ℤ) + d + 1 := by linarith
        exact Int.le_of_lt_add_one hlt
      exact ⟨h1, h2⟩