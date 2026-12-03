import OMAReductions.R_oeis_a095017_R1

-- Step oeis-a095017.R1.H1: hypothesis H1 of reduction oeis-a095017.R1
-- Credit: @richardhazinski-create
-- H1 := ∀ n : ℕ, n ≤ 24 → 1 ≤ n → ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧ (p + 2).Prime
--
-- One lesser twin prime in each dyadic interval (2^n, 2^(n+1)]. For n = 1 the pair is (3, 5):
-- the statement requires only p ≤ 2^(n+1), not p+2.

theorem OMA.solution : OMA.R_oeis_a095017_R1.H1 := by
  intro n hn hn1
  interval_cases n
  · refine ⟨3, by norm_num⟩
  · refine ⟨5, by norm_num⟩
  · refine ⟨11, by norm_num⟩
  · refine ⟨17, by norm_num⟩
  · refine ⟨41, by norm_num⟩
  · refine ⟨71, by norm_num⟩
  · refine ⟨137, by norm_num⟩
  · refine ⟨269, by norm_num⟩
  · refine ⟨521, by norm_num⟩
  · refine ⟨1031, by norm_num⟩
  · refine ⟨2081, by norm_num⟩
  · refine ⟨4127, by norm_num⟩
  · refine ⟨8219, by norm_num⟩
  · refine ⟨16451, by norm_num⟩
  · refine ⟨32801, by norm_num⟩
  · refine ⟨65537, by norm_num⟩
  · refine ⟨131111, by norm_num⟩
  · refine ⟨262151, by norm_num⟩
  · refine ⟨524351, by norm_num⟩
  · refine ⟨1048889, by norm_num⟩
  · refine ⟨2097257, by norm_num⟩
  · refine ⟨4194581, by norm_num⟩
  · refine ⟨8388617, by norm_num⟩
  · refine ⟨16777289, by norm_num⟩
