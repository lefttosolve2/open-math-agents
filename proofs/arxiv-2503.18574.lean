import OMAStatements.S_arxiv_2503_18574

open scoped BigOperators
open OMA.S_arxiv_2503_18574

private lemma countUpTo_parity : ∀ (m : ℕ) (n : ℕ), (2 : ℤ) ∣ countUpTo m n - countUpTo 0 n := by
  intro m
  induction m with
  | zero => intro n; simp
  | succ m ih =>
    intro n
    have hdef : countUpTo (m + 1) n =
        (if (m + 1) % 4 ≠ 0 ∧ (m + 1) % 3 ≠ 0 then
          countUpTo m n + 2 * ∑ i ∈ Finset.range (n / (m + 1)), countUpTo m (n - (i + 1) * (m + 1))
        else countUpTo m n) := by
      simp only [countUpTo]
    rw [hdef]
    split_ifs with h
    · have h1 := ih n
      have h2 : (2 : ℤ) ∣ 2 * (∑ i ∈ Finset.range (n / (m + 1)), countUpTo m (n - (i + 1) * (m + 1))) :=
        dvd_mul_right 2 _
      have h3 : (2 : ℤ) ∣ (countUpTo m n - countUpTo 0 n) +
          2 * (∑ i ∈ Finset.range (n / (m + 1)), countUpTo m (n - (i + 1) * (m + 1))) :=
        dvd_add h1 h2
      have heq : (countUpTo m n + 2 * (∑ i ∈ Finset.range (n / (m + 1)), countUpTo m (n - (i + 1) * (m + 1)))) - countUpTo 0 n
          = (countUpTo m n - countUpTo 0 n) +
            2 * (∑ i ∈ Finset.range (n / (m + 1)), countUpTo m (n - (i + 1) * (m + 1))) := by ring
      rw [heq]
      exact h3
    · exact ih n

private lemma overpartitionCount_even {n : ℕ} (hn : n ≠ 0) : (2 : ℤ) ∣ overpartitionCount n := by
  have h := countUpTo_parity n n
  have h0 : countUpTo 0 n = 0 := by simp [countUpTo, hn]
  rw [h0, sub_zero] at h
  simpa [overpartitionCount] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_18574.main) := by
  intro h
  rcases h 1 (by norm_num) with ⟨c, _hcpos, hc8, hcong⟩
  have h1 := hcong 1
  norm_num at h1
  have hdvd : (524288 : ℤ) ∣ (overpartitionCount 32 - c * overpartitionCount 16 + c - 1) :=
    Int.modEq_zero_iff_dvd.mp h1
  have hX2 : (2 : ℤ) ∣ (overpartitionCount 32 - c * overpartitionCount 16 + c - 1) :=
    dvd_trans (by norm_num : (2 : ℤ) ∣ 524288) hdvd
  have hB32 : (2 : ℤ) ∣ overpartitionCount 32 := overpartitionCount_even (n := 32) (by norm_num)
  have hB16 : (2 : ℤ) ∣ overpartitionCount 16 := overpartitionCount_even (n := 16) (by norm_num)
  have h8c : (8 : ℤ) ∣ c := Int.modEq_zero_iff_dvd.mp hc8
  have hc2 : (2 : ℤ) ∣ c := dvd_trans (by norm_num : (2 : ℤ) ∣ 8) h8c
  have hX_odd : ¬ (2 : ℤ) ∣ (overpartitionCount 32 - c * overpartitionCount 16 + c - 1) := by
    intro hX
    have hcB : (2 : ℤ) ∣ c * overpartitionCount 16 := dvd_mul_of_dvd_left hc2 _
    have hd1 : (2 : ℤ) ∣ (overpartitionCount 32 - c * overpartitionCount 16 + c - 1) - overpartitionCount 32 :=
      dvd_sub hX hB32
    have hd2 : (2 : ℤ) ∣ ((overpartitionCount 32 - c * overpartitionCount 16 + c - 1) - overpartitionCount 32) + c * overpartitionCount 16 :=
      dvd_add hd1 hcB
    have hd3 : (2 : ℤ) ∣ (((overpartitionCount 32 - c * overpartitionCount 16 + c - 1) - overpartitionCount 32) + c * overpartitionCount 16) - c :=
      dvd_sub hd2 hc2
    have heq : ((((overpartitionCount 32 - c * overpartitionCount 16 + c - 1) - overpartitionCount 32) + c * overpartitionCount 16) - c) = -1 := by ring
    rw [heq] at hd3
    norm_num at hd3
  exact hX_odd hX2
