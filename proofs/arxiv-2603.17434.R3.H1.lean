import OMAReductions.R_arxiv_2603_17434_R3

/-!
# Prime case of arXiv 2603.17434 Conjecture 3.3

For a prime `n` and `1 ≤ a < n` with `n ∣ a ^ 2 - 1`, since `a ^ 2 - 1 = (a - 1) * (a + 1)`,
primality of `n` implies `n ∣ a - 1` or `n ∣ a + 1`, forcing `a = 1` or `a = n - 1`.
Hence `setA n ⊆ {1, n - 1}`, so `(setA n).card ≤ 2 ≤ 3`.
-/

theorem OMA.solution : OMA.R_arxiv_2603_17434_R3.H1 := by
  intro n hn
  have hsub : OMA.S_arxiv_2603_17434.setA n ⊆ ({1, n - 1} : Finset ℕ) := by
    intro a ha
    simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨ha1, han⟩, hdvd, -⟩ := ha
    have hfac : a ^ 2 - 1 = (a - 1) * (a + 1) := by
      zify [ha1, show 1 ≤ a ^ 2 by nlinarith]
      ring
    rw [hfac] at hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hn.dvd_mul.mp hdvd with h1 | h2
    · left
      have h0 : a - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
      omega
    · right
      have hle : n ≤ a + 1 := Nat.le_of_dvd (by omega) h2
      omega
  calc
    (OMA.S_arxiv_2603_17434.setA n).card ≤ ({1, n - 1} : Finset ℕ).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two
    _ ≤ 3 := by omega
