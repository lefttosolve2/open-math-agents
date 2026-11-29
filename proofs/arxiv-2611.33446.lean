import OMAStatements.S_arxiv_2611_33446

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33446.main := by
  intro n m L _ hn hm hcop hnL hmL hpn hpm
  obtain ⟨hn, _, hnsq, _⟩ := hn
  obtain ⟨hm, _, hmsq, _⟩ := hm
  have hnm : 1 < n * m := lt_of_lt_of_le (by decide : 1 < 2 * 2)
    (Nat.mul_le_mul (by omega : 2 ≤ n) (by omega : 2 ≤ m))
  have hnmod : 1 ≡ n [MOD L] := Nat.modEq_of_dvd' (by omega) hnL
  have hmmod : 1 ≡ m [MOD L] := Nat.modEq_of_dvd' (by omega) hmL
  have hprod : 1 ≡ n * m [MOD L] := by simpa using hnmod.mul hmmod
  have hdiv : L ∣ n * m - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hprod
  refine ⟨hnm, Nat.not_prime_mul (by omega) (by omega),
    (Nat.squarefree_mul hcop).mpr ⟨hnsq, hmsq⟩, ?_⟩
  intro p hp hdp
  rcases hp.dvd_mul.mp hdp with hn' | hm'
  · exact (hpn p hp hn').trans hdiv
  · exact (hpm p hp hm').trans hdiv