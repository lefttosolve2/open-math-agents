import OMAStatements.S_oeis_a182554

open OMA.S_oeis_a182554

theorem OMA.solution : type_of% @OMA.S_oeis_a182554.main := by
  intro k hk hsq
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hp2⟩ := hsq
  have hp2pow : p ^ 2 ∣ k := by simpa [pow_two] using hp2
  have hpk : p ∣ k := dvd_trans (dvd_mul_right p p) hp2
  refine ⟨p, ⟨hp, ?_⟩, hp2pow⟩
  rcases hk.2.2 with h | h
  · refine ⟨k + 1, ?_, hp2pow.trans h⟩
    intro hd
    have h1 : p ∣ 1 := by simpa using Nat.dvd_sub hd hpk
    exact hp.not_dvd_one h1
  · refine ⟨k - 1, ?_, hp2pow.trans h⟩
    intro hd
    have he : k - (k - 1) = 1 := by have := hk.1; omega
    have h1 : p ∣ 1 := by simpa only [he] using Nat.dvd_sub hpk hd
    exact hp.not_dvd_one h1