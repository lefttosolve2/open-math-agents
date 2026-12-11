import OMAStatements.S_oeis_a331121

open OMA.S_oeis_a331121 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331121.main) := by
  intro h
  have hs : sigma 117649 = 137257 := by
    rw [sigma, show (117649 : ℕ) = 7 ^ 6 by norm_num, Nat.divisors_prime_pow (by decide : Nat.Prime 7), Finset.sum_map]
    decide
  have hm : (117649 : ℕ) ∈ (A024614 \ A088535) \ A074384 :=
    ⟨⟨⟨37, 323, by norm_num, by norm_num, by norm_num⟩, by rintro ⟨_, _, h3⟩; rw [hs] at h3; omega⟩, by rintro ⟨_, h6⟩; rw [hs] at h6; omega⟩
  rw [← h] at hm
  have := hm.2
  have : a 117649 ≤ 2 := Nat.sInf_le ⟨by norm_num, by rw [hs]; decide⟩
  omega
