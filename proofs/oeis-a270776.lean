import OMAStatements.S_oeis_a270776

open OMA.S_oeis_a270776

theorem OMA.solution : type_of% @OMA.S_oeis_a270776.main := by
  classical
  intro n k ε hn _ _ _ _
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hpow : p ∣ n ^ (p - 1) := by
    have he : p - 1 ≠ 0 := by have := hp.two_le; omega
    exact dvd_trans hpd (dvd_pow_self n he)
  have hmod : n ^ (p - 1) % p ^ 2 ≠ 1 := by
    intro h
    have hreduce := Nat.mod_mod_of_dvd (n ^ (p - 1)) (dvd_pow_self p (by decide : 2 ≠ 0))
    rw [h, Nat.mod_eq_zero_of_dvd hpow, Nat.mod_eq_of_lt (by have := hp.two_le; omega)] at hreduce
    omega
  have hex : ∃ q : ℕ, q.Prime ∧ n ^ (q - 1) % q ^ 2 ≠ 1 := ⟨p, hp, hmod⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hq => Nat.find_min' hex hq⟩
