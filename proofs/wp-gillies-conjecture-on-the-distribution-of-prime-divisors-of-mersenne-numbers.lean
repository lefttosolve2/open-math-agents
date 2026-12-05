import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

open OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

theorem OMA.solution : type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp2 hq hdiv
  let : Fact q.Prime := ⟨hq⟩
  have hm : (mersenne p : ZMod q) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  have he : mersenne p + 1 = 2 ^ p := by
    unfold mersenne
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod q)) he
    push_cast at hc
    rw [hm, zero_add] at hc
    exact hc.symm
  have hn : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hq2 : q ≠ 2 := by
    intro h
    apply hn
    exact (ZMod.natCast_eq_zero_iff 2 q).2 (h ▸ dvd_rfl)
  have ht : (2 : ZMod q) ≠ 1 := by
    intro h
    have ha : (1 : ZMod q) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using h
    exact one_ne_zero (add_left_cancel ha)
  have hd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hpow
  have ho : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exact (ht (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hpdiv : p ∣ q - 1 := by
    rw [← ho]
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hn
  have htwo : 2 ∣ q - 1 := by
    have hodd := hq.eq_two_or_odd.resolve_left hq2
    exact ⟨(q - 1) / 2, by omega⟩
  have hcop : Nat.Coprime 2 p := by
    exact (Nat.prime_two.coprime_iff_not_dvd).2 (fun h => hp2 (((Nat.dvd_prime hp).1 h).resolve_left (by decide)).symm)
  have hmul : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd htwo hpdiv
  have hqle : 2 ≤ q := hq.two_le
  have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd (by omega) hmul
  exact ⟨hmul, by omega⟩
