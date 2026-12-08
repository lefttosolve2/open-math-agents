import OMAStatements.S_oeis_a350036
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a350036.main := by
  rintro k ⟨hdvd, hq⟩ p hp hpq
  have hpq' : p = (81 ^ k + 1) / 82 := (Nat.prime_dvd_prime_iff_eq hp hq).1 hpq
  subst hpq'
  set q := (81 ^ k + 1) / 82 with hqdef
  have h82 : 82 * q = 81 ^ k + 1 := Nat.mul_div_cancel' hdvd
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      norm_num at hdvd
    · exact h
  have hmod4 : 81 ^ k % 4 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hqodd : q % 2 = 1 := by omega
  have hq2 : 2 < q := by
    have := hq.two_le
    omega
  haveI := Fact.mk hq
  haveI : Fact (2 < q) := ⟨hq2⟩
  have hx4 : (3 : ZMod q) ^ (4 * k) = -1 := by
    have h0 : ((81 ^ k + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 ⟨82, by rw [← h82]; ring⟩
    push_cast at h0
    rw [show (81 : ZMod q) = 3 ^ 4 by norm_num, ← pow_mul] at h0
    linear_combination h0
  have hx8 : (3 : ZMod q) ^ (8 * k) = 1 := by
    rw [show 8 * k = 4 * k * 2 by ring, pow_mul, hx4]
    norm_num
  have hxne : (3 : ZMod q) ≠ 0 := by
    intro h
    have h' := hx4
    rw [h, zero_pow (by omega)] at h'
    exact absurd h'.symm (by simp)
  have hd8 : orderOf (3 : ZMod q) ∣ 8 * k := orderOf_dvd_of_pow_eq_one hx8
  have hd4 : ¬ orderOf (3 : ZMod q) ∣ 4 * k := fun h =>
    ZMod.neg_one_ne_one (by rw [← hx4]; exact orderOf_dvd_iff_pow_eq_one.1 h)
  obtain ⟨e, he⟩ := hd8
  have he_odd : e % 2 = 1 := by
    by_contra h
    apply hd4
    obtain ⟨f, rfl⟩ : 2 ∣ e := by omega
    exact ⟨f, by linarith⟩
  have hcop : Nat.Coprime 8 e := by
    have h2 : Nat.Coprime 2 e := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    simpa using h2.pow_left 3
  obtain ⟨d', hd'⟩ : 8 ∣ orderOf (3 : ZMod q) :=
    Nat.Coprime.dvd_of_dvd_mul_right hcop ⟨k, by linarith⟩
  have hd'pos : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with h | h
    · rw [h] at hd'
      rw [hd'] at he
      omega
    · exact h
  have hhalf : (3 : ZMod q) ^ (4 * d') = -1 := by
    have hsq : (3 : ZMod q) ^ (4 * d') * (3 : ZMod q) ^ (4 * d') = 1 := by
      rw [← pow_add, show 4 * d' + 4 * d' = orderOf (3 : ZMod q) by omega, pow_orderOf_eq_one]
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · exfalso
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)
      omega
    · exact h
  have hqle : q ≤ 3 ^ (4 * d') + 1 := by
    have h0 : ((3 ^ (4 * d') + 1 : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [hhalf]
      ring
    exact Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have he1 : e = 1 := by
    by_contra hne
    have he3 : 3 ≤ e := by omega
    have hk3 : 3 * d' ≤ k := by rw [hd'] at he; nlinarith
    have hy81 : 81 ≤ 3 ^ (4 * d') := by
      calc 81 = 3 ^ 4 := by norm_num
        _ ≤ 3 ^ (4 * d') := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : (3 ^ (4 * d')) ^ 3 ≤ 81 ^ k := by
      calc (3 ^ (4 * d')) ^ 3 = 3 ^ (4 * d' * 3) := by rw [← pow_mul]
        _ ≤ 3 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 81 ^ k := by rw [pow_mul]; norm_num
    generalize 3 ^ (4 * d') = y at hy81 hbig hqle
    have h1 : 6561 ≤ y ^ 2 := by nlinarith
    have h2 : 6561 * y ≤ y ^ 3 := by nlinarith
    linarith
  have hd_eq : orderOf (3 : ZMod q) = 8 * k := by
    rw [he1, mul_one] at he
    exact he.symm
  have hdiv : 8 * k ∣ q - 1 := hd_eq ▸ ZMod.orderOf_dvd_card_sub_one hxne
  obtain ⟨c, hc⟩ := hdiv
  have hqe : q = 8 * k * c + 1 := (Nat.sub_eq_iff_eq_add hq.one_lt.le).1 hc
  rw [hqe, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
