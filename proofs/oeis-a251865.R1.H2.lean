import OMAReductions.R_oeis_a251865_R1

-- Step oeis-a251865.R1.H2: hypothesis H2 of reduction oeis-a251865.R1
-- Credit: @Whiteoak789
-- H2 := ∀ m j : ℕ, (m % 8 = 3 ∨ m % 8 = 5) → 3 ≤ j →     orderOf (m : ZMod (2 ^ j)) = Monoid.exponent (ZMod (2 ^ j))ˣ
-- Method: m ^ 2 = 1 + 8 b with b odd, so by Mathlib's `ZMod.orderOf_one_add_mul_prime_pow` the square has
-- order 2 ^ n modulo 2 ^ (n + 3) and m has order 2 ^ (n + 1); the exponent of the unit group is 2 ^ (n + 1)
-- because it divides φ(2 ^ (n + 3)) = 2 ^ (n + 2), is a multiple of the order of 5, and the group is not cyclic.

namespace OMA.A251865H2

theorem sq_form (m : ℕ) (hm : m % 8 = 3 ∨ m % 8 = 5) :
    ∃ b : ℤ, ¬ (2 : ℤ) ∣ b ∧ ((m : ℤ) ^ 2 = 1 + 2 ^ 3 * b) := by
  obtain ⟨t, ht⟩ : ∃ t, m = 8 * t + m % 8 := ⟨m / 8, by omega⟩
  rcases hm with h | h <;> rw [h] at ht <;> subst ht
  · refine ⟨8 * t ^ 2 + 6 * t + 1, ?_, by push_cast; ring⟩
    have : Odd ((8 * t ^ 2 + 6 * t + 1 : ℕ) : ℤ) := by
      push_cast
      exact ⟨4 * t ^ 2 + 3 * t, by ring⟩
    rw [← even_iff_two_dvd, Int.not_even_iff_odd]
    exact_mod_cast this
  · refine ⟨8 * t ^ 2 + 10 * t + 3, ?_, by push_cast; ring⟩
    have : Odd ((8 * t ^ 2 + 10 * t + 3 : ℕ) : ℤ) := by
      push_cast
      exact ⟨4 * t ^ 2 + 5 * t + 1, by ring⟩
    rw [← even_iff_two_dvd, Int.not_even_iff_odd]
    exact_mod_cast this

theorem ord (m n : ℕ) (hm : m % 8 = 3 ∨ m % 8 = 5) :
    orderOf (m : ZMod (2 ^ (n + 3))) = 2 ^ (n + 1) := by
  obtain ⟨b, hb, hsq⟩ := sq_form m hm
  have hx2 : (m : ZMod (2 ^ (n + 3))) ^ 2 = 1 + (2 : ℕ) ^ 3 * (b : ZMod (2 ^ (n + 3))) := by
    have := congrArg (fun z : ℤ => (z : ZMod (2 ^ (n + 3)))) hsq
    push_cast at this ⊢
    norm_num at this ⊢
    exact this
  have h2 : orderOf ((m : ZMod (2 ^ (n + 3))) ^ 2) = 2 ^ n := by
    rw [hx2]
    have := ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by norm_num) (by norm_num) b
      (by exact_mod_cast hb) n
    simpa using this
  apply orderOf_eq_prime_pow
  · intro h
    rcases n with _ | n
    · -- modulo 8, m ≠ 1
      simp only [pow_zero, pow_one] at h
      have h' : ((m : ℕ) : ZMod 8) = ((1 : ℕ) : ZMod 8) := by simpa using h
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      omega
    · have : ((m : ZMod (2 ^ (n + 1 + 3))) ^ 2) ^ (2 ^ n) = 1 := by
        rw [← pow_mul, ← pow_succ']
        exact h
      have hd := orderOf_dvd_of_pow_eq_one this
      rw [h2] at hd
      have := Nat.le_of_dvd (by positivity) hd
      have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (Nat.lt_succ_self n)
      omega
  · rw [pow_succ' (2 : ℕ) n, pow_mul, ← h2]
    exact pow_orderOf_eq_one _

theorem expo (n : ℕ) : Monoid.exponent (ZMod (2 ^ (n + 3)))ˣ = 2 ^ (n + 1) := by
  set E := Monoid.exponent (ZMod (2 ^ (n + 3)))ˣ with hE
  have hcard : Nat.card (ZMod (2 ^ (n + 3)))ˣ = 2 ^ (n + 2) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      show n + 3 = (n + 2) + 1 from rfl, Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  have hd1 : E ∣ 2 ^ (n + 2) := hcard ▸ Group.exponent_dvd_nat_card
  obtain ⟨k, hk, hEk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd1
  have hcop : Nat.Coprime 5 (2 ^ (n + 3)) := by
    apply Nat.Coprime.pow_right
    norm_num
  set u := ZMod.unitOfCoprime 5 hcop
  have hu : orderOf u = 2 ^ (n + 1) := by
    rw [← orderOf_units]
    have := ord 5 n (by norm_num)
    simpa [u] using this
  have hd2 : 2 ^ (n + 1) ∣ E := hu ▸ Monoid.order_dvd_exponent u
  rw [hEk] at hd2 ⊢
  have hk1 : n + 1 ≤ k := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 hd2
  have hnc : ¬ IsCyclic (ZMod (2 ^ (n + 3)))ˣ := by
    rw [ZMod.isCyclic_units_two_pow_iff]
    omega
  have hk2 : k ≠ n + 2 := by
    rintro rfl
    apply hnc
    rw [IsCyclic.iff_exponent_eq_card, hcard, ← hE, hEk]
  have : k = n + 1 := by omega
  rw [this]

end OMA.A251865H2

theorem OMA.solution : OMA.R_oeis_a251865_R1.H2 := by
  intro m j hm hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
  rw [OMA.A251865H2.ord m n hm, OMA.A251865H2.expo n]
