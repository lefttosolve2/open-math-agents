import OMAStatements.S_mo_316151
import Mathlib

-- Every such p divides 2^k - 1, so the set lies in the prime factors S of 2^k - 1; the product of
-- the distinct primes in it divides 2^k - 1 and is at least 2^|S|, hence 2^|S| < 2^k.

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  set m := 2 ^ k - 1 with hm
  have hm0 : m ≠ 0 := by
    have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    omega
  set S := m.primeFactors.filter (fun p => orderOf (2 : ZMod p) = k) with hS
  have hset : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k} = ↑S := by
    ext p
    simp only [Set.mem_setOf_eq, hS, Finset.coe_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, ho⟩
      refine ⟨⟨hp, ?_, hm0⟩, ho⟩
      have h1 : (2 : ZMod p) ^ k = 1 := by
        rw [← ho]
        exact pow_orderOf_eq_one _
      have : ((m : ℕ) : ZMod p) = 0 := by
        rw [hm, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, h1,
          Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).1 this
    · rintro ⟨⟨hp, _, _⟩, ho⟩
      exact ⟨hp, ho⟩
  rw [hset, Set.ncard_coe_finset]
  have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => by
      rw [hS, Finset.mem_filter, Nat.mem_primeFactors] at hp
      exact hp.1.1.two_le)
  have h2 : ∏ p ∈ S, p ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd m)
  have h3 : ∏ p ∈ S, p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h2
  have h4 : 2 ^ S.card < 2 ^ k := by omega
  exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 h4).le
