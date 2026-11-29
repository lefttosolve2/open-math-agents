import OMAStatements.S_mo_316151
import Mathlib

/-!
A prime `p` with `ord_p(2) = k` divides `2^k - 1`, and a number below `2^k` has fewer than `k`
distinct prime factors, their product being at least `2` to their number.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  have hN : 2 ^ k - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ k := Nat.le_self_pow hk.ne' 2
    omega
  have hsub : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k} ⊆
      ((2 ^ k - 1).primeFactors : Set ℕ) := by
    rintro p ⟨hp, hord⟩
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    refine ⟨hp, ?_, hN⟩
    have h1 : (2 : ZMod p) ^ k = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one _
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [h1, sub_self]
  have hcard : (2 ^ k - 1).primeFactors.card < k := by
    have h2 : 2 ^ (2 ^ k - 1).primeFactors.card ≤ ∏ p ∈ (2 ^ k - 1).primeFactors, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd (2 ^ k - 1))
    have h4 : 2 ^ (2 ^ k - 1).primeFactors.card < 2 ^ k := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h4
  calc {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard
      ≤ ((2 ^ k - 1).primeFactors : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (2 ^ k - 1).primeFactors.card := Set.ncard_coe_finset _
    _ ≤ k := hcard.le
