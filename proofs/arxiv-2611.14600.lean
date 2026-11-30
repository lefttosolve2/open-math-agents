import OMAStatements.S_arxiv_2611_14600
import Mathlib

/-!
arxiv-2611.14600: Love's universal invariants (arXiv 2611.14600, Theorem 3.5, due to J. Love;
paper by Marco Ripa).

Let `q` be a prime divisor of `(2^p + 1)/3` with `p ≥ 5` prime. Then `q ∣ 2^p + 1`, so `q` is
odd, and `q ≠ 3` because `2^p + 1 ≡ 3, 6 (mod 9)` for `p ≡ 1, 5 (mod 6)`; hence `q ≥ 5`.
Modulo `q`: `q - 2 ≡ -2` and `2^p ≡ -1`, so `(q-2)^(p m) ≡ (-(2^p))^m = 1` (`p` odd). By
Wilson, `(q-1)! ≡ -1` and `(q-1)! = (q-1) (q-2)! ≡ -(q-2)!`, so `(q-2)! ≡ 1`. Thus `q` divides
both numbers, hence their gcd, which is nonzero because `(q-2)! > 1`.

AI-assisted (Claude). Credit @timlantin.
-/

open OMA.S_arxiv_2611_14600 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14600.main := by
  intro p q hp hp5 hq hdiv
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have h3N : 3 ∣ 2 ^ p + 1 := by
    obtain ⟨k, rfl⟩ := hpodd
    have : (2 : ℕ) ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, this])
  have hqN : q ∣ 2 ^ p + 1 := dvd_trans hdiv (Nat.div_dvd_of_dvd h3N)
  have hNodd : (2 ^ p + 1) % 2 = 1 := by
    have : (2 : ℕ) ^ p % 2 = 0 :=
      Nat.even_iff.mp (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    omega
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
    have h3 : ¬ 3 ∣ p := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      omega
    omega
  have hN9 : (2 ^ p + 1) % 9 = 3 ∨ (2 ^ p + 1) % 9 = 6 := by
    have hpe : p = 6 * (p / 6) + p % 6 := (Nat.div_add_mod p 6).symm
    have h64 : ((2 : ℕ) ^ 6) ^ (p / 6) % 9 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rcases hp6 with h | h
    · left
      have : (2 : ℕ) ^ p % 9 = 2 := by
        rw [hpe, h, pow_add, pow_mul, Nat.mul_mod, h64]; norm_num
      omega
    · right
      have : (2 : ℕ) ^ p % 9 = 5 := by
        rw [hpe, h, pow_add, pow_mul, Nat.mul_mod, h64]; norm_num
      omega
  have hq5 : 5 ≤ q := by
    by_contra hlt
    have hq2 := hq.two_le
    have hcases : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · omega
    · obtain ⟨c, hc⟩ := h3N
      rw [hc, Nat.mul_div_cancel_left c (by norm_num)] at hdiv
      omega
    · exact absurd hq (by norm_num)
  have : Fact q.Prime := ⟨hq⟩
  have h2p : (2 : ZMod q) ^ p = -1 := by
    have : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqN
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have hcast2 : ((q - 2 : ℕ) : ZMod q) = -2 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hcast1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hfac : ((Nat.factorial (q - 2) : ℕ) : ZMod q) = 1 := by
    have hw := ZMod.wilsons_lemma (p := q)
    have hs : q - 1 = (q - 2) + 1 := by omega
    have hf : Nat.factorial (q - 1) = (q - 1) * Nat.factorial (q - 2) := by
      conv_lhs => rw [hs, Nat.factorial_succ]
      rw [← hs]
    rw [hf] at hw
    push_cast at hw
    rw [hcast1] at hw
    linear_combination -hw
  have hfd : q ∣ Nat.factorial (q - 2) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.factorial_pos _), hfac]; simp
  have hpow : ∀ m : ℕ, q ∣ (q - 2) ^ (p * m) - 1 := by
    intro m
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    rw [hcast2, pow_mul, hpodd.neg_pow, h2p]
    simp
  have hg : ∀ m : ℕ, q ∣ Nat.gcd ((q - 2) ^ (p * m) - 1) (Nat.factorial (q - 2) - 1) :=
    fun m => Nat.dvd_gcd (hpow m) hfd
  refine ⟨⟨by omega, fun m _ => ?_⟩, fun m _ => hg m⟩
  have hf1 : 1 < Nat.factorial (q - 2) := Nat.one_lt_factorial.mpr (by omega)
  have hpos : 0 < Nat.gcd ((q - 2) ^ (p * m) - 1) (Nat.factorial (q - 2) - 1) :=
    Nat.gcd_pos_of_pos_right _ (by omega)
  have := Nat.le_of_dvd hpos (hg m)
  omega
