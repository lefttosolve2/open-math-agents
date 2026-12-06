import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Small-prime sieve exclusion for `Erdos1209.erdos_1209.parts.iii.d.R2.H1`

Taking `n = 1` and `K = Set.univ`, any prime `p` dividing the Fermat number `1 + 2^(2^k)` is odd
and `2` has multiplicative order `2^(k+1)` modulo `p`, forcing `2^(k+1) ∣ p - 1`, hence
`k < 2^(k+1) < p`. In particular, no prime `p ≤ k` can divide `1 + 2^(2^k)` (let alone its square).
-/

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2.H1 := by
  refine ⟨1, Set.univ, Set.infinite_univ, fun k _ p hp hpk hdvd2 => ?_⟩
  have hdvd : p ∣ 1 + 2 ^ (2 ^ k) := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd2
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2dvd : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
    have h2one : 2 ∣ 1 := (Nat.dvd_add_left h2dvd).mp hdvd
    omega
  let : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := hp.two_le
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne0
  have hpow_neg : (2 : ZMod p) ^ (2 ^ k) = -1 := by
    have h0 : ((1 + 2 ^ (2 ^ k) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hu_pow : u ^ (2 ^ k) = -1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, u, Units.val_mk0]
    exact hpow_neg
  have hu_ne1 : u ^ (2 ^ k) ≠ 1 := by
    rw [hu_pow]
    intro h
    have hval : (-1 : ZMod p) = 1 := congrArg Units.val h
    apply h2ne0
    linear_combination -hval
  have hu_one : u ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hu_pow]
    simp
  have hord : orderOf u = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow hu_ne1 hu_one
  have hcard_dvd : 2 ^ (k + 1) ∣ p - 1 := by
    rw [← hord, ← ZMod.card_units p]
    exact orderOf_dvd_card
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hle : 2 ^ (k + 1) ≤ p - 1 := Nat.le_of_dvd hp1 hcard_dvd
  have hlt : k < 2 ^ (k + 1) := lt_trans (Nat.lt_pow_self (by decide : 1 < 2))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))
  omega
