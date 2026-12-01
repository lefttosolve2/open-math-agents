import OMAReductions.R_oeis_a248136_R1
import Mathlib

/-!
# Symmetry of central Delannoy numbers modulo a prime

For a prime `p` and `0 < n < p`, we show `D (p - n) ≡ D (n - 1) [MOD p]` term-by-term in
`ZMod p`. Extending both sums to `k ∈ Finset.range p`, multiplying the `k`-th term by
`(k !)^2 ≠ 0` in `ZMod p` yields
`∏ i ∈ range k, ((m : ZMod p) - i) * ((m : ZMod p) + 1 + i)`,
which is invariant under `m ↦ -1 - m`. Since `(p - n : ZMod p) = -1 - (n - 1 : ZMod p)`,
every term coincides in `ZMod p`, giving `D (p - n) % p = D (n - 1) % p`.
-/

open Finset OMA.S_oeis_a248136
open scoped BigOperators

private lemma descFactorial_cast_zmod (p m k : ℕ) :
    ((m.descFactorial k : ℕ) : ZMod p) = ∏ i ∈ Finset.range k, ((m : ZMod p) - (i : ZMod p)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hkm : k ≤ m
    · rw [Nat.cast_sub hkm, mul_comm]
    · have h0 : m - k = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul]
      have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hprod0 : ∏ i ∈ Finset.range (k + 1), ((m : ZMod p) - (i : ZMod p)) = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      rw [Finset.prod_range_succ] at hprod0
      exact hprod0.symm

private lemma ascFactorial_cast_zmod (p m k : ℕ) :
    (((m + k).descFactorial k : ℕ) : ZMod p) =
      ∏ i ∈ Finset.range k, ((m : ZMod p) + 1 + (i : ZMod p)) := by
  rw [descFactorial_cast_zmod, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h1n : k - 1 - i + i + 1 = k := by omega
  have h1z : ((k - 1 - i : ℕ) : ZMod p) + (i : ZMod p) + 1 = (k : ZMod p) := by
    simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) h1n
  push_cast
  linear_combination -h1z

theorem OMA.solution : OMA.R_oeis_a248136_R1.H1 := by
  intro p n hp hn0 hnp
  have : Fact p.Prime := ⟨hp⟩
  suffices hz : (D (p - n) : ZMod p) = (D (n - 1) : ZMod p) by
    have h := congrArg ZMod.val hz
    simpa [ZMod.val_natCast] using h
  have hsum_eq : ∀ m : ℕ, m < p →
      (D m : ZMod p) = ∑ k ∈ Finset.range p, ((m.choose k * (m + k).choose k : ℕ) : ZMod p) := by
    intro m hmp
    rw [D, Nat.cast_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ p)) ?_
    intro k _ hknot
    rw [Finset.mem_range] at hknot
    rw [Nat.choose_eq_zero_of_lt (by omega : m < k), zero_mul, Nat.cast_zero]
  rw [hsum_eq (p - n) (by omega), hsum_eq (n - 1) (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkfac_ne : ((k.factorial : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ k.factorial := (ZMod.natCast_eq_zero_iff k.factorial p).mp h0
    have hle : p ≤ k := (hp.dvd_factorial).mp hdvd
    omega
  have hk2_ne : (((k.factorial : ℕ) : ZMod p) ^ 2) ≠ 0 := pow_ne_zero 2 hkfac_ne
  apply mul_left_cancel₀ hk2_ne
  have hterm : ∀ m : ℕ,
      (((k.factorial : ℕ) : ZMod p) ^ 2) * ((m.choose k * (m + k).choose k : ℕ) : ZMod p) =
        ∏ i ∈ Finset.range k, (((m : ZMod p) - (i : ZMod p)) * ((m : ZMod p) + 1 + (i : ZMod p))) := by
    intro m
    have h1 : k.factorial * m.choose k = m.descFactorial k :=
      (Nat.descFactorial_eq_factorial_mul_choose m k).symm
    have h2 : k.factorial * (m + k).choose k = (m + k).descFactorial k :=
      (Nat.descFactorial_eq_factorial_mul_choose (m + k) k).symm
    have hmul : (((k.factorial : ℕ) : ZMod p) ^ 2) * ((m.choose k * (m + k).choose k : ℕ) : ZMod p) =
        ((m.descFactorial k : ℕ) : ZMod p) * (((m + k).descFactorial k : ℕ) : ZMod p) := by
      rw [← h1, ← h2]
      push_cast
      ring
    rw [hmul, descFactorial_cast_zmod, ascFactorial_cast_zmod, Finset.prod_mul_distrib]
  rw [hterm (p - n), hterm (n - 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm_eq : ((p - n : ℕ) : ZMod p) = -1 - ((n - 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hnp.le, Nat.cast_sub hn0, ZMod.natCast_self, Nat.cast_one]
    ring
  rw [hm_eq]
  ring
