import OMAReductions.R_oeis_a000166_R1
import Mathlib

/-!
# Covering obstruction for the odd-prime-exponent case

The identity `D(n) ≡ (-1)^(n+m) D(m) (mod n - m)` (proved in
`oeis-a000166.R1.H2.R1` for all `m < n`) transfers verbatim to odd prime
exponents: if `D(n) = a^k` then `(-1)^(n+m) D(m)` must be a `k`-th power
modulo every prime divisor of `n - m`. This is informative exactly when
`k ∣ p - 1` (otherwise the `k`-th power map on `ZMod p` is surjective).
The residual case below is therefore exactly the set of candidates where no
modulus `n - m` with `p ≡ 1 (mod k)` detects the power — the true open core
of H3. -/

namespace OMA.R_oeis_a000166_R1_H3_R1

/-- Termwise congruence lifts to finite products. -/
theorem modeq_prod {s : Finset ℕ} {f g : ℕ → ℤ} {q : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD q]) :
    (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [ZMOD q] := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Termwise congruence lifts to finite sums. -/
theorem modeq_sum {s : Finset ℕ} {f g : ℕ → ℤ} {q : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD q]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD q] := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The general residue identity for derangement numbers:
`D(n) ≡ (-1)^(n+m) D(m) (mod n - m)` for all `m < n`. -/
theorem derangement_modeq_sub {n m : ℕ} (hm : m < n) :
    (numDerangements n : ℤ) ≡ (-1 : ℤ) ^ (n + m) * (numDerangements m : ℤ)
      [ZMOD ((n - m : ℕ) : ℤ)] := by
  obtain ⟨q, rfl⟩ : ∃ q, n = m + q := ⟨n - m, by omega⟩
  have hq : 0 < q := by omega
  simp only [Nat.add_sub_cancel_left]
  have hsign : (-1 : ℤ) ^ (m + q + m) = (-1) ^ q := by
    rw [show m + q + m = q + 2 * m by omega, pow_add, pow_mul]
    simp
  rw [hsign, numDerangements_sum (m + q), numDerangements_sum m,
    show m + q + 1 = q + (m + 1) by omega, Finset.sum_range_add]
  have hzero : (∑ k ∈ Finset.range q,
      (-1 : ℤ) ^ k * (Nat.ascFactorial (k + 1) (m + q - k) : ℤ)) ≡ 0 [ZMOD (q : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    apply Finset.dvd_sum
    rintro k hk
    apply Dvd.dvd.mul_left
    have hkq : k < q := Finset.mem_range.mp hk
    have hdvd : q ∣ Nat.ascFactorial (k + 1) (m + q - k) := by
      rw [Nat.ascFactorial_eq_prod_range]
      have hmem : q - 1 - k ∈ Finset.range (m + q - k) := by
        rw [Finset.mem_range]
        omega
      have hval : k + 1 + (q - 1 - k) = q := by omega
      have h := Finset.dvd_prod_of_mem (f := fun i => k + 1 + i) hmem
      rw [hval] at h
      exact h
    exact_mod_cast hdvd
  have hsecond : (∑ r ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (q + r) * (Nat.ascFactorial (q + r + 1) (m + q - (q + r)) : ℤ))
      ≡ (-1 : ℤ) ^ q * (∑ r ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ r * (Nat.ascFactorial (r + 1) (m - r) : ℤ)) [ZMOD (q : ℤ)] := by
    rw [Finset.mul_sum]
    apply modeq_sum
    intro r hr
    have harg : m + q - (q + r) = m - r := by omega
    rw [harg, pow_add, mul_assoc]
    apply Int.ModEq.mul_left
    apply Int.ModEq.mul_left
    rw [Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range,
      Nat.cast_prod, Nat.cast_prod]
    apply modeq_prod
    intro i hi
    rw [Int.modEq_iff_add_fac]
    exact ⟨-1, by push_cast; ring⟩
  simpa using hzero.add hsecond

/-- If some divisor of `n - m` sees a non-`k`-th-power residue, `D(n)` is not
a `k`-th power. No primality of the modulus is needed. -/
theorem not_pow_of_obstruction {n m a p k : ℕ} (hm : m < n)
    (hpd : p ∣ n - m)
    (hnp : ∀ y : ZMod p,
      y ^ k ≠ (↑((-1 : ℤ) ^ (n + m) * (numDerangements m : ℤ)) : ZMod p)) :
    numDerangements n ≠ a ^ k := by
  intro h
  apply hnp (a : ZMod p)
  have hme := (derangement_modeq_sub hm).of_dvd
    (show ((p : ℕ) : ℤ) ∣ ((n - m : ℕ) : ℤ) by exact_mod_cast hpd)
  have hcast : ((numDerangements n : ℤ) : ZMod p) =
      (↑((-1 : ℤ) ^ (n + m) * (numDerangements m : ℤ)) : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr hme
  rw [h] at hcast
  rw [← Nat.cast_pow]
  simpa using hcast

/-- Obstruction-free residual candidates with even `n`: no modulus `n - m`
with `p ≡ 1 (mod k)` detects the `k`-th power. -/
def H1 : Prop :=
  ∀ n a k : ℕ, 10000 < n → 1 < a → k.Prime → Odd k → Even n →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ m p : ℕ, m < n → p.Prime → p ∣ n - m → k ∣ p - 1 →
      ∃ y : ZMod p,
        y ^ k = (↑((-1 : ℤ) ^ (n + m) * (numDerangements m : ℤ)) : ZMod p)) →
    numDerangements n ≠ a ^ k

/-- Obstruction-free residual candidates with odd `n`. -/
def H2 : Prop :=
  ∀ n a k : ℕ, 10000 < n → 1 < a → k.Prime → Odd k → Odd n →
    n % 8 = 1 → k ∣ (n - 1).factorization 2 →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ m p : ℕ, m < n → p.Prime → p ∣ n - m → k ∣ p - 1 →
      ∃ y : ZMod p,
        y ^ k = (↑((-1 : ℤ) ^ (n + m) * (numDerangements m : ℤ)) : ZMod p)) →
    numDerangements n ≠ a ^ k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1.H3 := by
  intro h1 h2 n a k hn ha hk hodd h8 h9 hv1 hv2
  by_cases hof : ∀ m p : ℕ, m < n → p.Prime → p ∣ n - m → k ∣ p - 1 →
      ∃ y : ZMod p,
        y ^ k = (↑((-1 : ℤ) ^ (n + m) * (numDerangements m : ℤ)) : ZMod p)
  · rcases Nat.even_or_odd n with he | ho2
    · exact h1 n a k hn ha hk hodd he h9 hv1 hv2 hof
    · obtain ⟨h81, hkv⟩ := h8 ho2
      exact h2 n a k hn ha hk hodd ho2 h81 hkv h9 hv1 hv2 hof
  · push_neg at hof
    obtain ⟨m, p, hm, -, hpd, -, hnp⟩ := hof
    exact not_pow_of_obstruction hm hpd hnp

end OMA.R_oeis_a000166_R1_H3_R1
