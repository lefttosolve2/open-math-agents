import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-!
# Residues of the harmonic-factorial sequence A000276

For every modulus m ≥ 1, the terms at indices m+k+2 are congruent to
(m−1)! (k+1)!. For prime m this identifies every zero from index m+2 onward.
The indexing uses Jovović's formula from https://oeis.org/A000276.
-/

namespace HarmonicFactorialResidues

/-- The integral numerator n! (H_n − 1). -/
def numerator : ℕ → ℤ
  | 0 => -1
  | n + 1 => (n + 1 : ℤ) * numerator n + n.factorial

theorem numerator_eq (n : ℕ) :
    (numerator n : ℚ) = n.factorial * (harmonic n - 1) := by
  induction n with
  | zero => norm_num [numerator]
  | succ n ih =>
    simp only [numerator, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, ih,
      Nat.factorial_succ, harmonic_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- An integer model of A000276 on its OEIS domain n ≥ 4. -/
def term (n : ℕ) : ℤ := ((n - 1 : ℕ) : ℤ) * numerator (n - 2)

theorem term_eq (n : ℕ) :
    (term (n + 2) : ℚ) = (n + 1).factorial * (harmonic n - 1) := by
  simp [term, numerator_eq, Nat.factorial_succ]
  ring

private theorem numerator_mod (m : ℕ) (hm : 0 < m) (k : ℕ) :
    (numerator (m + k) : ZMod m) = ((m - 1).factorial : ZMod m) * k.factorial := by
  induction k with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      have h : (m : ZMod (m + 1)) + 1 = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_self (m + 1))
      simp [numerator, h]
  | succ k ih =>
    have hf : ((m + k).factorial : ZMod m) = 0 :=
      (ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_factorial hm (by omega))
    rw [← Nat.add_assoc, numerator]
    push_cast
    simp [ih, hf, Nat.factorial_succ]
    ring

theorem residue (m : ℕ) (hm : 0 < m) (k : ℕ) :
    (term (m + k + 2) : ZMod m) =
      ((m - 1).factorial : ZMod m) * (k + 1).factorial := by
  simp [term, numerator_mod m hm, Nat.factorial_succ]
  ring

theorem prime_residue (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (term (p + k + 2) : ZMod p) = -((k + 1).factorial : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [residue p hp.pos, ZMod.wilsons_lemma]
  simp

theorem prime_zero_iff (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (term (p + k + 2) : ZMod p) = 0 ↔ p ≤ k + 1 := by
  rw [prime_residue p hp, neg_eq_zero, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]

theorem wilson_test (m : ℕ) (hm : 1 < m) :
    (term (m + 2) : ZMod m) = -1 ↔ m.Prime := by
  have h : (term (m + 2) : ZMod m) = (m - 1).factorial := by
    simpa using residue m (by omega) 0
  rw [h, Nat.prime_iff_fac_equiv_neg_one (by omega : m ≠ 1)]

/-- Composite moduli greater than four divide every term in the same tail. -/
theorem composite_zero (m : ℕ) (hm : 4 < m) (hc : ¬m.Prime) (k : ℕ) :
    (term (m + k + 2) : ZMod m) = 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hc
  have ha2 : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  have hsum : a + b ≤ m - 1 := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha2
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb2
    have hxy : 0 < x + y := by
      by_contra! h
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      simp_all
    have : (2 + x) + (2 + y) < m := by nlinarith [Nat.zero_le (x * y)]
    omega
  have hdvd : m ∣ (m - 1).factorial := by
    calc
      m = a * b := hab.symm
      _ ∣ a.factorial * b.factorial :=
        Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) le_rfl) (Nat.dvd_factorial (by omega) le_rfl)
      _ ∣ (a + b).factorial := Nat.factorial_mul_factorial_dvd_factorial_add a b
      _ ∣ (m - 1).factorial := Nat.factorial_dvd_factorial hsum
  rw [residue m (by omega), (ZMod.natCast_eq_zero_iff ..).2 hdvd, zero_mul]

private theorem power_dvd_factorial (m : ℕ) (hm : 0 < m) (e : ℕ) :
    m ^ e ∣ (e * m).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hm le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem power_dvd_numerator (m : ℕ) (hm : 0 < m) (e n : ℕ)
    (hn : (e + 1) * m ≤ n) : (m : ℤ) ^ e ∣ numerator n := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    let first := (e + 2) * m
    have hstep : (e + 1) * m + m = first := by dsimp [first]; ring
    have hpos : 0 < first := by omega
    have factor : ∀ j, (e + 1) * m ≤ j → (m : ℤ) ^ (e + 1) ∣ (j.factorial : ℤ) := by
      intro j hj
      exact_mod_cast (power_dvd_factorial m hm (e + 1)).trans (Nat.factorial_dvd_factorial hj)
    have hprev : (e + 1) * m ≤ first - 1 := by omega
    have hbase : (m : ℤ) ^ (e + 1) ∣ numerator first := by
      rw [show first = (first - 1) + 1 by omega, numerator]
      apply dvd_add _ (factor _ hprev)
      rw [pow_succ']
      apply mul_dvd_mul _ (ih _ hprev)
      have hdiv : m ∣ first := ⟨e + 2, Nat.mul_comm ..⟩
      have hz : (m : ℤ) ∣ (first : ℤ) := by exact_mod_cast hdiv
      have heq : ((first - 1 : ℕ) : ℤ) + 1 = (first : ℤ) := by
        exact_mod_cast (show first - 1 + 1 = first by omega)
      rwa [heq]
    change first ≤ n at hn
    induction n, hn using Nat.le_induction with
    | base => exact hbase
    | succ n hn hind =>
      rw [numerator]
      exact dvd_add (dvd_mul_of_dvd_right hind _) (factor _ (by omega))

/-- A divisibility bound for the integer model at index n+2. -/
theorem power_dvd_tail (m : ℕ) (hm : 0 < m) (e n : ℕ) (hn : (e + 1) * m ≤ n) :
    (m : ℤ) ^ e ∣ term (n + 2) := by
  simpa [term] using dvd_mul_of_dvd_right (power_dvd_numerator m hm e n hn) (n + 1 : ℤ)

/-- From index (e+1)m+1 onward, mᵉ divides every term. -/
theorem power_dvd_from (m : ℕ) (hm : 0 < m) (e j : ℕ) (hj : (e + 1) * m < j) :
    (m : ℤ) ^ e ∣ term j := by
  cases e with
  | zero => simp
  | succ e =>
    change (e + 2) * m < j at hj
    by_cases h : (e + 2) * m + 1 = j
    · subst j
      let t := (e + 2) * m
      have hprev : (e + 1) * m ≤ t - 1 := by
        have : t = (e + 1) * m + m := by dsimp [t]; ring
        omega
      have hfac : (m : ℤ) ∣ (t : ℤ) := by
        exact_mod_cast (show m ∣ t from ⟨e + 2, Nat.mul_comm ..⟩)
      change (m : ℤ) ^ (e + 1) ∣ term (t + 1)
      simpa [term, pow_succ'] using mul_dvd_mul hfac (power_dvd_numerator m hm e _ hprev)
    · have hlow : (e + 2) * m ≤ j - 2 := by omega
      simpa [Nat.sub_add_cancel (show 2 ≤ j by omega)] using power_dvd_tail m hm (e + 1) (j - 2) hlow

/-- The cutoff 2p+1 for the first power is sharp, because its preceding term is 1 mod p. -/
theorem last_nonzero (p : ℕ) (hp : p.Prime) : (term (2 * p) : ZMod p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have h := prime_residue p hp (p - 2)
  rw [show p + (p - 2) + 2 = 2 * p by omega, show p - 2 + 1 = p - 1 by omega,
    ZMod.wilsons_lemma, neg_neg] at h
  exact h

#print axioms power_dvd_from
#print axioms last_nonzero
#print axioms power_dvd_tail
#print axioms composite_zero
#print axioms term_eq
#print axioms prime_zero_iff
#print axioms wilson_test

end HarmonicFactorialResidues
