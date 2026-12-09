import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1
import Mathlib

/-!
The digit recurrence is Theorem 3.1 of A. Eswarathasan and E. Levine,
*p-integral harmonic sums*, Discrete Math. 91 (1991). The numerator/norm
characterization follows the merged proof of the finiteness conjecture’s
small-prime step (EswarathasanLevineConjecture, reduction 1, hypothesis 1).
-/

namespace HarmonicPrimeDigits

private theorem dvd_num_iff (p : ℕ) [Fact p.Prime] (q : ℚ) :
    (p : ℤ) ∣ q.num ↔ padicNorm p q < 1 := by
  have hp : p.Prime := Fact.out
  have hq : padicNorm p q = padicNorm p (q.num : ℚ) / padicNorm p (q.den : ℚ) := by
    rw [← padicNorm.div, Rat.num_div_den]
  constructor
  · intro h
    have h1 : padicNorm p (q.num : ℚ) < 1 := (padicNorm.int_lt_one_iff q.num).mpr h
    have h2 : ¬ p ∣ q.den := by
      intro hd
      have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
      have h3 := Nat.dvd_gcd (Int.natCast_dvd.mp h) hd
      rw [hcop] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
    rw [hq, (padicNorm.nat_eq_one_iff q.den).mpr h2, div_one]
    exact h1
  · intro h
    rw [hq] at h
    have hden0 : padicNorm p (q.den : ℚ) ≠ 0 :=
      padicNorm.nonzero (by exact_mod_cast q.den_nz)
    have hpos : 0 < padicNorm p (q.den : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm hden0)
    have h1 : padicNorm p (q.num : ℚ) < padicNorm p (q.den : ℚ) := by
      rwa [div_lt_one hpos] at h
    exact (padicNorm.int_lt_one_iff q.num).mp (lt_of_lt_of_le h1 (padicNorm.of_nat _))

variable {p : ℕ} [Fact p.Prime]

private lemma add_small {x y : ℚ} (hx : padicNorm p x < 1) (hy : padicNorm p y < 1) :
    padicNorm p (x + y) < 1 := lt_of_le_of_lt padicNorm.nonarchimedean (max_lt hx hy)

private lemma sum_small (n : ℕ) (f : ℕ → ℚ) (hf : ∀ i < n, padicNorm p (f i) < 1) :
    padicNorm p (∑ i ∈ Finset.range n, f i) < 1 := by
  induction n with
  | zero => simp [padicNorm.zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact add_small (ih fun i hi => hf i (by omega)) (hf n (by omega))

private lemma unit_norm {m : ℕ} (hm : 0 < m) (hmp : m < p) : padicNorm p (m : ℚ) = 1 :=
  (padicNorm.nat_eq_one_iff _).mpr (Nat.not_dvd_of_pos_of_lt hm hmp)

private lemma full_row (hp5 : 5 ≤ p) : padicNorm p (harmonic (p - 1)) < 1 := by
  have sum : padicNorm p (∑ i ∈ Finset.range (p - 1),
      (((i + 1 : ℕ) : ℚ)⁻¹ + (((p - 1 - 1 - i + 1 : ℕ) : ℚ)⁻¹))) < 1 := by
    apply sum_small
    intro i hi
    let j := p - 1 - 1 - i + 1
    have hj : 0 < j := by dsimp [j]; omega
    have hjp : j < p := by dsimp [j]; omega
    have he : ((i + 1 : ℕ) : ℚ) + (j : ℚ) = p := by exact_mod_cast (show i + 1 + j = p by dsimp [j]; omega)
    have hj0 : (j : ℚ) ≠ 0 := by positivity
    have hi0 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    change padicNorm p (((i + 1 : ℕ) : ℚ)⁻¹ + (j : ℚ)⁻¹) < 1
    have paired : ((i + 1 : ℕ) : ℚ)⁻¹ + (j : ℚ)⁻¹ = p / (((i + 1 : ℕ) : ℚ) * j) := by
      rw [← he]; field_simp; ring
    rw [paired, padicNorm.div, padicNorm.mul, unit_norm (m := i+1) (by omega) (by omega), unit_norm hj hjp,
      one_mul, div_one]
    exact padicNorm.padicNorm_p_lt_one_of_prime
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun i => ((i+1 : ℕ) : ℚ)⁻¹) (p-1)] at sum
  change padicNorm p (harmonic (p-1) + harmonic (p-1)) < 1 at sum
  rw [← two_mul, padicNorm.mul] at sum
  have h2 := unit_norm (p := p) (m := 2) (by decide) (by omega)
  norm_num at h2
  simpa [h2] using sum

private lemma shifted_term (m i : ℕ) (hi : 0 < i) (hip : i < p) :
    padicNorm p ((((p * m + i : ℕ) : ℚ)⁻¹) - ((i : ℚ)⁻¹)) < 1 := by
  have hd : ¬ p ∣ p * m + i := by
    exact fun h => Nat.not_dvd_of_pos_of_lt hi hip ((Nat.dvd_add_right (dvd_mul_right p m)).mp h)
  have hi0 : (i : ℚ) ≠ 0 := by positivity
  have hz : ((p * m + i : ℕ) : ℚ) ≠ 0 := by positivity
  have eq : (((p * m + i : ℕ) : ℚ)⁻¹) - ((i : ℚ)⁻¹) = -(p * (m : ℚ)) / (i * ((p*m+i : ℕ) : ℚ)) := by
    field_simp
    push_cast
    ring
  rw [eq, padicNorm.div, padicNorm.neg, padicNorm.mul, padicNorm.mul, unit_norm hi hip,
    (padicNorm.nat_eq_one_iff _).mpr hd, one_mul, div_one]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_nat _))
    padicNorm.padicNorm_p_lt_one_of_prime

private lemma partial_row (m r : ℕ) (hr : r < p) :
    padicNorm p (harmonic (p*m+r) - harmonic (p*m) - harmonic r) < 1 := by
  induction r with
  | zero => simp [padicNorm.zero]
  | succ r ih =>
    rw [show p*m+(r+1) = (p*m+r)+1 by omega, harmonic_succ, harmonic_succ r]
    have e := add_small (ih (by omega)) (shifted_term m (r+1) (by omega) hr)
    convert e using 2
    push_cast
    ring

private lemma whole_rows (hp5 : 5 ≤ p) (m : ℕ) :
    padicNorm p (harmonic (p*m) - harmonic m / p) < 1 := by
  induction m with
  | zero => simp [padicNorm.zero]
  | succ m ih =>
    have pre := partial_row (p := p) m (p-1) (by omega)
    have all := add_small (add_small ih (full_row hp5)) pre
    have ix : p*(m+1) = p*m+(p-1)+1 := by rw [Nat.mul_succ]; omega
    rw [ix, harmonic_succ, harmonic_succ m]
    have hi : ((p*m+(p-1)+1 : ℕ) : ℚ) = (p : ℚ) * ((m+1 : ℕ) : ℚ) := by exact_mod_cast ix.symm
    rw [hi, mul_inv]
    convert all using 2
    ring

private lemma digit_norm (hp5 : 5 ≤ p) (m r : ℕ) (hr : r<p) :
    padicNorm p (harmonic (p*m+r) - (harmonic m / p + harmonic r)) < 1 := by
  have h := add_small (whole_rows hp5 m) (partial_row m r hr)
  convert h using 2
  ring

private lemma translate_small {A B : ℚ} (h : padicNorm p (A-B) < 1) :
    padicNorm p A < 1 ↔ padicNorm p B < 1 := by
  constructor
  · intro ha
    have e : B = A - (A-B) := by ring
    rw [e]
    exact lt_of_le_of_lt padicNorm.sub (max_lt ha h)
  · intro hb
    have e : A = (A-B)+B := by ring
    rw [e]; exact add_small h hb

private lemma digit_integral (r : ℕ) (hr : r<p) : padicNorm p (harmonic r) ≤ 1 := by
  induction r with
  | zero => simp [padicNorm.zero]
  | succ r ih =>
    rw [harmonic_succ]
    apply le_trans padicNorm.nonarchimedean (max_le (ih (by omega)) ?_)
    rw [inv_eq_one_div, padicNorm.div, padicNorm.one, unit_norm (by omega) hr, div_one]

theorem digit (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) (r : Fin p) :
    (p : ℤ) ∣ (harmonic (p * m + r)).num ↔
      (p : ℤ) ∣ (harmonic m).num ∧ (p : ℤ) ∣ (harmonic m / p + harmonic r).num := by
  let : Fact p.Prime := ⟨hp⟩
  rw [dvd_num_iff, dvd_num_iff, dvd_num_iff]
  have stable := translate_small (digit_norm hp5 m r r.isLt)
  constructor
  · intro h
    have hc := stable.mp h
    refine ⟨?_, hc⟩
    have hh : padicNorm p (harmonic m / p) ≤ 1 := by
      have e : harmonic m / p = (harmonic m / p + harmonic r) - harmonic r := by ring
      rw [e]; exact padicNorm.sub.trans (max_le hc.le (digit_integral r r.isLt))
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e : harmonic m = (harmonic m / p) * p := (div_mul_cancel₀ _ hp0).symm
    rw [e, padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) hh)
      padicNorm.padicNorm_p_lt_one_of_prime
  · exact fun h => stable.mpr h.2

end HarmonicPrimeDigits

theorem OMA.solution : OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1.H1 := HarmonicPrimeDigits.digit
