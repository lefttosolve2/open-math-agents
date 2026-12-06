import OMAReductions.R_Erdos307_erdos_307_R2
import Mathlib

-- Step Erdos307.erdos_307.R2.H1: if gcd(a, b) = 1, 0 < b ≤ a, 1 < l, a^2 + b^2 < l a b,
-- b c + a d = a^2 + b^2, and l divides a and d (or b and c), then c = b and d = a.

/-!
From b (c - b) = a (a - d) and gcd(a, b) = 1 we get c = b + a t and d = a - b t for an integer t.
Since c ≥ 0 and b ≤ a, t ≥ -1; since d ≥ 0 and a < l b, t < l. In either divisibility case l is
coprime to the other of a, b and divides its product with t, so l divides t, and |t| < l gives t = 0.
-/

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R2.H1 := by
  intro a b c d l hab hb hba hl hlt heq hdiv
  have ha : 0 < a := by omega
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have hbaZ : (b : ℤ) ≤ a := by exact_mod_cast hba
  have hlZ : (1 : ℤ) < l := by exact_mod_cast hl
  have hcZ : (0 : ℤ) ≤ c := by positivity
  have hdZ : (0 : ℤ) ≤ d := by positivity
  have heqZ : (b : ℤ) * c + a * d = a ^ 2 + b ^ 2 := by exact_mod_cast heq
  have h1 : (b : ℤ) * (c - b) = a * (a - d) := by linarith
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have h2 : (a : ℤ) ∣ (c : ℤ) - b := hcop.dvd_of_dvd_mul_left ⟨(a : ℤ) - d, h1⟩
  obtain ⟨t, ht⟩ := h2
  have hd : (a : ℤ) - d = b * t := by
    have e : (a : ℤ) * (b * t) = a * (a - d) := by
      rw [← h1, ht]
      ring
    have := mul_left_cancel₀ haZ.ne' e
    linarith
  have hal : (a : ℤ) < l * b := by
    have hltZ : (a : ℤ) ^ 2 + b ^ 2 < l * (a * b) := by exact_mod_cast hlt
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon haZ.le, sq_nonneg (b : ℤ)]
  have ht1 : -1 ≤ t := by
    by_contra hcon
    rw [not_le] at hcon
    have : t ≤ -2 := by omega
    nlinarith [mul_le_mul_of_nonneg_left this haZ.le]
  have ht2 : t < l := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hbZ.le]
  have hlt' : (l : ℤ) ∣ t := by
    rcases hdiv with ⟨hla, hld⟩ | ⟨hlb, hlc⟩
    · have hla' : (l : ℤ) ∣ a := by exact_mod_cast hla
      have hld' : (l : ℤ) ∣ d := by exact_mod_cast hld
      have hc2 : IsCoprime (l : ℤ) (b : ℤ) := hcop.of_isCoprime_of_dvd_left hla'
      have : (l : ℤ) ∣ b * t := by
        rw [← hd]
        exact dvd_sub hla' hld'
      exact hc2.dvd_of_dvd_mul_left this
    · have hlb' : (l : ℤ) ∣ b := by exact_mod_cast hlb
      have hlc' : (l : ℤ) ∣ c := by exact_mod_cast hlc
      have hc2 : IsCoprime (l : ℤ) (a : ℤ) := hcop.symm.of_isCoprime_of_dvd_left hlb'
      have : (l : ℤ) ∣ a * t := by
        rw [← ht]
        exact dvd_sub hlc' hlb'
      exact hc2.dvd_of_dvd_mul_left this
  have ht0 : t = 0 := Int.eq_zero_of_abs_lt_dvd hlt' (abs_lt.mpr ⟨by linarith, ht2⟩)
  rw [ht0] at ht hd
  constructor
  · have : (c : ℤ) = b := by linarith
    exact_mod_cast this
  · have : (d : ℤ) = a := by linarith
    exact_mod_cast this
