import OMAStatements.S_oeis_a174490
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-!
# Proof of OEIS A174490 Denominator Conjecture

We prove that for every `n ≥ 1`, the denominator in lowest terms of the coefficient `a n`
of `x^n` in `exp(∑_{m≥1} x^m / (m * 2^(m^2)))` equals `2^(n^2) * 2^(padicValNat 2 n)`.

The proof has three main steps:
1. Differentiating `expSeries = exp(logSeries)` yields the recurrence
   `n * a n = ∑_{j < n} a (n - 1 - j) / 2^((j + 1)^2)`.
2. Strong induction on `n ≥ 1` shows `a n = u / (v * 2^(n^2 + padicValNat 2 n))` with `u, v` odd,
   giving exact 2-adic denominator valuation `n^2 + padicValNat 2 n`.
3. For every odd prime `p`, Dwork's lemma applied to
   `expSeries^p = exp(p * logSeries(X) - logSeries(X^p)) * expSeries(X^p)`
   and strong induction show `¬ p ∣ (a n).den`.
-/

namespace OMA.P_oeis_a174490

open PowerSeries
open OMA.S_oeis_a174490

private noncomputable abbrev a (n : ℕ) : ℚ := coeff n expSeries

private lemma constantCoeff_logSeries : constantCoeff logSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, logSeries, coeff_mk]
  simp

private lemma hasSubst_logSeries : HasSubst logSeries :=
  HasSubst.of_constantCoeff_zero' constantCoeff_logSeries

private lemma constantCoeff_exp_subst {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    constantCoeff ((PowerSeries.exp ℚ).subst f) = 1 := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hsf, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : coeff 0 (f ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, hf, zero_pow hd]
    simp [h0]

private lemma a_zero : a 0 = 1 := by
  change coeff 0 ((PowerSeries.exp ℚ).subst logSeries) = 1
  rw [coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_exp_subst constantCoeff_logSeries

private lemma derivative_exp_subst {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    d⁄dX ℚ ((PowerSeries.exp ℚ).subst f) =
      (PowerSeries.exp ℚ).subst f * d⁄dX ℚ f := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  rw [derivative_subst hsf, derivative_exp]

private lemma eq_one_of_derivative_eq_zero {F : PowerSeries ℚ}
    (hd : d⁄dX ℚ F = 0) (hc : constantCoeff F = 1) : F = 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, hc, coeff_one]
    simp
  | succ n =>
    have h := congrArg (coeff n) hd
    rw [coeff_derivative, map_zero] at h
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h0 : coeff (n + 1) F = 0 := by
      have : coeff (n + 1) F * ((n + 1 : ℕ) : ℚ) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using h
      exact (mul_eq_zero.mp this).resolve_right hne
    rw [h0, coeff_one]
    simp

private lemma exp_subst_add {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g =
      (PowerSeries.exp ℚ).subst (f + g) := by
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hneg : constantCoeff (-(f + g)) = 0 := by simp [hf, hg]
  have hW1 : (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g *
      (PowerSeries.exp ℚ).subst (-(f + g)) = 1 := by
    apply eq_one_of_derivative_eq_zero
    · rw [Derivation.leibniz, Derivation.leibniz, derivative_exp_subst hf,
        derivative_exp_subst hg, derivative_exp_subst hneg, map_neg, map_add]
      simp only [smul_eq_mul]
      ring
    · rw [map_mul, map_mul, constantCoeff_exp_subst hf, constantCoeff_exp_subst hg,
        constantCoeff_exp_subst hneg]
      ring
  have hW2 : (PowerSeries.exp ℚ).subst (f + g) *
      (PowerSeries.exp ℚ).subst (-(f + g)) = 1 := by
    apply eq_one_of_derivative_eq_zero
    · rw [Derivation.leibniz, derivative_exp_subst hfg, derivative_exp_subst hneg, map_neg]
      simp only [smul_eq_mul]
      ring
    · rw [map_mul, constantCoeff_exp_subst hfg, constantCoeff_exp_subst hneg]
      ring
  calc
    (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g
      = (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g *
          ((PowerSeries.exp ℚ).subst (-(f + g)) * (PowerSeries.exp ℚ).subst (f + g)) := by
        rw [mul_comm ((PowerSeries.exp ℚ).subst (-(f + g))), hW2, mul_one]
    _ = ((PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g *
          (PowerSeries.exp ℚ).subst (-(f + g))) * (PowerSeries.exp ℚ).subst (f + g) := by ring
    _ = (PowerSeries.exp ℚ).subst (f + g) := by rw [hW1, one_mul]

private lemma exp_subst_pow {f : PowerSeries ℚ} (hf : constantCoeff f = 0) (k : ℕ) :
    ((PowerSeries.exp ℚ).subst f) ^ k = (PowerSeries.exp ℚ).subst ((k : ℚ) • f) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_smul]
    symm
    apply eq_one_of_derivative_eq_zero
    · rw [derivative_exp_subst (by simp), map_zero, mul_zero]
    · exact constantCoeff_exp_subst (by simp)
  | succ k ih =>
    rw [pow_succ, ih, exp_subst_add]
    · congr 1
      rw [Nat.cast_succ, add_smul, one_smul]
    · simp [hf]
    · exact hf

/-! ### Part 1: Recurrence for `a n` -/

private lemma coeff_derivative_logSeries (j : ℕ) :
    coeff j (d⁄dX ℚ logSeries) = 1 / (2 : ℚ) ^ ((j + 1) ^ 2) := by
  rw [coeff_derivative, logSeries, coeff_mk]
  have hj : j + 1 ≠ 0 := Nat.succ_ne_zero j
  simp only [hj, ↓reduceIte]
  have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  push_cast
  field_simp [hne]

private lemma recurrence (m : ℕ) :
    ((m + 1 : ℕ) : ℚ) * a (m + 1) =
      ∑ j ∈ Finset.range (m + 1), a (m - j) / (2 : ℚ) ^ ((j + 1) ^ 2) := by
  have hd : d⁄dX ℚ expSeries = d⁄dX ℚ logSeries * expSeries := by
    rw [mul_comm]
    exact derivative_exp_subst constantCoeff_logSeries
  have h := congrArg (coeff m) hd
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j i => coeff j (d⁄dX ℚ logSeries) * coeff i expSeries) m] at h
  have h1 : ((m + 1 : ℕ) : ℚ) * a (m + 1) = coeff (m + 1) expSeries * ((m : ℚ) + 1) := by
    push_cast; ring
  rw [h1, h]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_derivative_logSeries]
  change 1 / (2 : ℚ) ^ ((j + 1) ^ 2) * a (m - j) = a (m - j) / (2 : ℚ) ^ ((j + 1) ^ 2)
  ring

/-! ### Part 2: Exact 2-adic Valuation of `a n` -/

private lemma sum_even_over_odd {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ p q : ℤ, Odd q ∧ f i = (2 * p : ℚ) / (q : ℚ)) :
    ∃ P Q : ℤ, Odd Q ∧ ∑ i ∈ s, f i = (2 * P : ℚ) / (Q : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, odd_one, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨p, q, hq, hfx⟩ := hf x (Finset.mem_insert_self x s)
    obtain ⟨P, Q, hQ, hsum⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨p * Q + P * q, q * Q, hq.mul hQ, ?_⟩
    rw [Finset.sum_insert hx, hfx, hsum]
    have hq0 : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact (Int.not_odd_zero hq))
    have hQ0 : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact (Int.not_odd_zero hQ))
    push_cast
    field_simp [hq0, hQ0]

private lemma padicValNat_two_lt {r : ℕ} (hr : 1 ≤ r) : padicValNat 2 r < r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 2 ^ padicValNat 2 r ≤ r :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h2 : r < 2 ^ r := Nat.lt_two_pow_self
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h1 h2)

private lemma two_adic_rep : ∀ n : ℕ, 1 ≤ n →
    ∃ u v : ℤ, Odd u ∧ Odd v ∧
      a n = (u : ℚ) / ((v : ℚ) * (2 : ℚ) ^ (n ^ 2 + padicValNat 2 n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hrec := recurrence m
    rw [Finset.sum_range_succ, Nat.sub_self, a_zero] at hrec
    have hmul : ((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ ((m + 1) ^ 2) * a (m + 1) =
        1 + ∑ j ∈ Finset.range m,
          (2 : ℚ) ^ ((m + 1) ^ 2) * (a (m - j) / (2 : ℚ) ^ ((j + 1) ^ 2)) := by
      have h2 : (2 : ℚ) ^ ((m + 1) ^ 2) ≠ 0 := by positivity
      calc
        ((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ ((m + 1) ^ 2) * a (m + 1)
          = (2 : ℚ) ^ ((m + 1) ^ 2) * (((m + 1 : ℕ) : ℚ) * a (m + 1)) := by ring
        _ = (2 : ℚ) ^ ((m + 1) ^ 2) *
            ((∑ j ∈ Finset.range m, a (m - j) / (2 : ℚ) ^ ((j + 1) ^ 2)) +
              1 / (2 : ℚ) ^ ((m + 1) ^ 2)) := by rw [hrec]
        _ = 1 + ∑ j ∈ Finset.range m,
            (2 : ℚ) ^ ((m + 1) ^ 2) * (a (m - j) / (2 : ℚ) ^ ((j + 1) ^ 2)) := by
          rw [mul_add, Finset.mul_sum, mul_one_div_cancel h2, add_comm]
    have hterms : ∀ j ∈ Finset.range m,
        ∃ p q : ℤ, Odd q ∧
          (2 : ℚ) ^ ((m + 1) ^ 2) * (a (m - j) / (2 : ℚ) ^ ((j + 1) ^ 2)) =
            (2 * p : ℚ) / (q : ℚ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      set r := m - j
      have hr1 : 1 ≤ r := by omega
      have hrlt : r < m + 1 := by omega
      obtain ⟨ur, vr, _, hvr_odd, har⟩ := ih r hrlt hr1
      have hval_lt : padicValNat 2 r < r := padicValNat_two_lt hr1
      have hsum_eq : r + (j + 1) = m + 1 := by omega
      have hexp_lt : r ^ 2 + padicValNat 2 r + (j + 1) ^ 2 < (m + 1) ^ 2 := by
        have hsq : (m + 1) ^ 2 = r ^ 2 + (j + 1) ^ 2 + 2 * r * (j + 1) := by
          rw [← hsum_eq]; ring
        have h2r : 2 * r ≤ 2 * r * (j + 1) := by nlinarith
        omega
      set d := (m + 1) ^ 2 - (r ^ 2 + padicValNat 2 r + (j + 1) ^ 2)
      have hd1 : 1 ≤ d := by omega
      refine ⟨ur * 2 ^ (d - 1), vr, hvr_odd, ?_⟩
      rw [har]
      have hvr0 : (vr : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact Int.not_odd_zero hvr_odd)
      have hsplit : (m + 1) ^ 2 = d + (r ^ 2 + padicValNat 2 r) + (j + 1) ^ 2 := by omega
      have hpow2 : (2 : ℚ) ^ ((m + 1) ^ 2) =
          (2 : ℚ) ^ d * (2 : ℚ) ^ (r ^ 2 + padicValNat 2 r) * (2 : ℚ) ^ ((j + 1) ^ 2) := by
        rw [hsplit, pow_add, pow_add]
      have hd_eq : (2 : ℚ) ^ d = 2 * (2 : ℚ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow2]
      push_cast
      rw [hd_eq]
      have h2a : (2 : ℚ) ^ (r ^ 2 + padicValNat 2 r) ≠ 0 := by positivity
      have h2b : (2 : ℚ) ^ ((j + 1) ^ 2) ≠ 0 := by positivity
      field_simp [hvr0, h2a, h2b]
    obtain ⟨P, Q, hQ_odd, hsum⟩ := sum_even_over_odd (Finset.range m) _ hterms
    rw [hsum] at hmul
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set v2 := padicValNat 2 (m + 1)
    have hdvd : 2 ^ v2 ∣ (m + 1) := pow_padicValNat_dvd
    set n_odd := (m + 1) / 2 ^ v2
    have hn_fac : (m + 1) = 2 ^ v2 * n_odd := (Nat.mul_div_cancel' hdvd).symm
    have hn_odd_not_even : ¬ 2 ∣ n_odd := by
      intro h2dvd
      have hpow_dvd : 2 ^ (v2 + 1) ∣ (m + 1) := by
        rw [pow_succ, hn_fac]
        exact Nat.mul_dvd_mul_left _ h2dvd
      have hle : v2 + 1 ≤ padicValNat 2 (m + 1) :=
        (padicValNat_dvd_iff_le (by omega : m + 1 ≠ 0)).mp hpow_dvd
      omega
    have hn_odd_int : Odd (n_odd : ℤ) := by
      rw [Int.odd_iff]
      have : n_odd % 2 = 1 := by omega
      omega
    have hQ0 : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact Int.not_odd_zero hQ_odd)
    have hn0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hnum_odd : Odd (Q + 2 * P) := by
      obtain ⟨k, hk⟩ := hQ_odd
      exact ⟨k + P, by omega⟩
    refine ⟨Q + 2 * P, Q * (n_odd : ℤ), hnum_odd, hQ_odd.mul hn_odd_int, ?_⟩
    have hn_cast : ((m + 1 : ℕ) : ℚ) = (2 : ℚ) ^ v2 * (n_odd : ℚ) := by
      exact_mod_cast hn_fac
    have h2_ne : (2 : ℚ) ^ ((m + 1) ^ 2) ≠ 0 := by positivity
    have h2_ne2 : (2 : ℚ) ^ v2 ≠ 0 := by positivity
    have hno_ne : (n_odd : ℚ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hn_cast
      exact hn0 hn_cast
    have ha_eq : a (m + 1) = (1 + (2 * (P : ℚ)) / (Q : ℚ)) /
        (((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ ((m + 1) ^ 2)) := by
      rw [← hmul]
      field_simp [hn0, h2_ne]
    rw [ha_eq, hn_cast, pow_add]
    push_cast
    field_simp [hQ0, h2_ne, h2_ne2, hno_ne]

private lemma two_pow_dvd_den {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n ^ 2 + padicValNat 2 n) ∣ (a n).den ∧
      ¬ 2 ^ (n ^ 2 + padicValNat 2 n + 1) ∣ (a n).den := by
  obtain ⟨u, v, hu_odd, hv_odd, ha⟩ := two_adic_rep n hn
  set E := n ^ 2 + padicValNat 2 n
  have hv0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; exact Int.not_odd_zero hv_odd)
  have hden0 : ((a n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a n).den_nz
  have h2E0 : (2 : ℚ) ^ E ≠ 0 := by positivity
  have hq : ((a n).num : ℚ) / ((a n).den : ℚ) = (u : ℚ) / ((v : ℚ) * (2 : ℚ) ^ E) := by
    rw [Rat.num_div_den, ha]
  have hcross_q : ((a n).num : ℚ) * ((v : ℚ) * (2 : ℚ) ^ E) = (u : ℚ) * ((a n).den : ℚ) := by
    field_simp [hden0, hv0, h2E0] at hq
    linarith
  have hcross : (a n).num * (v * (2 : ℤ) ^ E) = u * ((a n).den : ℤ) := by
    exact_mod_cast hcross_q
  have hu_cop : Nat.Coprime (2 ^ E) u.natAbs := by
    apply Nat.Coprime.pow_left
    have hnot2 : ¬ (2 : ℤ) ∣ u := by
      intro ⟨k, hk⟩
      obtain ⟨t, ht⟩ := hu_odd
      omega
    have hnot2nat : ¬ 2 ∣ u.natAbs := by
      intro h
      exact hnot2 (Int.ofNat_dvd_left.mpr h)
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr hnot2nat
  have hdvd1 : 2 ^ E ∣ (a n).den := by
    have h2E_dvd_int : ((2 ^ E : ℕ) : ℤ) ∣ u * ((a n).den : ℤ) := by
      rw [← hcross]
      refine ⟨(a n).num * v, ?_⟩
      push_cast; ring
    have h2E_dvd_nat : 2 ^ E ∣ u.natAbs * (a n).den := by
      have := Int.natAbs_dvd_natAbs.mpr h2E_dvd_int
      simpa [Int.natAbs_mul] using this
    exact hu_cop.dvd_of_dvd_mul_left h2E_dvd_nat
  refine ⟨hdvd1, ?_⟩
  intro hdvd2
  have h2_dvd_den : 2 ∣ (a n).den := by
    have hE1 : 1 ≤ E := by
      have : 1 ≤ n ^ 2 := by nlinarith
      omega
    exact dvd_trans (dvd_pow_self 2 (by omega : E ≠ 0)) hdvd1
  have h2E1_dvd_lhs : ((2 ^ (E + 1) : ℕ) : ℤ) ∣ (a n).num * v * (2 : ℤ) ^ E := by
    have h1 : ((2 ^ (E + 1) : ℕ) : ℤ) ∣ ((a n).den : ℤ) := Int.ofNat_dvd.mpr hdvd2
    have h2 : ((2 ^ (E + 1) : ℕ) : ℤ) ∣ u * ((a n).den : ℤ) := dvd_mul_of_dvd_right h1 u
    rw [← hcross] at h2
    simpa [mul_assoc] using h2
  have h2_dvd_numv : (2 : ℤ) ∣ (a n).num * v := by
    obtain ⟨k, hk⟩ := h2E1_dvd_lhs
    refine ⟨k, ?_⟩
    have h2E_ne : ((2 : ℤ) ^ E) ≠ 0 := by positivity
    apply mul_right_cancel₀ h2E_ne
    calc
      (a n).num * v * (2 : ℤ) ^ E = ((2 ^ (E + 1) : ℕ) : ℤ) * k := hk
      _ = 2 * k * (2 : ℤ) ^ E := by push_cast; rw [pow_succ]; ring
  have h2_dvd_num_nat : 2 ∣ (a n).num.natAbs := by
    have h2_nat : 2 ∣ (a n).num.natAbs * v.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h2_dvd_numv
      simpa [Int.natAbs_mul] using this
    have hv_not2 : ¬ 2 ∣ v.natAbs := by
      intro h
      have h2v : (2 : ℤ) ∣ v := Int.ofNat_dvd_left.mpr h
      obtain ⟨k, hk⟩ := h2v
      obtain ⟨t, ht⟩ := hv_odd
      omega
    exact (Nat.prime_two.dvd_mul.mp h2_nat).resolve_right hv_not2
  have h2_dvd_one : 2 ∣ 1 := by
    rw [← (a n).reduced]
    exact Nat.dvd_gcd h2_dvd_num_nat h2_dvd_den
  omega

/-! ### Part 3: Odd Primes Do Not Divide `(a n).den` (Dwork's Lemma) -/

private def isPInt (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)

private def pMul (p : ℕ) (q : ℚ) : Prop := isPInt p (q / (p : ℚ))

private lemma isPInt_iff {p : ℕ} (_hp : p.Prime) {q : ℚ} :
    isPInt p q ↔ ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ b ≠ 0 ∧ q = (a : ℚ) / (b : ℚ) := by
  constructor
  · intro h
    exact ⟨q.num, q.den, h, q.den_nz, (Rat.num_div_den q).symm⟩
  · rintro ⟨a, b, hpb, hb0, hq⟩
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb0' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    have h2 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp [hden0, hb0'] at h1
      linarith
    have h3 : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h2
    have h4 : q.den ∣ q.num.natAbs * b := by
      have hd : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by rw [h3]; ring⟩
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
    have h5 : q.den ∣ b := q.reduced.symm.dvd_of_dvd_mul_left h4
    intro hpd
    exact hpb (dvd_trans hpd h5)

private lemma isPInt_int {p : ℕ} (hp : p.Prime) (z : ℤ) : isPInt p (z : ℚ) := by
  rw [isPInt_iff hp]
  exact ⟨z, 1, hp.not_dvd_one, one_ne_zero, by simp⟩

private lemma isPInt_zero {p : ℕ} (hp : p.Prime) : isPInt p 0 := by
  simpa using isPInt_int hp 0

private lemma isPInt_one {p : ℕ} (hp : p.Prime) : isPInt p 1 := by
  simpa using isPInt_int hp 1

private lemma isPInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : isPInt p x) (hy : isPInt p y) : isPInt p (x + y) := by
  rw [isPInt_iff hp] at hx hy ⊢
  obtain ⟨a, b, hpb, hb0, rfl⟩ := hx
  obtain ⟨c, d, hpd, hd0, rfl⟩ := hy
  refine ⟨a * d + c * b, b * d, mt hp.dvd_mul.mp (not_or.mpr ⟨hpb, hpd⟩), mul_ne_zero hb0 hd0, ?_⟩
  have hb0' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hd0' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  push_cast
  field_simp [hb0', hd0']

private lemma isPInt_neg {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : isPInt p x) : isPInt p (-x) := by
  rw [isPInt_iff hp] at hx ⊢
  obtain ⟨a, b, hpb, hb0, rfl⟩ := hx
  exact ⟨-a, b, hpb, hb0, by push_cast; ring⟩

private lemma isPInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : isPInt p x) (hy : isPInt p y) : isPInt p (x - y) := by
  rw [sub_eq_add_neg]
  exact isPInt_add hp hx (isPInt_neg hp hy)

private lemma isPInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : isPInt p x) (hy : isPInt p y) : isPInt p (x * y) := by
  rw [isPInt_iff hp] at hx hy ⊢
  obtain ⟨a, b, hpb, hb0, rfl⟩ := hx
  obtain ⟨c, d, hpd, hd0, rfl⟩ := hy
  refine ⟨a * c, b * d, mt hp.dvd_mul.mp (not_or.mpr ⟨hpb, hpd⟩), mul_ne_zero hb0 hd0, ?_⟩
  push_cast; ring

private lemma isPInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, isPInt p (f i)) : isPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_zero hp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact isPInt_add hp (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma pMul_zero {p : ℕ} (hp : p.Prime) : pMul p 0 := by
  unfold pMul; simp [isPInt_zero hp]

private lemma pMul_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : pMul p x) (hy : pMul p y) : pMul p (x + y) := by
  unfold pMul at hx hy ⊢
  rw [add_div]
  exact isPInt_add hp hx hy

private lemma pMul_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : pMul p x) (hy : pMul p y) : pMul p (x - y) := by
  unfold pMul at hx hy ⊢
  rw [sub_div]
  exact isPInt_sub hp hx hy

private lemma pMul_mul_left {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : isPInt p x) (hy : pMul p y) : pMul p (x * y) := by
  unfold pMul at hy ⊢
  rw [mul_div_assoc]
  exact isPInt_mul hp hx hy

private lemma pMul_mul_right {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : pMul p x) (hy : isPInt p y) : pMul p (x * y) := by
  rw [mul_comm]
  exact pMul_mul_left hp hy hx

private lemma pMul_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pMul p (f i)) : pMul p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pMul_zero hp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact pMul_add hp (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma pMul_of_dvd_mul {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : p ∣ k) {x : ℚ}
    (hx : isPInt p x) : pMul p ((k : ℚ) * x) := by
  obtain ⟨m, rfl⟩ := hk
  unfold pMul
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have : ((p * m : ℕ) : ℚ) * x / (p : ℚ) = (m : ℚ) * x := by
    push_cast; field_simp [hp0]
  rw [this]
  exact isPInt_mul hp (by simpa using isPInt_int hp m) hx

private lemma isPInt_of_pMul_mul {p : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : pMul p ((p : ℚ) * x)) : isPInt p x := by
  unfold pMul at hx
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rwa [mul_div_cancel_left₀ x hp0] at hx

private lemma fermat_pMul {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : isPInt p x) :
    pMul p (x ^ p - x) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isPInt_iff hp] at hx
  obtain ⟨a, b, hpb, hb0, rfl⟩ := hx
  have hmod : ((a ^ p - a * (b : ℤ) ^ (p - 1) : ℤ) : ZMod p) = 0 := by
    push_cast
    have hb_ne : ((b : ZMod p)) ≠ 0 := by
      intro h0
      exact hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
    rw [ZMod.pow_card, ZMod.pow_card_sub_one_eq_one hb_ne, mul_one, sub_self]
  have hdvd : (p : ℤ) ∣ a ^ p - a * (b : ℤ) ^ (p - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  obtain ⟨c, hc⟩ := hdvd
  unfold pMul
  rw [isPInt_iff hp]
  refine ⟨c, b ^ p, mt hp.dvd_of_dvd_pow hpb, pow_ne_zero p hb0, ?_⟩
  have hb0' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hp0' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hc' : (a : ℚ) ^ p - (a : ℚ) * (b : ℚ) ^ (p - 1) = (p : ℚ) * (c : ℚ) := by
    exact_mod_cast hc
  have hbp : (b : ℚ) ^ p = (b : ℚ) * (b : ℚ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by have := hp.one_lt; omega, pow_succ, mul_comm]
  rw [div_pow]
  push_cast
  field_simp [hb0', hp0']
  rw [hbp]
  linear_combination (b : ℚ) * hc'

private lemma series_isPInt_mul {p : ℕ} (hp : p.Prime) {F G : PowerSeries ℚ}
    (hF : ∀ k, isPInt p (coeff k F)) (hG : ∀ k, isPInt p (coeff k G)) (n : ℕ) :
    isPInt p (coeff n (F * G)) := by
  rw [coeff_mul]
  exact isPInt_sum hp _ _ (fun ⟨i, j⟩ _ => isPInt_mul hp (hF i) (hG j))

private lemma series_isPInt_pow {p : ℕ} (hp : p.Prime) {F : PowerSeries ℚ}
    (hF : ∀ k, isPInt p (coeff k F)) (d : ℕ) : ∀ n, isPInt p (coeff n (F ^ d)) := by
  induction d with
  | zero =>
    intro n
    rw [pow_zero, coeff_one]
    split_ifs
    · exact isPInt_one hp
    · exact isPInt_zero hp
  | succ d ih =>
    intro n
    rw [pow_succ]
    exact series_isPInt_mul hp ih hF n

private lemma coeff_pow_eq_zero_of_lt {F : PowerSeries ℚ} {N : ℕ}
    (hF : ∀ k < N, coeff k F = 0) : ∀ d n, n < d * N → coeff n (F ^ d) = 0 := by
  intro d
  induction d with
  | zero =>
    intro n hn
    simp at hn
  | succ d ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases hj : j < N
    · rw [hF j hj, mul_zero]
    · have hi : i < d * N := by
        rw [Nat.succ_mul] at hn
        omega
      rw [ih i hi, zero_mul]

private lemma constantCoeff_logSeries_subst_X_pow {p : ℕ} (hp : p.Prime) :
    constantCoeff (logSeries.subst (X ^ p : PowerSeries ℚ)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_X_pow hp.ne_zero]
  simp [logSeries]

private lemma coeff_H_pMul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    pMul p (coeff m ((p : ℚ) • logSeries - logSeries.subst (X ^ p))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [map_sub, map_smul, coeff_subst_X_pow hp.ne_zero]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  by_cases hm0 : m = 0
  · subst hm0
    simp [logSeries, pMul_zero hp]
  · by_cases hpm : p ∣ m
    · obtain ⟨r, rfl⟩ := hpm
      have hr0 : r ≠ 0 := by rintro rfl; exact hm0 (by simp)
      have hpr0 : p * r ≠ 0 := mul_ne_zero hp.ne_zero hr0
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right r hp.pos]
      rw [logSeries, coeff_mk, coeff_mk]
      simp only [hpr0, hr0, ↓reduceIte]
      set e := padicValNat p r
      have hpe_dvd : p ^ e ∣ r := pow_padicValNat_dvd
      set r_prime := r / p ^ e
      have hr_fac : r = p ^ e * r_prime := (Nat.mul_div_cancel' hpe_dvd).symm
      have hrp0 : r_prime ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hr_fac
        exact hr0 hr_fac
      have hrp_not_dvd : ¬ p ∣ r_prime := by
        intro hd
        have h1 : p ^ (e + 1) ∣ r := by
          rw [pow_succ, hr_fac]
          exact Nat.mul_dvd_mul_left _ hd
        have hle := (padicValNat_dvd_iff_le hr0).mp h1
        omega
      have htot_dvd : Nat.totient (p ^ (e + 1)) ∣ r ^ 2 * (p ^ 2 - 1) := by
        rw [Nat.totient_prime_pow_succ hp]
        have h1 : p ^ e ∣ r ^ 2 := by
          have : p ^ e ∣ r := hpe_dvd
          exact dvd_trans this (dvd_pow_self r (by norm_num : 2 ≠ 0))
        have h2 : p - 1 ∣ p ^ 2 - 1 := by
          refine ⟨p + 1, ?_⟩
          have hp1 : 1 ≤ p := hp.one_lt.le
          zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
          ring
        exact mul_dvd_mul h1 h2
      have hcop : Nat.Coprime 2 (p ^ (e + 1)) := by
        apply Nat.Coprime.pow_right
        exact (hp.coprime_iff_not_dvd.mpr (by
          intro h
          have hle := Nat.le_of_dvd (by norm_num) h
          have hp2' := hp.two_le
          omega)).symm
      have heuler : 2 ^ (r ^ 2 * (p ^ 2 - 1)) ≡ 1 [MOD p ^ (e + 1)] := by
        obtain ⟨k, hk⟩ := htot_dvd
        rw [hk, pow_mul]
        have h1 := Nat.ModEq.pow_totient hcop
        simpa using h1.pow k
      have hdvd_pow : p ^ (e + 1) ∣ 2 ^ (r ^ 2 * (p ^ 2 - 1)) - 1 := by
        have hge : 1 ≤ 2 ^ (r ^ 2 * (p ^ 2 - 1)) := Nat.one_le_pow _ _ (by norm_num)
        exact (Nat.modEq_iff_dvd' hge).mp heuler.symm
      obtain ⟨t, ht⟩ := hdvd_pow
      unfold pMul
      rw [isPInt_iff hp]
      refine ⟨-(t : ℤ), r_prime * 2 ^ ((p * r) ^ 2), ?_, mul_ne_zero hrp0 (by positivity), ?_⟩
      · intro h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact hrp_not_dvd h1
        · have h2' : p ∣ 2 := hp.dvd_of_dvd_pow h2
          have := Nat.le_of_dvd (by norm_num) h2'
          have := hp.two_le
          omega
      · have hp0' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hr0' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
        have hrp0' : (r_prime : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hrp0
        have h2a : (2 : ℚ) ^ ((p * r) ^ 2) ≠ 0 := by positivity
        have h2b : (2 : ℚ) ^ (r ^ 2) ≠ 0 := by positivity
        have hr_cast : (r : ℚ) = (p : ℚ) ^ e * (r_prime : ℚ) := by exact_mod_cast hr_fac
        have ht_cast : (2 : ℚ) ^ (r ^ 2 * (p ^ 2 - 1)) - 1 = (p : ℚ) ^ (e + 1) * (t : ℚ) := by
          have hge : 1 ≤ 2 ^ (r ^ 2 * (p ^ 2 - 1)) := Nat.one_le_pow _ _ (by norm_num)
          have ht' : (2 ^ (r ^ 2 * (p ^ 2 - 1)) : ℕ) = p ^ (e + 1) * t + 1 := by omega
          have ht'' : (2 : ℚ) ^ (r ^ 2 * (p ^ 2 - 1)) = (p : ℚ) ^ (e + 1) * (t : ℚ) + 1 := by
            exact_mod_cast ht'
          linarith
        have hpow_split : (2 : ℚ) ^ ((p * r) ^ 2) =
            (2 : ℚ) ^ (r ^ 2) * (2 : ℚ) ^ (r ^ 2 * (p ^ 2 - 1)) := by
          rw [← pow_add]
          congr 1
          have hp1 : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
          zify [hp1]
          ring
        push_cast
        field_simp [hp0', hr0', hrp0', h2a, h2b]
        rw [hpow_split, hr_cast]
        have : (p : ℚ) ^ (e + 1) = (p : ℚ) ^ e * (p : ℚ) := pow_succ (p : ℚ) e
        linear_combination -(2 : ℚ) ^ (r ^ 2) * (r_prime : ℚ) * ht_cast
    · simp only [hpm, ↓reduceIte, sub_zero]
      rw [logSeries, coeff_mk]
      simp only [hm0, ↓reduceIte]
      unfold pMul
      rw [isPInt_iff hp]
      refine ⟨1, m * 2 ^ (m ^ 2), ?_, mul_ne_zero hm0 (by positivity), ?_⟩
      · intro h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact hpm h1
        · have h2' : p ∣ 2 := hp.dvd_of_dvd_pow h2
          have := Nat.le_of_dvd (by norm_num) h2'
          have := hp.two_le
          omega
      · have hp0' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hm0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        have h2m : (2 : ℚ) ^ (m ^ 2) ≠ 0 := by positivity
        push_cast
        field_simp [hp0', hm0', h2m]

private lemma pPow_div_factorial_pMul {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    pMul p ((p : ℚ) ^ k / (k.factorial : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt : padicValNat p k.factorial < k :=
    padicValNat_factorial_lt_of_ne_zero p (by omega)
  set v := padicValNat p k.factorial
  have hv_dvd : p ^ v ∣ k.factorial := pow_padicValNat_dvd
  set b := k.factorial / p ^ v
  have hfac : k.factorial = p ^ v * b := (Nat.mul_div_cancel' hv_dvd).symm
  have hb_not_dvd : ¬ p ∣ b := by
    intro hd
    have h1 : p ^ (v + 1) ∣ k.factorial := by
      rw [pow_succ, hfac]
      exact Nat.mul_dvd_mul_left _ hd
    have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp h1
    omega
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact Nat.factorial_ne_zero k hfac
  unfold pMul
  rw [isPInt_iff hp]
  refine ⟨(p : ℤ) ^ (k - 1 - v), b, hb_not_dvd, hb0, ?_⟩
  have hp0' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hb0' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hfac_cast : (k.factorial : ℚ) = (p : ℚ) ^ v * (b : ℚ) := by exact_mod_cast hfac
  have hk_split : k = (k - 1 - v) + v + 1 := by omega
  have hpk : (p : ℚ) ^ k = (p : ℚ) ^ (k - 1 - v) * (p : ℚ) ^ v * (p : ℚ) := by
    conv_lhs => rw [hk_split, pow_add, pow_add, pow_one]
  rw [hfac_cast, hpk]
  push_cast
  field_simp [hp0', hb0']

private lemma coeff_Q_pMul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ} (hn : 1 ≤ n) :
    pMul p (coeff n ((PowerSeries.exp ℚ).subst
      ((p : ℚ) • logSeries - logSeries.subst (X ^ p)))) := by
  set H : PowerSeries ℚ := (p : ℚ) • logSeries - logSeries.subst (X ^ p)
  have hH0 : constantCoeff H = 0 := by
    simp [H, constantCoeff_logSeries, constantCoeff_logSeries_subst_X_pow hp]
  have hsH : HasSubst H := HasSubst.of_constantCoeff_zero' hH0
  set H1 : PowerSeries ℚ := (1 / (p : ℚ)) • H
  have hH1_int : ∀ m, isPInt p (coeff m H1) := by
    intro m
    have hm := coeff_H_pMul hp hp2 m
    unfold pMul at hm
    have heq : coeff m H1 = coeff m H / (p : ℚ) := by
      simp only [H1, map_smul, smul_eq_mul, one_div]
      ring
    rw [heq]
    exact hm
  have hH_eq : H = (p : ℚ) • H1 := by
    ext m
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp [H1, hp0]
  rw [coeff_subst' hsH]
  have hfin : finsum (fun d => coeff d (PowerSeries.exp ℚ) • coeff n (H ^ d)) =
      ∑ d ∈ Finset.range (n + 1), coeff d (PowerSeries.exp ℚ) • coeff n (H ^ d) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have hz : coeff n (H ^ d) = 0 := by
      apply coeff_pow_eq_zero_of_lt (N := 1)
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        rwa [coeff_zero_eq_constantCoeff_apply]
      · omega
    exact hd (by simp [hz])
  rw [hfin]
  apply pMul_sum hp
  intro d _
  by_cases hd0 : d = 0
  · subst hd0
    simp only [pow_zero, coeff_one]
    have : n ≠ 0 := by omega
    simp [this, pMul_zero hp]
  · simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
    rw [hH_eq, smul_pow, map_smul, smul_eq_mul]
    have heq : 1 / (d.factorial : ℚ) * ((p : ℚ) ^ d * coeff n (H1 ^ d)) =
        ((p : ℚ) ^ d / (d.factorial : ℚ)) * coeff n (H1 ^ d) := by ring
    rw [heq]
    exact pMul_mul_right hp (pPow_div_factorial_pMul hp (by omega))
      (series_isPInt_pow hp hH1_int d n)

private lemma freshman_dream_add {p : ℕ} (hp : p.Prime) {F G : PowerSeries ℚ}
    (hF : ∀ k, isPInt p (coeff k F)) (hG : ∀ k, isPInt p (coeff k G)) (n : ℕ) :
    pMul p (coeff n ((F + G) ^ p - (F ^ p + G ^ p))) := by
  have hexp : (F + G) ^ p - (F ^ p + G ^ p) =
      ∑ j ∈ Finset.Ioo 0 p, (p.choose j : ℚ) • (F ^ j * G ^ (p - j)) := by
    rw [add_pow]
    have hsplit : Finset.range (p + 1) =
        insert 0 (insert p (Finset.Ioo 0 p)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      have := hp.pos
      omega
    rw [hsplit, Finset.sum_insert (by simp [hp.ne_zero.symm]),
      Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_self, Nat.choose_self]
    have hsum_eq : ∑ x ∈ Finset.Ioo 0 p, F ^ x * G ^ (p - x) * (p.choose x : PowerSeries ℚ) =
        ∑ j ∈ Finset.Ioo 0 p, (p.choose j : ℚ) • (F ^ j * G ^ (p - j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.smul_def, mul_comm]
      congr 1
    rw [hsum_eq]
    ring
  rw [hexp, map_sum]
  apply pMul_sum hp
  intro j hj
  rw [Finset.mem_Ioo] at hj
  rw [map_smul, smul_eq_mul]
  exact pMul_of_dvd_mul hp (Nat.Prime.dvd_choose_self hp hj.1.ne' hj.2)
    (series_isPInt_mul hp (series_isPInt_pow hp hF j) (series_isPInt_pow hp hG (p - j)) n)

private lemma freshman_dream_sum {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, ∀ k, isPInt p (coeff k (f i))) (n : ℕ) :
    pMul p (coeff n ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, (f i) ^ p)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow hp.ne_zero, pMul_zero hp]
  | @insert x s hx ih =>
    have hfx : ∀ k, isPInt p (coeff k (f x)) := hf x (Finset.mem_insert_self x s)
    have hfs : ∀ i ∈ s, ∀ k, isPInt p (coeff k (f i)) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hS : ∀ k, isPInt p (coeff k (∑ i ∈ s, f i)) := by
      intro k
      rw [map_sum]
      exact isPInt_sum hp s _ (fun i hi => hfs i hi k)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have h1 := freshman_dream_add hp hfx hS n
    have h2 := ih hfs
    have heq : coeff n ((f x + ∑ i ∈ s, f i) ^ p - (f x ^ p + ∑ i ∈ s, f i ^ p)) =
        coeff n ((f x + ∑ i ∈ s, f i) ^ p - (f x ^ p + (∑ i ∈ s, f i) ^ p)) +
        coeff n ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) := by
      simp only [map_sub, map_add]; ring
    rw [heq]
    exact pMul_add hp h1 h2

private lemma odd_prime_not_dvd_den {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ n : ℕ, isPInt p (a n) := by
  set H : PowerSeries ℚ := (p : ℚ) • logSeries - logSeries.subst (X ^ p)
  set Q : PowerSeries ℚ := (PowerSeries.exp ℚ).subst H
  have hH0 : constantCoeff H = 0 := by
    simp [H, constantCoeff_logSeries, constantCoeff_logSeries_subst_X_pow hp]
  have hQ0 : constantCoeff Q = 1 := constantCoeff_exp_subst hH0
  have hfunc : expSeries ^ p = Q * expSeries.subst (X ^ p : PowerSeries ℚ) := by
    have h1 : expSeries ^ p = (PowerSeries.exp ℚ).subst ((p : ℚ) • logSeries) :=
      exp_subst_pow constantCoeff_logSeries p
    have h2 : expSeries.subst (X ^ p : PowerSeries ℚ) =
        (PowerSeries.exp ℚ).subst (logSeries.subst (X ^ p : PowerSeries ℚ)) := by
      unfold expSeries
      rw [← subst_comp_subst_apply hasSubst_logSeries (HasSubst.X_pow hp.ne_zero)]
    have h3 : constantCoeff (logSeries.subst (X ^ p : PowerSeries ℚ)) = 0 :=
      constantCoeff_logSeries_subst_X_pow hp
    rw [h1, h2]
    symm
    calc
      Q * (PowerSeries.exp ℚ).subst (logSeries.subst (X ^ p))
        = (PowerSeries.exp ℚ).subst (H + logSeries.subst (X ^ p)) := exp_subst_add hH0 h3
      _ = (PowerSeries.exp ℚ).subst ((p : ℚ) • logSeries) := by
        congr 1; simp [H]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [a_zero]; exact isPInt_one hp
    · have hn1 : 1 ≤ n := by omega
      set G : PowerSeries ℚ := ∑ k ∈ Finset.range n, C (a k) * X ^ k
      set R : PowerSeries ℚ := expSeries - G
      have hG_coeff : ∀ m, coeff m G = if m < n then a m else 0 := by
        intro m
        rw [map_sum]
        by_cases hm : m < n
        · rw [if_pos hm, Finset.sum_eq_single m]
          · simp
          · intro k _ hkm; simp [hkm.symm]
          · intro h; exact absurd (Finset.mem_range.mpr hm) h
        · rw [if_neg hm]
          apply Finset.sum_eq_zero
          intro k hk
          rw [Finset.mem_range] at hk
          have hkm : m ≠ k := by omega
          simp [hkm]
      have hR_lt : ∀ m < n, coeff m R = 0 := by
        intro m hm
        simp [R, hG_coeff m, hm]
      have hR_n : coeff n R = a n := by
        simp [R, hG_coeff n]
      have hG0 : coeff 0 G = 1 := by
        rw [hG_coeff 0, if_pos (by omega), a_zero]
      have hlhs : coeff n (expSeries ^ p) = coeff n (G ^ p) + (p : ℚ) * a n := by
        have hexp : expSeries = G + R := by simp [R]
        rw [hexp, add_pow, map_sum]
        have hsplit : Finset.range (p + 1) =
            insert 0 (insert 1 (Finset.Icc 2 p)) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          have := hp.two_le
          omega
        rw [show (∑ m ∈ Finset.range (p + 1),
              coeff n (G ^ m * R ^ (p - m) * (p.choose m : PowerSeries ℚ))) =
            (∑ j ∈ Finset.range (p + 1),
              coeff n (R ^ j * G ^ (p - j) * (p.choose j : PowerSeries ℚ))) by
          rw [← map_sum, ← map_sum, ← add_pow, ← add_pow, add_comm]]
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hrest : ∑ j ∈ Finset.Icc 2 p,
            coeff n (R ^ j * G ^ (p - j) * (p.choose j : PowerSeries ℚ)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [coeff_mul]
          apply Finset.sum_eq_zero
          rintro ⟨u, v⟩ huv
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
          suffices coeff u (R ^ j * G ^ (p - j)) = 0 by rw [this, zero_mul]
          rw [coeff_mul]
          apply Finset.sum_eq_zero
          rintro ⟨i, k⟩ hik
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hik
          have hi : i < j * n := by
            have : i ≤ n := by omega
            have : 2 * n ≤ j * n := Nat.mul_le_mul_right n hj.1
            omega
          rw [coeff_pow_eq_zero_of_lt hR_lt j i hi, zero_mul]
        rw [hrest, add_zero]
        have hj0 : coeff n (R ^ 0 * G ^ (p - 0) * (p.choose 0 : PowerSeries ℚ)) =
            coeff n (G ^ p) := by simp
        have hj1 : coeff n (R ^ 1 * G ^ (p - 1) * (p.choose 1 : PowerSeries ℚ)) =
            (p : ℚ) * a n := by
          rw [pow_one, Nat.choose_one_right, mul_comm (R * G ^ (p - 1))]
          have hcast : ((p : PowerSeries ℚ) * (R * G ^ (p - 1))) =
              (p : ℚ) • (R * G ^ (p - 1)) := by
            rw [Algebra.smul_def]
            congr 1
          rw [hcast, map_smul, smul_eq_mul, coeff_mul]
          congr 1
          rw [Finset.sum_eq_single (n, 0)]
          · rw [hR_n, coeff_zero_eq_constantCoeff_apply, map_pow,
              ← coeff_zero_eq_constantCoeff_apply, hG0, one_pow, mul_one]
          · rintro ⟨i, k⟩ hik hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hik
            have hi : i < n := by
              by_contra hge
              have : i = n ∧ k = 0 := by omega
              exact hne (Prod.ext this.1 this.2)
            rw [hR_lt i hi, zero_mul]
          · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) h
        rw [hj0, hj1]
      have hrhs : pMul p (coeff n (Q * expSeries.subst (X ^ p)) -
          coeff n (expSeries.subst (X ^ p))) := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i Q * coeff j (expSeries.subst (X ^ p))) n]
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff_apply, hQ0, one_mul, add_sub_cancel_right]
        apply pMul_sum hp
        intro k hk
        rw [Finset.mem_range] at hk
        have hQ_k : pMul p (coeff (k + 1) Q) := coeff_Q_pMul hp hp2 (by omega)
        have hF_rem : isPInt p (coeff (n - (k + 1)) (expSeries.subst (X ^ p))) := by
          rw [coeff_subst_X_pow hp.ne_zero]
          simp only [Algebra.algebraMap_self, RingHom.id_apply]
          split_ifs with hdvd
          · have hlt : (n - (k + 1)) / p < n := by
              have h1 : (n - (k + 1)) / p ≤ n - (k + 1) := Nat.div_le_self _ _
              omega
            exact ih _ hlt
          · exact isPInt_zero hp
        exact pMul_mul_right hp hQ_k hF_rem
      have hG_fint : ∀ k ∈ Finset.range n, ∀ m, isPInt p (coeff m (C (a k) * X ^ k)) := by
        intro k hk m
        rw [Finset.mem_range] at hk
        rw [coeff_C_mul_X_pow]
        split_ifs
        · exact ih k hk
        · exact isPInt_zero hp
      have hfd : pMul p (coeff n (G ^ p) -
          coeff n (∑ k ∈ Finset.range n, (C (a k) * X ^ k) ^ p)) := by
        have := freshman_dream_sum hp (Finset.range n) (fun k => C (a k) * X ^ k) hG_fint n
        simpa [G, map_sub] using this
      have hfermat : pMul p (coeff n (∑ k ∈ Finset.range n, (C (a k) * X ^ k) ^ p) -
          coeff n (expSeries.subst (X ^ p))) := by
        rw [map_sum, coeff_subst_X_pow hp.ne_zero]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        have hterm : ∀ k, coeff n ((C (a k) * X ^ k) ^ p) =
            if n = p * k then (a k) ^ p else 0 := by
          intro k
          rw [mul_pow, ← map_pow, ← pow_mul, mul_comm k p, coeff_C_mul_X_pow]
        simp_rw [hterm]
        by_cases hpn : p ∣ n
        · rw [if_pos hpn]
          set m := n / p
          have hpm : p * m = n := Nat.mul_div_cancel' hpn
          have hm_lt : m < n := by
            have hp2' := hp.two_le
            nlinarith
          rw [Finset.sum_eq_single m]
          · rw [if_pos hpm.symm]
            exact fermat_pMul hp (ih m hm_lt)
          · intro k _ hkm
            have : n ≠ p * k := by
              intro heq
              apply hkm
              exact mul_left_cancel₀ hp.ne_zero (heq.symm.trans hpm.symm)
            rw [if_neg this]
          · intro h; exact absurd (Finset.mem_range.mpr hm_lt) h
        · rw [if_neg hpn, sub_zero]
          rw [Finset.sum_eq_zero]
          · exact pMul_zero hp
          · intro k _
            have : n ≠ p * k := by
              intro heq; exact hpn ⟨k, heq⟩
            rw [if_neg this]
      have hpa : pMul p ((p : ℚ) * a n) := by
        have hfeq : coeff n (expSeries ^ p) = coeff n (Q * expSeries.subst (X ^ p)) :=
          congrArg (coeff n) hfunc
        have heq : (p : ℚ) * a n =
            (coeff n (Q * expSeries.subst (X ^ p)) - coeff n (expSeries.subst (X ^ p))) -
            (coeff n (G ^ p) - coeff n (∑ k ∈ Finset.range n, (C (a k) * X ^ k) ^ p)) -
            (coeff n (∑ k ∈ Finset.range n, (C (a k) * X ^ k) ^ p) -
              coeff n (expSeries.subst (X ^ p))) := by
          linarith
        rw [heq]
        exact pMul_sub hp (pMul_sub hp hrhs hfd) hfermat
      exact isPInt_of_pMul_mul hp hpa

/-! ### Part 4: Combining 2-adic Valuation and Odd-Prime Integrality -/

private lemma nat_eq_two_pow_of_no_odd_prime {d E : ℕ} (hd0 : d ≠ 0)
    (h1 : 2 ^ E ∣ d) (h2 : ¬ 2 ^ (E + 1) ∣ d)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ d) : d = 2 ^ E := by
  obtain ⟨k, hk⟩ := h1
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hd0 hk
  have hk1 : k = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hne
    by_cases hp2 : p = 2
    · subst hp2
      apply h2
      rw [hk, pow_succ]
      exact Nat.mul_dvd_mul_left _ hpk
    · exact hodd p hp hp2 (dvd_trans hpk ⟨2 ^ E, by rw [hk, mul_comm]⟩)
  rw [hk, hk1, mul_one]

theorem main : ∀ n : ℕ, 1 ≤ n →
    (coeff n expSeries).den = 2 ^ (n ^ 2) * A006519 n := by
  intro n hn
  have ⟨h1, h2⟩ := two_pow_dvd_den hn
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ (a n).den :=
    fun p hp hp2 => odd_prime_not_dvd_den hp hp2 n
  have hden := nat_eq_two_pow_of_no_odd_prime (a n).den_nz h1 h2 hodd
  rw [show coeff n expSeries = a n from rfl, hden, pow_add, A006519]

end OMA.P_oeis_a174490

theorem OMA.solution : type_of% @OMA.S_oeis_a174490.main :=
  OMA.P_oeis_a174490.main
