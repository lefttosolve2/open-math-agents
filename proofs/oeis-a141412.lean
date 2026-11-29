import OMAStatements.S_oeis_a141412

/-!
# Proof of A141412

We prove that `T n k = d (n + 1) (k + 1)` for all `k ≤ n`, where `T n k` is the denominator of
`[x^k] P(n, x)` from A129891 and `d n k` is the denominator of `stirlingFirst n k * k! / n!`.

The proof works in `PowerSeries ℚ` with `L = log(1 + X) = ∑_{n ≥ 1} (-1)^(n - 1) / n * X^n`:
1. By strong induction on `n`, `(P n).coeff k = (L ^ (k + 1)).coeff (n + 1)`.
2. Using the formal derivative `(1 + X) * L' = 1`, we obtain the coefficient recurrence
   `(n + 1) * [X^(n + 1)] L^(k + 1) + n * [X^n] L^(k + 1) = (k + 1) * [X^n] L^k`,
   which by induction on `n` yields
   `n! * [X^n] L^k = (-1)^(n - k) * stirlingFirst n k * k!`.
3. Taking denominators eliminates the sign `(-1)^(n - k)` and gives `T n k = d (n + 1) (k + 1)`.
-/

namespace OMA.S_oeis_a141412

open Polynomial

private noncomputable def L : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) / (n : ℚ)

private lemma L_coeff_zero : PowerSeries.coeff 0 L = 0 := by
  simp [L]

private lemma L_coeff_succ (m : ℕ) : PowerSeries.coeff (m + 1) L = u m := by
  simp [L, u]

private lemma L_pow_coeff_zero (k : ℕ) : PowerSeries.coeff 0 (L ^ (k + 1)) = 0 := by
  rw [pow_succ, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, L_coeff_zero, mul_zero]

private lemma P_coeff_eq_L_pow :
    ∀ n k : ℕ, (P n).coeff k = PowerSeries.coeff (n + 1) (L ^ (k + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero =>
      cases k with
      | zero =>
        simp [P, L_coeff_succ, u]
      | succ k =>
        have hP : (P 0).coeff (k + 1) = 0 := by simp [P, Polynomial.coeff_one]
        rw [hP, pow_succ, PowerSeries.coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (L ^ (k + 1)) * PowerSeries.coeff j L)]
        simp [Finset.sum_range_succ, L_coeff_zero, L_pow_coeff_zero]
    | succ n =>
      cases k with
      | zero =>
        simp [P, L_coeff_succ]
      | succ k =>
        have hLHS :
            (P (n + 1)).coeff (k + 1) =
              ∑ i ∈ Finset.range (n + 1),
                PowerSeries.coeff (i + 1) L *
                  PowerSeries.coeff (n - i + 1) (L ^ (k + 1)) := by
          rw [P, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, finsetSum_coeff]
          rw [Fin.sum_univ_eq_sum_range (fun i => (C (u i) * P (n - i)).coeff k) (n + 1)]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [coeff_C_mul, L_coeff_succ, ih (n - i) (by omega) k]
        rw [hLHS, pow_succ' L (k + 1), PowerSeries.coeff_mul]
        symm
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i L * PowerSeries.coeff j (L ^ (k + 1)))]
        rw [Finset.sum_range_succ', L_coeff_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ]
        have hlast : n + 2 - (n + 1 + 1) = 0 := by omega
        rw [hlast, L_pow_coeff_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hidx : n + 1 + 1 - (i + 1) = n - i + 1 := by omega
        rw [hidx]

private noncomputable def derivPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

private lemma derivPS_coeff (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (derivPS f) = ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f := by
  simp [derivPS]

private lemma derivPS_mul (f g : PowerSeries ℚ) :
    derivPS (f * g) = derivPS f * g + f * derivPS g := by
  ext n
  rw [derivPS_coeff, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (derivPS f) * PowerSeries.coeff j g)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j (derivPS g))]
  rw [Finset.mul_sum]
  have hsplit :
      ∑ i ∈ Finset.range (n + 2),
        ((n + 1 : ℕ) : ℚ) * (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) =
      (∑ i ∈ Finset.range (n + 2),
        (i : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) +
      (∑ i ∈ Finset.range (n + 2),
        PowerSeries.coeff i f * (((n + 1 - i : ℕ) : ℚ) * PowerSeries.coeff (n + 1 - i) g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hsum : (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : i ≤ n + 1)
    rw [← hsum]
    ring
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [derivPS_coeff]
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [derivPS_coeff]
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub]

private lemma derivPS_L_pow (k : ℕ) :
    derivPS (L ^ (k + 1)) = PowerSeries.C ((k + 1 : ℕ) : ℚ) * L ^ k * derivPS L := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, derivPS_mul, ih]
    have hC : PowerSeries.C ((k + 1 + 1 : ℕ) : ℚ) = PowerSeries.C ((k + 1 : ℕ) : ℚ) + 1 := by
      rw [← map_one PowerSeries.C, ← map_add]
      congr 1
      push_cast
      ring
    rw [hC, pow_succ]
    ring

private lemma one_add_X_mul_derivPS_coeff (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((1 + PowerSeries.X) * derivPS f) =
      ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f + (n : ℚ) * PowerSeries.coeff n f := by
  rw [add_mul, one_mul, map_add, derivPS_coeff]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, derivPS_coeff]

private lemma one_add_X_mul_derivPS_L : (1 + PowerSeries.X) * derivPS L = 1 := by
  ext n
  rw [one_add_X_mul_derivPS_coeff]
  cases n with
  | zero =>
    simp [L_coeff_succ, u]
  | succ n =>
    rw [L_coeff_succ, L_coeff_succ, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, u]
    push_cast
    have h1 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    rw [pow_succ]
    ring

private lemma L_pow_coeff_rec (n k : ℕ) :
    ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) (L ^ (k + 1)) +
      (n : ℚ) * PowerSeries.coeff n (L ^ (k + 1)) =
      ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff n (L ^ k) := by
  have h : (1 + PowerSeries.X) * derivPS (L ^ (k + 1)) =
      PowerSeries.C ((k + 1 : ℕ) : ℚ) * L ^ k := by
    rw [derivPS_L_pow]
    calc
      (1 + PowerSeries.X) * (PowerSeries.C ((k + 1 : ℕ) : ℚ) * L ^ k * derivPS L)
          = PowerSeries.C ((k + 1 : ℕ) : ℚ) * L ^ k * ((1 + PowerSeries.X) * derivPS L) := by
            ring
      _ = PowerSeries.C ((k + 1 : ℕ) : ℚ) * L ^ k := by
            rw [one_add_X_mul_derivPS_L, mul_one]
  have hn := congr_arg (PowerSeries.coeff n) h
  rw [one_add_X_mul_derivPS_coeff, PowerSeries.coeff_C_mul] at hn
  exact hn

private lemma factorial_mul_L_pow_coeff :
    ∀ n k : ℕ,
      (n.factorial : ℚ) * PowerSeries.coeff n (L ^ k) =
        (-1 : ℚ) ^ (n - k) * (Nat.stirlingFirst n k : ℚ) * (k.factorial : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      simp
    | succ k =>
      simp [L_pow_coeff_zero]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      simp [PowerSeries.coeff_one]
    | succ k =>
      have hrec := L_pow_coeff_rec n k
      have hmul :
          ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) (L ^ (k + 1)) =
            ((k + 1 : ℕ) : ℚ) * ((n.factorial : ℚ) * PowerSeries.coeff n (L ^ k)) -
              (n : ℚ) * ((n.factorial : ℚ) * PowerSeries.coeff n (L ^ (k + 1))) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        linear_combination (n.factorial : ℚ) * hrec
      rw [hmul, ih k, ih (k + 1)]
      rw [Nat.stirlingFirst_succ_succ]
      push_cast
      by_cases hle : k + 1 ≤ n
      · have hpow : (-1 : ℚ) ^ (n - k) = -(-1 : ℚ) ^ (n - (k + 1)) := by
          have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this, pow_succ]
          ring
        rw [Nat.factorial_succ]
        push_cast
        rw [hpow]
        ring
      · have hzero : Nat.stirlingFirst n (k + 1) = 0 :=
          Nat.stirlingFirst_eq_zero_of_lt (by omega)
        rw [hzero, Nat.factorial_succ]
        push_cast
        ring

private lemma neg_one_pow_mul_den (m : ℕ) (q : ℚ) : ((-1 : ℚ) ^ m * q).den = q.den := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, neg_one_mul, mul_neg, Rat.neg_den, ih]

end OMA.S_oeis_a141412

theorem OMA.solution : type_of% @OMA.S_oeis_a141412.main := by
  intro n k hkn
  unfold OMA.S_oeis_a141412.T OMA.S_oeis_a141412.d
  rw [OMA.S_oeis_a141412.P_coeff_eq_L_pow]
  have h := OMA.S_oeis_a141412.factorial_mul_L_pow_coeff (n + 1) (k + 1)
  have hfac : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  have hcoeff :
      PowerSeries.coeff (n + 1) (OMA.S_oeis_a141412.L ^ (k + 1)) =
        (-1 : ℚ) ^ (n - k) *
          ((Nat.stirlingFirst (n + 1) (k + 1) : ℚ) * ((k + 1).factorial : ℚ) /
            ((n + 1).factorial : ℚ)) := by
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h
    field_simp [hfac] at h ⊢
    linarith
  rw [hcoeff, OMA.S_oeis_a141412.neg_one_pow_mul_den]
