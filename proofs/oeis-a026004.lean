import OMAStatements.S_oeis_a026004

/-!
# Proof of OEIS A026004 (Dale's generating function conjecture)

We prove that for every real `x` with `0 < x < 4 / 27`,
`∑' n, (a n : ℝ) * x ^ n = G x`, where `a n = C(3n+1, n) - C(3n+1, n-1)` (with `a 0 = 1`)
and `G x` is Dale's trigonometric closed form.

The proof has three parts:
1. Trigonometric simplification: writing `α = arcsin (3 * √3 * √x / 2)`, `θ = α / 3`,
   `s = sin θ`, and `y = 3 / (3 - 4 * s ^ 2)`, we show `1 < y < 3 / 2`, `y = 1 + x * y ^ 3`,
   and `G x = y ^ 2 * (2 - y) / (3 - 2 * y)`.
2. Formal power series identities: letting `T : PowerSeries ℝ` satisfy `T = 1 + X * T ^ 3`,
   we derive the 2nd-order linear ODEs for `T` and `T ^ 2` to identify their coefficients
   with `c n = C(3n, n) / (2n + 1)` and `d n = C(3n + 1, n) / (n + 1)`, and deduce
   `(3 - 2 * T) * A = T ^ 2 * (2 - T)` for `A = ∑ (a n : ℝ) X ^ n`.
3. Analytic evaluation on `(0, 4 / 27)`: using `c n ≤ (27 / 4) ^ n` and `d n ≤ (27 / 4) ^ n`,
   we evaluate the power series identities via Cauchy products, show `Y = ∑' n, c n * x ^ n`
   satisfies `1 < Y < 3 / 2` by the intermediate value theorem, deduce `Y = y`, and conclude
   `HasSum (fun n => (a n : ℝ) * x ^ n) (G x)`.
-/

namespace OMA.S_oeis_a026004

open scoped BigOperators
open PowerSeries

section Combinatorial

private noncomputable def c (n : ℕ) : ℝ :=
  (Nat.choose (3 * n) n : ℝ) / (2 * n + 1)

private noncomputable def d (n : ℕ) : ℝ :=
  (Nat.choose (3 * n + 1) n : ℝ) / (n + 1)

private lemma c_zero : c 0 = 1 := by
  simp [c]

private lemma d_zero : d 0 = 1 := by
  simp [d]

private lemma c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c
  positivity

private lemma d_nonneg (n : ℕ) : 0 ≤ d n := by
  unfold d
  positivity

private lemma choose_3n_succ_nat (n : ℕ) :
    Nat.choose (3 * (n + 1)) (n + 1) * (n + 1) * (2 * n + 2) * (2 * n + 1) =
      Nat.choose (3 * n) n * (3 * n + 3) * (3 * n + 2) * (3 * n + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 3 * (n + 1) by omega)
  have heq1 : 3 * n - n = 2 * n := by omega
  have heq2 : 3 * (n + 1) - (n + 1) = 2 * n + 2 := by omega
  rw [heq1] at h1
  rw [heq2] at h2
  have hfac3 : (3 * (n + 1)).factorial =
      (3 * n + 3) * (3 * n + 2) * (3 * n + 1) * (3 * n).factorial := by
    have : 3 * (n + 1) = 3 * n + 3 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac2 : (2 * n + 2).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  rw [hfac3, hfac2, hfac1, ← h1] at h2
  have hpos : 0 < n.factorial * (2 * n).factorial :=
    Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos (2 * n))
  have h3 :
      (Nat.choose (3 * (n + 1)) (n + 1) * (n + 1) * (2 * n + 2) * (2 * n + 1)) *
          (n.factorial * (2 * n).factorial) =
        (Nat.choose (3 * n) n * (3 * n + 3) * (3 * n + 2) * (3 * n + 1)) *
          (n.factorial * (2 * n).factorial) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hpos h3

private lemma c_succ_rec (n : ℕ) :
    2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) * c (n + 1) =
      3 * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 1) * c n := by
  have hnat :
      (Nat.choose (3 * (n + 1)) (n + 1) : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2) *
          (2 * (n : ℝ) + 1) =
        (Nat.choose (3 * n) n : ℝ) * (3 * (n : ℝ) + 3) * (3 * (n : ℝ) + 2) *
          (3 * (n : ℝ) + 1) := by
    exact_mod_cast choose_3n_succ_nat n
  unfold c
  push_cast
  have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
  have h3 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h1, h2]
  nlinarith

private lemma choose_3n1_succ_nat (n : ℕ) :
    Nat.choose (3 * (n + 1) + 1) (n + 1) * (n + 1) * (2 * n + 3) * (2 * n + 2) =
      Nat.choose (3 * n + 1) n * (3 * n + 4) * (3 * n + 3) * (3 * n + 2) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n + 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 3 * (n + 1) + 1 by omega)
  have heq1 : 3 * n + 1 - n = 2 * n + 1 := by omega
  have heq2 : 3 * (n + 1) + 1 - (n + 1) = 2 * n + 3 := by omega
  rw [heq1] at h1
  rw [heq2] at h2
  have hfac3 : (3 * (n + 1) + 1).factorial =
      (3 * n + 4) * (3 * n + 3) * (3 * n + 2) * (3 * n + 1).factorial := by
    have : 3 * (n + 1) + 1 = 3 * n + 4 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac2 : (2 * n + 3).factorial = (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  rw [hfac3, hfac2, hfac1, ← h1] at h2
  have hpos : 0 < n.factorial * (2 * n + 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos (2 * n + 1))
  have h3 :
      (Nat.choose (3 * (n + 1) + 1) (n + 1) * (n + 1) * (2 * n + 3) * (2 * n + 2)) *
          (n.factorial * (2 * n + 1).factorial) =
        (Nat.choose (3 * n + 1) n * (3 * n + 4) * (3 * n + 3) * (3 * n + 2)) *
          (n.factorial * (2 * n + 1).factorial) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hpos h3

private lemma d_succ_rec (n : ℕ) :
    2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * d (n + 1) =
      3 * (3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 2) * d n := by
  have hnat :
      (Nat.choose (3 * (n + 1) + 1) (n + 1) : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) *
          (2 * (n : ℝ) + 2) =
        (Nat.choose (3 * n + 1) n : ℝ) * (3 * (n : ℝ) + 4) * (3 * (n : ℝ) + 3) *
          (3 * (n : ℝ) + 2) := by
    exact_mod_cast choose_3n1_succ_nat n
  unfold d
  push_cast
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp [h1, h2]
  nlinarith

private lemma a_eq_d (n : ℕ) :
    (a n : ℝ) = d n + (n : ℝ) / 2 * d n := by
  cases n with
  | zero =>
    simp [a, d]
  | succ m =>
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * (m + 1) + 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * (m + 1) + 1 by omega)
    have heq1 : 3 * (m + 1) + 1 - m = 2 * m + 4 := by omega
    have heq2 : 3 * (m + 1) + 1 - (m + 1) = 2 * m + 3 := by omega
    rw [heq1] at h1
    rw [heq2] at h2
    have hfac2 : (2 * m + 4).factorial = (2 * m + 4) * (2 * m + 3).factorial :=
      Nat.factorial_succ (2 * m + 3)
    have hfac1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    rw [hfac2] at h1
    rw [hfac1] at h2
    have hpos : 0 < m.factorial * (2 * m + 3).factorial :=
      Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (2 * m + 3))
    have hrel_nat :
        Nat.choose (3 * (m + 1) + 1) m * (2 * m + 4) =
          Nat.choose (3 * (m + 1) + 1) (m + 1) * (m + 1) := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      have : Nat.choose (3 * (m + 1) + 1) m * m.factorial * ((2 * m + 4) * (2 * m + 3).factorial) =
          Nat.choose (3 * (m + 1) + 1) (m + 1) * ((m + 1) * m.factorial) * (2 * m + 3).factorial :=
        h1.trans h2.symm
      linarith
    have hrel :
        (Nat.choose (3 * (m + 1) + 1) m : ℝ) * (2 * (m : ℝ) + 4) =
          (Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast hrel_nat
    unfold a d
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Int.cast_sub, Int.cast_natCast]
    push_cast
    have hm : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [hm]
    linarith

private lemma c_le_pow (n : ℕ) : c n ≤ (27 / 4 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [c_zero]
  | succ k ih =>
    have hrec := c_succ_rec k
    have hden : 0 < 2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by positivity
    have hck : 0 ≤ c k := c_nonneg k
    have hratio :
        3 * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) ≤
          (27 / 4 : ℝ) * (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by
      nlinarith
    have hstep :
        2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * c (k + 1) ≤
          2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * ((27 / 4 : ℝ) * (27 / 4 : ℝ) ^ k) := by
      rw [hrec]
      calc
        3 * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * c k
            ≤ ((27 / 4 : ℝ) * (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3))) * c k := by
              exact mul_le_mul_of_nonneg_right hratio hck
        _ ≤ ((27 / 4 : ℝ) * (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3))) * (27 / 4 : ℝ) ^ k := by
              exact mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * ((27 / 4 : ℝ) * (27 / 4 : ℝ) ^ k) := by
              ring
    have hle := le_of_mul_le_mul_left hstep hden
    simpa [pow_succ'] using hle

private lemma d_le_pow (n : ℕ) : d n ≤ (27 / 4 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [d_zero]
  | succ k ih =>
    have hrec := d_succ_rec k
    have hden : 0 < 2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) := by positivity
    have hdk : 0 ≤ d k := d_nonneg k
    have hratio :
        3 * (3 * (k : ℝ) + 4) * (3 * (k : ℝ) + 2) ≤
          (27 / 4 : ℝ) * (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) := by
      nlinarith
    have hstep :
        2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * d (k + 1) ≤
          2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ((27 / 4 : ℝ) * (27 / 4 : ℝ) ^ k) := by
      rw [hrec]
      calc
        3 * (3 * (k : ℝ) + 4) * (3 * (k : ℝ) + 2) * d k
            ≤ ((27 / 4 : ℝ) * (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) * d k := by
              exact mul_le_mul_of_nonneg_right hratio hdk
        _ ≤ ((27 / 4 : ℝ) * (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) * (27 / 4 : ℝ) ^ k := by
              exact mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ((27 / 4 : ℝ) * (27 / 4 : ℝ) ^ k) := by
              ring
    have hle := le_of_mul_le_mul_left hstep hden
    simpa [pow_succ'] using hle

private lemma a_nonneg (n : ℕ) : 0 ≤ (a n : ℝ) := by
  rw [a_eq_d]
  have := d_nonneg n
  positivity

private lemma a_le_pow (n : ℕ) : (a n : ℝ) ≤ ((n : ℝ) + 2) * (27 / 4 : ℝ) ^ n := by
  rw [a_eq_d]
  have hd := d_le_pow n
  have hd0 := d_nonneg n
  nlinarith

end Combinatorial

section FormalPowerSeries

private noncomputable def psDeriv (f : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ((n : ℝ) + 1) * PowerSeries.coeff (n + 1) f

private lemma coeff_psDeriv (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (psDeriv f) = ((n : ℝ) + 1) * PowerSeries.coeff (n + 1) f := by
  simp [psDeriv]

private lemma psDeriv_add (f g : PowerSeries ℝ) :
    psDeriv (f + g) = psDeriv f + psDeriv g := by
  ext n
  simp [coeff_psDeriv, map_add, mul_add]

private lemma psDeriv_sub (f g : PowerSeries ℝ) :
    psDeriv (f - g) = psDeriv f - psDeriv g := by
  ext n
  simp [coeff_psDeriv, map_sub, mul_sub]

private lemma psDeriv_C (r : ℝ) : psDeriv (PowerSeries.C r) = 0 := by
  ext n
  simp [coeff_psDeriv]

private lemma psDeriv_one : psDeriv 1 = 0 := by
  simpa using psDeriv_C 1

private lemma psDeriv_X : psDeriv (PowerSeries.X : PowerSeries ℝ) = 1 := by
  ext n
  cases n with
  | zero =>
    simp [coeff_psDeriv, PowerSeries.coeff_X, PowerSeries.coeff_one]
  | succ k =>
    simp [coeff_psDeriv, PowerSeries.coeff_X, PowerSeries.coeff_one]

private lemma psDeriv_mul (f g : PowerSeries ℝ) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  ext n
  rw [map_add, coeff_psDeriv, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hsplit :
      ((n : ℝ) + 1) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g =
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
            (p.1 : ℝ) * PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) +
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
            PowerSeries.coeff p.1 f * ((p.2 : ℝ) * PowerSeries.coeff p.2 g)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hsumR : (p.1 : ℝ) + (p.2 : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hsum
    rw [← hsumR]
    ring
  rw [hsplit]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_psDeriv]
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp [coeff_psDeriv]

private lemma psDeriv_smul (r : ℝ) (f : PowerSeries ℝ) :
    psDeriv (PowerSeries.C r * f) = PowerSeries.C r * psDeriv f := by
  rw [psDeriv_mul, psDeriv_C, zero_mul, zero_add]

private lemma psDeriv_pow_two (f : PowerSeries ℝ) :
    psDeriv (f ^ 2) = PowerSeries.C 2 * f * psDeriv f := by
  rw [pow_two, psDeriv_mul, map_ofNat]
  ring

private lemma psDeriv_pow_three (f : PowerSeries ℝ) :
    psDeriv (f ^ 3) = PowerSeries.C 3 * f ^ 2 * psDeriv f := by
  rw [show f ^ 3 = f * f ^ 2 by ring, psDeriv_mul, psDeriv_pow_two, map_ofNat, map_ofNat]
  ring

private noncomputable def tCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    (Finset.HasAntidiagonal.antidiagonal n).attach.sum fun ⟨⟨i, jk⟩, h1⟩ =>
      have _hi : i < n + 1 :=
        Nat.lt_succ_of_le (Finset.HasAntidiagonal.mem_antidiagonal.mp h1 ▸ Nat.le_add_right i jk)
      have hjk : jk ≤ n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp h1 ▸ Nat.le_add_left jk i
      tCoeff i * (Finset.HasAntidiagonal.antidiagonal jk).attach.sum fun ⟨⟨j, k⟩, h2⟩ =>
        have _hj : j < n + 1 :=
          Nat.lt_succ_of_le
            ((Finset.HasAntidiagonal.mem_antidiagonal.mp h2 ▸ Nat.le_add_right j k).trans hjk)
        have _hk : k < n + 1 :=
          Nat.lt_succ_of_le
            ((Finset.HasAntidiagonal.mem_antidiagonal.mp h2 ▸ Nat.le_add_left k j).trans hjk)
        tCoeff j * tCoeff k

private noncomputable def T_ps : PowerSeries ℝ :=
  PowerSeries.mk tCoeff

private lemma T_ps_eq : T_ps = 1 + PowerSeries.X * T_ps ^ 3 := by
  ext n
  cases n with
  | zero =>
    simp [T_ps, tCoeff]
  | succ k =>
    rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
      PowerSeries.coeff_succ_X_mul]
    rw [show T_ps ^ 3 = T_ps * (T_ps * T_ps) by ring]
    rw [PowerSeries.coeff_mul]
    simp only [T_ps, PowerSeries.coeff_mk]
    rw [tCoeff, ← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal k)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨⟨i, jk⟩, h1⟩
    dsimp only
    rw [PowerSeries.coeff_mul]
    congr 1
    have hinner :
        (Finset.HasAntidiagonal.antidiagonal jk).attach.sum
            (fun q => tCoeff q.1.1 * tCoeff q.1.2) =
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jk,
            PowerSeries.coeff q.1 (PowerSeries.mk tCoeff) *
              PowerSeries.coeff q.2 (PowerSeries.mk tCoeff) := by
      simpa using Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal jk)
        (fun q : ℕ × ℕ => tCoeff q.1 * tCoeff q.2)
    exact hinner

private lemma coeff_zero_T_ps : PowerSeries.coeff 0 T_ps = 1 := by
  simp [T_ps, tCoeff]

private lemma T_ps_deriv_eq : (3 - 2 * T_ps) * psDeriv T_ps = T_ps ^ 4 := by
  have h1 : psDeriv T_ps = T_ps ^ 3 + 3 * PowerSeries.X * T_ps ^ 2 * psDeriv T_ps := by
    have h := congrArg psDeriv T_ps_eq
    rw [psDeriv_add, psDeriv_one, zero_add, psDeriv_mul, psDeriv_X, one_mul, psDeriv_pow_three,
      map_ofNat] at h
    linear_combination h
  have hXT : PowerSeries.X * T_ps ^ 3 = T_ps - 1 := by
    linear_combination -T_ps_eq
  calc
    (3 - 2 * T_ps) * psDeriv T_ps
        = T_ps * psDeriv T_ps - 3 * (T_ps - 1) * psDeriv T_ps := by ring
    _ = T_ps * psDeriv T_ps - 3 * (PowerSeries.X * T_ps ^ 3) * psDeriv T_ps := by rw [hXT]
    _ = T_ps * (psDeriv T_ps - 3 * PowerSeries.X * T_ps ^ 2 * psDeriv T_ps) := by ring
    _ = T_ps * T_ps ^ 3 := by
          have : psDeriv T_ps - 3 * PowerSeries.X * T_ps ^ 2 * psDeriv T_ps = T_ps ^ 3 := by
            linear_combination h1
          rw [this]
    _ = T_ps ^ 4 := by ring

private lemma T_ps_deriv2_eq :
    (3 - 2 * T_ps) ^ 3 * psDeriv (psDeriv T_ps) = 6 * T_ps ^ 7 * (2 - T_ps) := by
  have h0 := T_ps_deriv_eq
  have hd := congrArg psDeriv h0
  rw [psDeriv_mul, psDeriv_sub,
    show (3 : PowerSeries ℝ) = PowerSeries.C 3 by exact (map_ofNat PowerSeries.C 3).symm,
    psDeriv_C, zero_sub,
    show (2 : PowerSeries ℝ) * T_ps = PowerSeries.C 2 * T_ps by rw [map_ofNat],
    psDeriv_smul, map_ofNat, map_ofNat] at hd
  have hpow4 : psDeriv (T_ps ^ 4) = 4 * T_ps ^ 3 * psDeriv T_ps := by
    rw [show T_ps ^ 4 = T_ps * T_ps ^ 3 by ring, psDeriv_mul, psDeriv_pow_three, map_ofNat]
    ring
  rw [hpow4] at hd
  have hstep1 :
      (3 - 2 * T_ps) * psDeriv (psDeriv T_ps) =
        4 * T_ps ^ 3 * psDeriv T_ps + 2 * (psDeriv T_ps) ^ 2 := by
    linear_combination hd
  calc
    (3 - 2 * T_ps) ^ 3 * psDeriv (psDeriv T_ps)
        = (3 - 2 * T_ps) ^ 2 * ((3 - 2 * T_ps) * psDeriv (psDeriv T_ps)) := by ring
    _ = (3 - 2 * T_ps) ^ 2 * (4 * T_ps ^ 3 * psDeriv T_ps + 2 * (psDeriv T_ps) ^ 2) := by
          rw [hstep1]
    _ = 4 * T_ps ^ 3 * (3 - 2 * T_ps) * ((3 - 2 * T_ps) * psDeriv T_ps) +
          2 * ((3 - 2 * T_ps) * psDeriv T_ps) ^ 2 := by ring
    _ = 4 * T_ps ^ 3 * (3 - 2 * T_ps) * T_ps ^ 4 + 2 * (T_ps ^ 4) ^ 2 := by rw [h0]
    _ = 6 * T_ps ^ 7 * (2 - T_ps) := by ring

private lemma T_ps_ode :
    PowerSeries.X * (4 - 27 * PowerSeries.X) * psDeriv (psDeriv T_ps) +
      (6 - 54 * PowerSeries.X) * psDeriv T_ps - 6 * T_ps = 0 := by
  have hXT : PowerSeries.X * T_ps ^ 3 = T_ps - 1 := by linear_combination -T_ps_eq
  have h1 := T_ps_deriv_eq
  have h2 := T_ps_deriv2_eq
  have hfac : T_ps ^ 3 * (4 - 27 * PowerSeries.X) = (3 - 2 * T_ps) ^ 2 * (T_ps + 3) := by
    calc
      T_ps ^ 3 * (4 - 27 * PowerSeries.X)
          = 4 * T_ps ^ 3 - 27 * (PowerSeries.X * T_ps ^ 3) := by ring
      _ = 4 * T_ps ^ 3 - 27 * (T_ps - 1) := by rw [hXT]
      _ = (3 - 2 * T_ps) ^ 2 * (T_ps + 3) := by ring
  have hmul :
      (T_ps ^ 6 * (3 - 2 * T_ps)) *
        (PowerSeries.X * (4 - 27 * PowerSeries.X) * psDeriv (psDeriv T_ps) +
          (6 - 54 * PowerSeries.X) * psDeriv T_ps - 6 * T_ps) = 0 := by
    calc
      (T_ps ^ 6 * (3 - 2 * T_ps)) *
          (PowerSeries.X * (4 - 27 * PowerSeries.X) * psDeriv (psDeriv T_ps) +
            (6 - 54 * PowerSeries.X) * psDeriv T_ps - 6 * T_ps)
          = (PowerSeries.X * T_ps ^ 3) * (T_ps ^ 3 * (4 - 27 * PowerSeries.X)) *
              ((3 - 2 * T_ps) * psDeriv (psDeriv T_ps)) +
            T_ps ^ 3 * (6 * T_ps ^ 3 - 54 * (PowerSeries.X * T_ps ^ 3)) *
              ((3 - 2 * T_ps) * psDeriv T_ps) -
            6 * T_ps ^ 7 * (3 - 2 * T_ps) := by ring
      _ = (T_ps - 1) * ((3 - 2 * T_ps) ^ 2 * (T_ps + 3)) *
              ((3 - 2 * T_ps) * psDeriv (psDeriv T_ps)) +
            T_ps ^ 3 * (6 * T_ps ^ 3 - 54 * (T_ps - 1)) * T_ps ^ 4 -
            6 * T_ps ^ 7 * (3 - 2 * T_ps) := by rw [hXT, hfac, h1]
      _ = (T_ps - 1) * (T_ps + 3) * ((3 - 2 * T_ps) ^ 3 * psDeriv (psDeriv T_ps)) +
            T_ps ^ 3 * (6 * T_ps ^ 3 - 54 * (T_ps - 1)) * T_ps ^ 4 -
            6 * T_ps ^ 7 * (3 - 2 * T_ps) := by ring
      _ = (T_ps - 1) * (T_ps + 3) * (6 * T_ps ^ 7 * (2 - T_ps)) +
            T_ps ^ 3 * (6 * T_ps ^ 3 - 54 * (T_ps - 1)) * T_ps ^ 4 -
            6 * T_ps ^ 7 * (3 - 2 * T_ps) := by rw [h2]
      _ = 0 := by ring
  have hnz : T_ps ^ 6 * (3 - 2 * T_ps) ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    have hT0 : PowerSeries.constantCoeff T_ps = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      exact coeff_zero_T_ps
    simp [map_mul, map_pow, map_sub, map_ofNat, hT0] at hc
    norm_num at hc
  exact (mul_eq_zero.mp hmul).resolve_left hnz

private lemma coeff_X_mul_eq (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * f) =
      if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k => simp [PowerSeries.coeff_succ_X_mul]

private lemma coeff_X_sq_mul_eq (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * f) =
      if n < 2 then 0 else PowerSeries.coeff (n - 2) f := by
  rw [pow_two, mul_assoc]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    cases k with
    | zero => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    | succ m => simp [PowerSeries.coeff_succ_X_mul]

private lemma coeff_T_ps_eq_c (n : ℕ) : PowerSeries.coeff n T_ps = c n := by
  induction n with
  | zero =>
    rw [coeff_zero_T_ps, c_zero]
  | succ k ih =>
    have hode := congrArg (PowerSeries.coeff k) T_ps_ode
    have hrewrite :
        PowerSeries.X * (4 - 27 * PowerSeries.X) * psDeriv (psDeriv T_ps) +
          (6 - 54 * PowerSeries.X) * psDeriv T_ps - 6 * T_ps =
        PowerSeries.C 4 * (PowerSeries.X * psDeriv (psDeriv T_ps)) -
          PowerSeries.C 27 * (PowerSeries.X ^ 2 * psDeriv (psDeriv T_ps)) +
          PowerSeries.C 6 * psDeriv T_ps -
          PowerSeries.C 54 * (PowerSeries.X * psDeriv T_ps) -
          PowerSeries.C 6 * T_ps := by
      simp only [map_ofNat]
      ring
    rw [hrewrite] at hode
    simp only [map_sub, map_add, map_zero, PowerSeries.coeff_C_mul] at hode
    have hrec_T :
        2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * PowerSeries.coeff (k + 1) T_ps =
          3 * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * PowerSeries.coeff k T_ps := by
      cases k with
      | zero =>
        simp [coeff_X_mul_eq, coeff_X_sq_mul_eq, coeff_psDeriv] at hode
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        simp only [zero_add, Nat.cast_zero]
        linarith
      | succ m =>
        cases m with
        | zero =>
          simp [coeff_X_sq_mul_eq, coeff_psDeriv] at hode
          push_cast
          linarith
        | succ j =>
          simp [coeff_X_sq_mul_eq, coeff_psDeriv] at hode
          push_cast at hode ⊢
          linarith
    rw [ih] at hrec_T
    have hrec_c := c_succ_rec k
    have hpos : (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos (hrec_T.trans hrec_c.symm)

private lemma T_ps_sq_ode :
    PowerSeries.X ^ 2 * (4 - 27 * PowerSeries.X) * psDeriv (psDeriv (T_ps ^ 2)) +
      PowerSeries.X * (10 - 81 * PowerSeries.X) * psDeriv (T_ps ^ 2) +
      (2 - 24 * PowerSeries.X) * T_ps ^ 2 - 2 = 0 := by
  have hXT : PowerSeries.X * T_ps ^ 3 = T_ps - 1 := by linear_combination -T_ps_eq
  have h1 := T_ps_deriv_eq
  have h2 := T_ps_deriv2_eq
  have hfac : T_ps ^ 3 * (4 - 27 * PowerSeries.X) = (3 - 2 * T_ps) ^ 2 * (T_ps + 3) := by
    calc
      T_ps ^ 3 * (4 - 27 * PowerSeries.X)
          = 4 * T_ps ^ 3 - 27 * (PowerSeries.X * T_ps ^ 3) := by ring
      _ = 4 * T_ps ^ 3 - 27 * (T_ps - 1) := by rw [hXT]
      _ = (3 - 2 * T_ps) ^ 2 * (T_ps + 3) := by ring
  have hU1 : (3 - 2 * T_ps) * psDeriv (T_ps ^ 2) = 2 * T_ps ^ 5 := by
    rw [psDeriv_pow_two, map_ofNat]
    calc
      (3 - 2 * T_ps) * (2 * T_ps * psDeriv T_ps)
          = 2 * T_ps * ((3 - 2 * T_ps) * psDeriv T_ps) := by ring
      _ = 2 * T_ps * T_ps ^ 4 := by rw [h1]
      _ = 2 * T_ps ^ 5 := by ring
  have hU2 : (3 - 2 * T_ps) ^ 3 * psDeriv (psDeriv (T_ps ^ 2)) = T_ps ^ 8 * (30 - 16 * T_ps) := by
    rw [psDeriv_pow_two,
      show PowerSeries.C (2 : ℝ) * T_ps * psDeriv T_ps =
        PowerSeries.C (2 : ℝ) * (T_ps * psDeriv T_ps) by ring,
      psDeriv_smul, psDeriv_mul, map_ofNat]
    calc
      (3 - 2 * T_ps) ^ 3 * (2 * (psDeriv T_ps * psDeriv T_ps + T_ps * psDeriv (psDeriv T_ps)))
          = 2 * (3 - 2 * T_ps) * ((3 - 2 * T_ps) * psDeriv T_ps) ^ 2 +
            2 * T_ps * ((3 - 2 * T_ps) ^ 3 * psDeriv (psDeriv T_ps)) := by ring
      _ = 2 * (3 - 2 * T_ps) * (T_ps ^ 4) ^ 2 + 2 * T_ps * (6 * T_ps ^ 7 * (2 - T_ps)) := by
            rw [h1, h2]
      _ = T_ps ^ 8 * (30 - 16 * T_ps) := by ring
  have hmul :
      (T_ps ^ 9 * (3 - 2 * T_ps)) *
        (PowerSeries.X ^ 2 * (4 - 27 * PowerSeries.X) * psDeriv (psDeriv (T_ps ^ 2)) +
          PowerSeries.X * (10 - 81 * PowerSeries.X) * psDeriv (T_ps ^ 2) +
          (2 - 24 * PowerSeries.X) * T_ps ^ 2 - 2) = 0 := by
    calc
      (T_ps ^ 9 * (3 - 2 * T_ps)) *
          (PowerSeries.X ^ 2 * (4 - 27 * PowerSeries.X) * psDeriv (psDeriv (T_ps ^ 2)) +
            PowerSeries.X * (10 - 81 * PowerSeries.X) * psDeriv (T_ps ^ 2) +
            (2 - 24 * PowerSeries.X) * T_ps ^ 2 - 2)
          = (PowerSeries.X * T_ps ^ 3) ^ 2 * (T_ps ^ 3 * (4 - 27 * PowerSeries.X)) *
              ((3 - 2 * T_ps) * psDeriv (psDeriv (T_ps ^ 2))) +
            T_ps ^ 3 * (PowerSeries.X * T_ps ^ 3) *
              (10 * T_ps ^ 3 - 81 * (PowerSeries.X * T_ps ^ 3)) *
              ((3 - 2 * T_ps) * psDeriv (T_ps ^ 2)) +
            T_ps ^ 8 * (3 - 2 * T_ps) *
              (2 * T_ps ^ 3 - 24 * (PowerSeries.X * T_ps ^ 3) - 2 * T_ps) := by ring
      _ = (T_ps - 1) ^ 2 * ((3 - 2 * T_ps) ^ 2 * (T_ps + 3)) *
              ((3 - 2 * T_ps) * psDeriv (psDeriv (T_ps ^ 2))) +
            T_ps ^ 3 * (T_ps - 1) * (10 * T_ps ^ 3 - 81 * (T_ps - 1)) * (2 * T_ps ^ 5) +
            T_ps ^ 8 * (3 - 2 * T_ps) * (2 * T_ps ^ 3 - 24 * (T_ps - 1) - 2 * T_ps) := by
              rw [hXT, hfac, hU1]
      _ = (T_ps - 1) ^ 2 * (T_ps + 3) * ((3 - 2 * T_ps) ^ 3 * psDeriv (psDeriv (T_ps ^ 2))) +
            T_ps ^ 3 * (T_ps - 1) * (10 * T_ps ^ 3 - 81 * (T_ps - 1)) * (2 * T_ps ^ 5) +
            T_ps ^ 8 * (3 - 2 * T_ps) * (2 * T_ps ^ 3 - 24 * (T_ps - 1) - 2 * T_ps) := by ring
      _ = (T_ps - 1) ^ 2 * (T_ps + 3) * (T_ps ^ 8 * (30 - 16 * T_ps)) +
            T_ps ^ 3 * (T_ps - 1) * (10 * T_ps ^ 3 - 81 * (T_ps - 1)) * (2 * T_ps ^ 5) +
            T_ps ^ 8 * (3 - 2 * T_ps) * (2 * T_ps ^ 3 - 24 * (T_ps - 1) - 2 * T_ps) := by
              rw [hU2]
      _ = 0 := by ring
  have hnz : T_ps ^ 9 * (3 - 2 * T_ps) ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    have hT0 : PowerSeries.constantCoeff T_ps = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      exact coeff_zero_T_ps
    simp [map_mul, map_pow, map_sub, map_ofNat, hT0] at hc
    norm_num at hc
  exact (mul_eq_zero.mp hmul).resolve_left hnz

private lemma coeff_X_cube_mul_eq (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 3 * f) =
      if n < 3 then 0 else PowerSeries.coeff (n - 3) f := by
  rw [show (PowerSeries.X : PowerSeries ℝ) ^ 3 * f = PowerSeries.X * (PowerSeries.X ^ 2 * f) by ring]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_X_sq_mul_eq]
    by_cases hk : k < 2
    · have hk3 : k + 1 < 3 := by omega
      simp [hk, hk3]
    · have hk3 : ¬ k + 1 < 3 := by omega
      have hsub : k + 1 - 3 = k - 2 := by omega
      simp [hk, hk3, hsub]

private lemma coeff_T_ps_sq_eq_d (n : ℕ) : PowerSeries.coeff n (T_ps ^ 2) = d n := by
  induction n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_T_ps, d_zero]
    norm_num
  | succ k ih =>
    have hode := congrArg (PowerSeries.coeff (k + 1)) T_ps_sq_ode
    have hrewrite :
        PowerSeries.X ^ 2 * (4 - 27 * PowerSeries.X) * psDeriv (psDeriv (T_ps ^ 2)) +
          PowerSeries.X * (10 - 81 * PowerSeries.X) * psDeriv (T_ps ^ 2) +
          (2 - 24 * PowerSeries.X) * T_ps ^ 2 - 2 =
        PowerSeries.C 4 * (PowerSeries.X ^ 2 * psDeriv (psDeriv (T_ps ^ 2))) -
          PowerSeries.C 27 * (PowerSeries.X ^ 3 * psDeriv (psDeriv (T_ps ^ 2))) +
          PowerSeries.C 10 * (PowerSeries.X * psDeriv (T_ps ^ 2)) -
          PowerSeries.C 81 * (PowerSeries.X ^ 2 * psDeriv (T_ps ^ 2)) +
          PowerSeries.C 2 * T_ps ^ 2 -
          PowerSeries.C 24 * (PowerSeries.X * T_ps ^ 2) -
          PowerSeries.C 2 := by
      simp only [map_ofNat]
      ring
    rw [hrewrite] at hode
    simp only [map_sub, map_add, map_zero, PowerSeries.coeff_C_mul] at hode
    have hC2 : PowerSeries.coeff (k + 1) (PowerSeries.C (2 : ℝ)) = 0 := by
      simp
    rw [hC2] at hode
    have hrec_U :
        2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * PowerSeries.coeff (k + 1) (T_ps ^ 2) =
          3 * (3 * (k : ℝ) + 4) * (3 * (k : ℝ) + 2) * PowerSeries.coeff k (T_ps ^ 2) := by
      cases k with
      | zero =>
        simp [coeff_X_sq_mul_eq, coeff_X_cube_mul_eq, coeff_psDeriv] at hode
        have h0 : PowerSeries.coeff 0 (T_ps ^ 2) = PowerSeries.constantCoeff T_ps ^ 2 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
        rw [h0]
        simp only [zero_add, Nat.cast_zero]
        linarith
      | succ m =>
        cases m with
        | zero =>
          simp [coeff_X_sq_mul_eq, coeff_X_cube_mul_eq, coeff_psDeriv] at hode
          push_cast
          linarith
        | succ j =>
          have hlt3 : ¬ j + 1 + 1 + 1 < 3 := by omega
          simp [coeff_X_sq_mul_eq, coeff_X_cube_mul_eq, coeff_psDeriv, hlt3] at hode
          push_cast at hode ⊢
          linarith
    rw [ih] at hrec_U
    have hrec_d := d_succ_rec k
    have hpos : (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos (hrec_U.trans hrec_d.symm)

private noncomputable def A_ps : PowerSeries ℝ :=
  PowerSeries.mk fun n => (a n : ℝ)

private lemma A_ps_eq :
    A_ps = T_ps ^ 2 + PowerSeries.C (1 / 2 : ℝ) * (PowerSeries.X * psDeriv (T_ps ^ 2)) := by
  ext n
  simp only [A_ps, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul, coeff_X_mul_eq,
    coeff_T_ps_sq_eq_d, a_eq_d]
  cases n with
  | zero =>
    simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_psDeriv, coeff_T_ps_sq_eq_d]
    push_cast
    ring

private lemma A_ps_alg_eq : (3 - 2 * T_ps) * A_ps = T_ps ^ 2 * (2 - T_ps) := by
  have hXT : PowerSeries.X * T_ps ^ 3 = T_ps - 1 := by linear_combination -T_ps_eq
  have hU1 : (3 - 2 * T_ps) * psDeriv (T_ps ^ 2) = 2 * T_ps ^ 5 := by
    rw [psDeriv_pow_two, map_ofNat]
    calc
      (3 - 2 * T_ps) * (2 * T_ps * psDeriv T_ps)
          = 2 * T_ps * ((3 - 2 * T_ps) * psDeriv T_ps) := by ring
      _ = 2 * T_ps * T_ps ^ 4 := by rw [T_ps_deriv_eq]
      _ = 2 * T_ps ^ 5 := by ring
  rw [A_ps_eq]
  have hhalf : (PowerSeries.C (1 / 2 : ℝ) : PowerSeries ℝ) * 2 = 1 := by
    rw [show (2 : PowerSeries ℝ) = PowerSeries.C (2 : ℝ) by
      exact (map_ofNat PowerSeries.C 2).symm, ← map_mul]
    norm_num
  calc
    (3 - 2 * T_ps) * (T_ps ^ 2 + PowerSeries.C (1 / 2 : ℝ) * (PowerSeries.X * psDeriv (T_ps ^ 2)))
        = (3 - 2 * T_ps) * T_ps ^ 2 +
          PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X * ((3 - 2 * T_ps) * psDeriv (T_ps ^ 2)) := by
            ring
    _ = (3 - 2 * T_ps) * T_ps ^ 2 +
          PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X * (2 * T_ps ^ 5) := by rw [hU1]
    _ = (3 - 2 * T_ps) * T_ps ^ 2 +
          (PowerSeries.C (1 / 2 : ℝ) * 2) * (PowerSeries.X * T_ps ^ 3) * T_ps ^ 2 := by ring
    _ = (3 - 2 * T_ps) * T_ps ^ 2 + 1 * (T_ps - 1) * T_ps ^ 2 := by rw [hhalf, hXT]
    _ = T_ps ^ 2 * (2 - T_ps) := by ring

end FormalPowerSeries

section Trigonometric

private lemma trig_rat_eq {s c q : ℝ} (hs : s ≠ 0) (hc : c ≠ 0) (hq : q ≠ 0)
    (hd1 : 3 - 4 * s ^ 2 ≠ 0) (hd2 : 1 - 4 * s ^ 2 ≠ 0) :
    (2 / (3 * q) * (s * (3 - 4 * s ^ 2)) * (2 * s * c) /
        (2 / q * (c * (1 - 4 * s ^ 2))) + 2 * s ^ 2) /
      (3 * (4 / 27 * s ^ 2 * (3 - 4 * s ^ 2) ^ 2)) =
    (3 / (3 - 4 * s ^ 2)) ^ 2 * (2 - 3 / (3 - 4 * s ^ 2)) /
      (3 - 2 * (3 / (3 - 4 * s ^ 2))) := by
  have h32 : 3 - 2 * (3 / (3 - 4 * s ^ 2)) = 3 * (1 - 4 * s ^ 2) / (3 - 4 * s ^ 2) := by
    field_simp
    ring
  have hfrac :
      2 / (3 * q) * (s * (3 - 4 * s ^ 2)) * (2 * s * c) /
        (2 / q * (c * (1 - 4 * s ^ 2))) =
      2 / 3 * s ^ 2 * (3 - 4 * s ^ 2) / (1 - 4 * s ^ 2) := by
    field_simp
  have hdenA : 3 * (4 / 27 * s ^ 2 * (3 - 4 * s ^ 2) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)) (pow_ne_zero 2 hd1))
  have hdenB : (1 - 4 * s ^ 2) * (3 - 4 * s ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero hd2 (pow_ne_zero 2 hd1)
  have hnum :
      2 / 3 * s ^ 2 * (3 - 4 * s ^ 2) / (1 - 4 * s ^ 2) + 2 * s ^ 2 =
      4 * s ^ 2 * (3 - 8 * s ^ 2) / (3 * (1 - 4 * s ^ 2)) := by
    rw [div_add' _ _ _ hd2, div_eq_div_iff hd2 (mul_ne_zero (by norm_num) hd2)]
    ring
  have hLHS :
      (2 / (3 * q) * (s * (3 - 4 * s ^ 2)) * (2 * s * c) /
          (2 / q * (c * (1 - 4 * s ^ 2))) + 2 * s ^ 2) /
        (3 * (4 / 27 * s ^ 2 * (3 - 4 * s ^ 2) ^ 2)) =
      3 * (3 - 8 * s ^ 2) / ((1 - 4 * s ^ 2) * (3 - 4 * s ^ 2) ^ 2) := by
    rw [hfrac, hnum, div_eq_div_iff hdenA hdenB, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero (by norm_num) hd2)]
    ring
  have hRHS :
      (3 / (3 - 4 * s ^ 2)) ^ 2 * (2 - 3 / (3 - 4 * s ^ 2)) /
        (3 - 2 * (3 / (3 - 4 * s ^ 2))) =
      3 * (3 - 8 * s ^ 2) / ((1 - 4 * s ^ 2) * (3 - 4 * s ^ 2) ^ 2) := by
    rw [h32]
    field_simp
    ring
  exact hLHS.trans hRHS.symm

private lemma G_trig_form {x : ℝ} (hx0 : 0 < x) (hx1 : x < 4 / 27) :
    ∃ y : ℝ, 1 < y ∧ y < 3 / 2 ∧ y = 1 + x * y ^ 3 ∧ G x = y ^ 2 * (2 - y) / (3 - 2 * y) := by
  set u : ℝ := 3 * Real.sqrt 3 * Real.sqrt x / 2
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hu_pos : 0 < u := by
    dsimp [u]
    positivity
  have hu_sq : u ^ 2 = 27 * x / 4 := by
    dsimp [u]
    calc
      (3 * Real.sqrt 3 * Real.sqrt x / 2) ^ 2
          = 9 * Real.sqrt 3 ^ 2 * Real.sqrt x ^ 2 / 4 := by ring
      _ = 9 * 3 * x / 4 := by rw [hsq3, hsqx]
      _ = 27 * x / 4 := by ring
  have hu_lt_one : u < 1 := by
    have : u ^ 2 < 1 ^ 2 := by linarith
    nlinarith
  set α : ℝ := Real.arcsin u
  have hα_pos : 0 < α := Real.arcsin_pos.mpr hu_pos
  have hα_lt : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hu_lt_one
  set θ : ℝ := α / 3
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    linarith
  have hθ_lt : θ < Real.pi / 6 := by
    dsimp [θ]
    linarith
  set s : ℝ := Real.sin θ
  have hs_pos : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hs_lt : s < 1 / 2 := by
    have hmono := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ θ)
      (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2) hθ_lt
    simpa [s, Real.sin_pi_div_six] using hmono
  have hcosθ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin3θ : Real.sin (3 * θ) = u := by
    have h3θ : 3 * θ = α := by ring
    rw [h3θ]
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hu_eq_s : u = s * (3 - 4 * s ^ 2) := by
    have h := Real.sin_three_mul θ
    rw [hsin3θ] at h
    dsimp [s]
    linarith
  have hx_eq_s : x = 4 / 27 * s ^ 2 * (3 - 4 * s ^ 2) ^ 2 := by
    have : 27 * x / 4 = (s * (3 - 4 * s ^ 2)) ^ 2 := by rw [← hu_eq_s, hu_sq]
    linarith
  have hsqrtx_eq : Real.sqrt x = 2 / (3 * Real.sqrt 3) * (s * (3 - 4 * s ^ 2)) := by
    have hne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
    have : 3 * Real.sqrt 3 * Real.sqrt x / 2 = s * (3 - 4 * s ^ 2) := hu_eq_s
    field_simp [hne]
    linarith
  have harccos : Real.arccos (1 - 27 * x / 2) = 2 * α := by
    have hcos2α : Real.cos (2 * α) = 1 - 27 * x / 2 := by
      rw [Real.cos_two_mul', Real.sin_arcsin (by linarith) (by linarith)]
      have : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq α]
      rw [this, Real.sin_arcsin (by linarith) (by linarith)]
      linarith [hu_sq]
    rw [← hcos2α]
    exact Real.arccos_cos (by linarith) (by linarith)
  have hcos_part : 1 - Real.cos (1 / 3 * Real.arccos (1 - 27 * x / 2)) = 2 * s ^ 2 := by
    rw [harccos]
    have harg : 1 / 3 * (2 * α) = 2 * θ := by ring
    rw [harg, Real.cos_two_mul']
    have : Real.cos θ ^ 2 = 1 - s ^ 2 := by
      dsimp [s]
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [this]
    ring
  have hsin_part : Real.sin (2 / 3 * α) = 2 * s * Real.cos θ := by
    have harg : 2 / 3 * α = 2 * θ := by ring
    rw [harg, Real.sin_two_mul]
  have hcos3θ_pos : 0 < Real.cos (3 * θ) := by
    have h3θ : 3 * θ = α := by ring
    rw [h3θ]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hcos3θ_eq : Real.cos (3 * θ) = Real.cos θ * (1 - 4 * s ^ 2) := by
    rw [Real.cos_three_mul]
    have hcsq : Real.cos θ ^ 2 = 1 - s ^ 2 := by
      dsimp [s]
      linarith [Real.sin_sq_add_cos_sq θ]
    calc
      4 * Real.cos θ ^ 3 - 3 * Real.cos θ
          = Real.cos θ * (4 * Real.cos θ ^ 2 - 3) := by ring
      _ = Real.cos θ * (4 * (1 - s ^ 2) - 3) := by rw [hcsq]
      _ = Real.cos θ * (1 - 4 * s ^ 2) := by ring
  have hsqrt_denom :
      Real.sqrt (4 / 3 - 9 * x) = 2 / Real.sqrt 3 * (Real.cos θ * (1 - 4 * s ^ 2)) := by
    have h1 : 4 / 3 - 9 * x = (2 / Real.sqrt 3 * Real.cos (3 * θ)) ^ 2 := by
      have hsc : Real.cos (3 * θ) ^ 2 = 1 - u ^ 2 := by
        rw [← hsin3θ]
        linarith [Real.sin_sq_add_cos_sq (3 * θ)]
      calc
        4 / 3 - 9 * x = 4 / 3 * (1 - 27 * x / 4) := by ring
        _ = 4 / 3 * (1 - u ^ 2) := by rw [hu_sq]
        _ = 4 / Real.sqrt 3 ^ 2 * Real.cos (3 * θ) ^ 2 := by rw [hsq3, hsc]
        _ = (2 / Real.sqrt 3 * Real.cos (3 * θ)) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity), hcos3θ_eq]
  set y : ℝ := 3 / (3 - 4 * s ^ 2)
  have hden1 : 0 < 3 - 4 * s ^ 2 := by nlinarith
  have hden2 : 0 < 1 - 4 * s ^ 2 := by nlinarith
  have hy1 : 1 < y := by
    dsimp [y]
    rw [one_lt_div hden1]
    nlinarith
  have hy2 : y < 3 / 2 := by
    dsimp [y]
    rw [div_lt_div_iff₀ hden1 (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hy_eq : y = 1 + x * y ^ 3 := by
    dsimp [y]
    rw [hx_eq_s]
    field_simp [hden1.ne']
    ring
  have hG_eq : G x = y ^ 2 * (2 - y) / (3 - 2 * y) := by
    unfold G
    change ((Real.sqrt x * Real.sin (2 / 3 * α)) / Real.sqrt (4 / 3 - 9 * x) -
      Real.cos (1 / 3 * Real.arccos (1 - 27 * x / 2)) + 1) / (3 * x) =
      y ^ 2 * (2 - y) / (3 - 2 * y)
    have hsub :
        (Real.sqrt x * Real.sin (2 / 3 * α)) / Real.sqrt (4 / 3 - 9 * x) -
          Real.cos (1 / 3 * Real.arccos (1 - 27 * x / 2)) + 1 =
        (Real.sqrt x * Real.sin (2 / 3 * α)) / Real.sqrt (4 / 3 - 9 * x) +
          (1 - Real.cos (1 / 3 * Real.arccos (1 - 27 * x / 2))) := by ring
    rw [hsub, hcos_part, hsin_part, hsqrt_denom, hsqrtx_eq, hx_eq_s]
    dsimp [y]
    exact trig_rat_eq hs_pos.ne' hcosθ_pos.ne' hsqrt3_pos.ne' hden1.ne' hden2.ne'
  exact ⟨y, hy1, hy2, hy_eq, hG_eq⟩

end Trigonometric

section Analytic

private lemma summable_norm_c_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 4 / 27) :
    Summable fun n : ℕ => ‖c n * t ^ n‖ := by
  have hr0 : 0 ≤ (27 / 4 : ℝ) * t := by positivity
  have hr1 : (27 / 4 : ℝ) * t < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one hr0 hr1)
  rw [Real.norm_of_nonneg (mul_nonneg (c_nonneg n) (pow_nonneg ht0 n)), mul_pow]
  exact mul_le_mul_of_nonneg_right (c_le_pow n) (pow_nonneg ht0 n)

private lemma summable_norm_a_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 4 / 27) :
    Summable fun n : ℕ => ‖(a n : ℝ) * t ^ n‖ := by
  have hr0 : 0 ≤ (27 / 4 : ℝ) * t := by positivity
  have hr1 : (27 / 4 : ℝ) * t < 1 := by linarith
  have h1 : Summable fun n : ℕ => (n : ℝ) * ((27 / 4 : ℝ) * t) ^ n := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(27 / 4 : ℝ) * t‖ < 1 by rwa [Real.norm_of_nonneg hr0])
    simpa using this
  have h2 : Summable fun n : ℕ => 2 * ((27 / 4 : ℝ) * t) ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (h1.add h2)
  rw [Real.norm_of_nonneg (mul_nonneg (a_nonneg n) (pow_nonneg ht0 n))]
  calc
    (a n : ℝ) * t ^ n ≤ (((n : ℝ) + 2) * (27 / 4 : ℝ) ^ n) * t ^ n :=
      mul_le_mul_of_nonneg_right (a_le_pow n) (pow_nonneg ht0 n)
    _ = (n : ℝ) * ((27 / 4 : ℝ) * t) ^ n + 2 * ((27 / 4 : ℝ) * t) ^ n := by
      rw [mul_pow]
      ring

private noncomputable def evalPS (F : PowerSeries ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, PowerSeries.coeff n F * x ^ n

private def NormSummablePS (F : PowerSeries ℝ) (x : ℝ) : Prop :=
  Summable fun n : ℕ => ‖PowerSeries.coeff n F * x ^ n‖

private lemma normSummablePS_add {F G : PowerSeries ℝ} {x : ℝ}
    (hF : NormSummablePS F x) (hG : NormSummablePS G x) :
    NormSummablePS (F + G) x := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hF.add hG)
  rw [map_add, add_mul]
  exact norm_add_le _ _

private lemma normSummablePS_sub {F G : PowerSeries ℝ} {x : ℝ}
    (hF : NormSummablePS F x) (hG : NormSummablePS G x) :
    NormSummablePS (F - G) x := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hF.add hG)
  rw [map_sub, sub_mul]
  exact norm_sub_le _ _

private lemma normSummablePS_C (r x : ℝ) : NormSummablePS (PowerSeries.C r) x := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  have hn0 : n ≠ 0 := by simpa using hn
  simp [PowerSeries.coeff_C, hn0]

private lemma normSummablePS_X (x : ℝ) : NormSummablePS PowerSeries.X x := by
  refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
  have hn1 : n ≠ 1 := by simpa using hn
  simp [PowerSeries.coeff_X, hn1]

private lemma evalPS_C (r x : ℝ) : evalPS (PowerSeries.C r) x = r := by
  unfold evalPS
  rw [tsum_eq_single 0]
  · simp [PowerSeries.coeff_C]
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

private lemma evalPS_one (x : ℝ) : evalPS 1 x = 1 := by
  simpa using evalPS_C 1 x

private lemma evalPS_X (x : ℝ) : evalPS PowerSeries.X x = x := by
  unfold evalPS
  rw [tsum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro n hn
    simp [PowerSeries.coeff_X, hn]

private lemma evalPS_add {F G : PowerSeries ℝ} {x : ℝ}
    (hF : NormSummablePS F x) (hG : NormSummablePS G x) :
    evalPS (F + G) x = evalPS F x + evalPS G x := by
  unfold evalPS
  simp_rw [map_add, add_mul]
  exact hF.of_norm.tsum_add hG.of_norm

private lemma evalPS_sub {F G : PowerSeries ℝ} {x : ℝ}
    (hF : NormSummablePS F x) (hG : NormSummablePS G x) :
    evalPS (F - G) x = evalPS F x - evalPS G x := by
  unfold evalPS
  simp_rw [map_sub, sub_mul]
  exact hF.of_norm.tsum_sub hG.of_norm

private lemma normSummablePS_mul {F G : PowerSeries ℝ} {x : ℝ}
    (hF : NormSummablePS F x) (hG : NormSummablePS G x) :
    NormSummablePS (F * G) x := by
  have hprod := summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG
  refine hprod.congr fun n => ?_
  congr 1
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hsum, pow_add]
  ring

private lemma evalPS_mul {F G : PowerSeries ℝ} {x : ℝ}
    (hF : NormSummablePS F x) (hG : NormSummablePS G x) :
    evalPS (F * G) x = evalPS F x * evalPS G x := by
  unfold evalPS
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hsum, pow_add]
  ring

private lemma evalPS_T_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 4 / 27) :
    evalPS T_ps t = 1 + t * (evalPS T_ps t) ^ 3 := by
  have hT : NormSummablePS T_ps t := by
    simpa [NormSummablePS, coeff_T_ps_eq_c] using summable_norm_c_mul_pow ht0 ht1
  have hT2 : NormSummablePS (T_ps * T_ps) t := normSummablePS_mul hT hT
  have hT3 : NormSummablePS (T_ps ^ 3) t := by
    rw [show T_ps ^ 3 = T_ps * (T_ps * T_ps) by ring]
    exact normSummablePS_mul hT hT2
  have hXT3 : NormSummablePS (PowerSeries.X * T_ps ^ 3) t :=
    normSummablePS_mul (normSummablePS_X t) hT3
  have h1 : NormSummablePS 1 t := by simpa using normSummablePS_C 1 t
  calc
    evalPS T_ps t = evalPS (1 + PowerSeries.X * T_ps ^ 3) t := by rw [← T_ps_eq]
    _ = evalPS 1 t + evalPS (PowerSeries.X * T_ps ^ 3) t := evalPS_add h1 hXT3
    _ = 1 + evalPS PowerSeries.X t * evalPS (T_ps ^ 3) t := by
          rw [evalPS_one, evalPS_mul (normSummablePS_X t) hT3]
    _ = 1 + t * (evalPS T_ps t * (evalPS T_ps t * evalPS T_ps t)) := by
          rw [evalPS_X, show T_ps ^ 3 = T_ps * (T_ps * T_ps) by ring,
            evalPS_mul hT hT2, evalPS_mul hT hT]
    _ = 1 + t * (evalPS T_ps t) ^ 3 := by ring

private lemma evalPS_T_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 4 / 27) :
    evalPS T_ps x < 3 / 2 := by
  by_contra hge
  push Not at hge
  have hcont : ContinuousOn (fun t : ℝ => evalPS T_ps t) (Set.Icc 0 x) := by
    have hr0 : 0 ≤ (27 / 4 : ℝ) * x := by positivity
    have hr1 : (27 / 4 : ℝ) * x < 1 := by linarith
    have hM : Summable fun n : ℕ => ((27 / 4 : ℝ) * x) ^ n :=
      summable_geometric_of_lt_one hr0 hr1
    refine continuousOn_tsum (u := fun n : ℕ => ((27 / 4 : ℝ) * x) ^ n) ?_ hM ?_
    · intro n
      exact (continuous_const.mul (continuous_pow n)).continuousOn
    · intro n t ht
      rw [coeff_T_ps_eq_c, Real.norm_of_nonneg (mul_nonneg (c_nonneg n) (pow_nonneg ht.1 n)),
        mul_pow]
      exact mul_le_mul (c_le_pow n) (pow_le_pow_left₀ ht.1 ht.2 n) (pow_nonneg ht.1 n)
        (by positivity)
  have h0 : evalPS T_ps 0 = 1 := by
    unfold evalPS
    rw [tsum_eq_single 0]
    · simp [coeff_zero_T_ps]
    · intro n hn
      simp [zero_pow hn]
  have hmem : (3 / 2 : ℝ) ∈ Set.Icc (evalPS T_ps 0) (evalPS T_ps x) := by
    rw [h0]
    exact ⟨by norm_num, hge⟩
  obtain ⟨t, ht, ht_val⟩ := intermediate_value_Icc hx0.le hcont hmem
  dsimp only at ht_val
  have ht1 : t < 4 / 27 := lt_of_le_of_lt ht.2 hx1
  have heq := evalPS_T_eq ht.1 ht1
  rw [ht_val] at heq
  linarith

private lemma evalPS_T_gt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 4 / 27) :
    1 < evalPS T_ps x := by
  have hT : Summable fun n : ℕ => c n * x ^ n :=
    (summable_norm_c_mul_pow hx0.le hx1).of_norm
  have hsum_eq : evalPS T_ps x = ∑' n : ℕ, c n * x ^ n := by
    unfold evalPS
    simp_rw [coeff_T_ps_eq_c]
  rw [hsum_eq]
  have hfin : ∑ n ∈ Finset.range 2, c n * x ^ n ≤ ∑' n : ℕ, c n * x ^ n :=
    hT.sum_le_tsum (Finset.range 2) (fun n _ => mul_nonneg (c_nonneg n) (pow_nonneg hx0.le n))
  have hc1 : c 1 = 1 := by norm_num [c]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one, c_zero, hc1] at hfin
  linarith

private lemma evalPS_A_rel {x : ℝ} (hx0 : 0 < x) (hx1 : x < 4 / 27) :
    (3 - 2 * evalPS T_ps x) * evalPS A_ps x = (evalPS T_ps x) ^ 2 * (2 - evalPS T_ps x) := by
  have hT : NormSummablePS T_ps x := by
    simpa [NormSummablePS, coeff_T_ps_eq_c] using summable_norm_c_mul_pow hx0.le hx1
  have hA : NormSummablePS A_ps x := by
    simpa [NormSummablePS, A_ps] using summable_norm_a_mul_pow hx0.le hx1
  have h3 : NormSummablePS (PowerSeries.C (3 : ℝ)) x := normSummablePS_C 3 x
  have h2 : NormSummablePS (PowerSeries.C (2 : ℝ)) x := normSummablePS_C 2 x
  have h2T : NormSummablePS (PowerSeries.C (2 : ℝ) * T_ps) x := normSummablePS_mul h2 hT
  have h3_2T : NormSummablePS (3 - 2 * T_ps) x := by
    have h := normSummablePS_sub h3 h2T
    simpa only [map_ofNat] using h
  have h2_T : NormSummablePS (2 - T_ps) x := by
    have h := normSummablePS_sub h2 hT
    simpa only [map_ofNat] using h
  have hT2 : NormSummablePS (T_ps ^ 2) x := by
    rw [pow_two]
    exact normSummablePS_mul hT hT
  have hlhs : evalPS ((3 - 2 * T_ps) * A_ps) x = (3 - 2 * evalPS T_ps x) * evalPS A_ps x := by
    rw [evalPS_mul h3_2T hA]
    have hsub : evalPS (3 - 2 * T_ps) x = 3 - 2 * evalPS T_ps x := by
      have : (3 - 2 * T_ps : PowerSeries ℝ) = PowerSeries.C 3 - PowerSeries.C 2 * T_ps := by
        simp only [map_ofNat]
      rw [this, evalPS_sub h3 h2T, evalPS_C, evalPS_mul h2 hT, evalPS_C]
    rw [hsub]
  have hrhs : evalPS (T_ps ^ 2 * (2 - T_ps)) x = (evalPS T_ps x) ^ 2 * (2 - evalPS T_ps x) := by
    rw [evalPS_mul hT2 h2_T]
    have hsq : evalPS (T_ps ^ 2) x = (evalPS T_ps x) ^ 2 := by
      rw [pow_two, evalPS_mul hT hT, pow_two]
    have hsub : evalPS (2 - T_ps) x = 2 - evalPS T_ps x := by
      have : (2 - T_ps : PowerSeries ℝ) = PowerSeries.C 2 - T_ps := by simp only [map_ofNat]
      rw [this, evalPS_sub h2 hT, evalPS_C]
    rw [hsq, hsub]
  rw [← hlhs, ← hrhs, A_ps_alg_eq]

end Analytic

end OMA.S_oeis_a026004

theorem OMA.solution : type_of% @OMA.S_oeis_a026004.main := by
  intro x hx0 hx1
  obtain ⟨y, hy1, hy2, hy_eq, hG_eq⟩ := OMA.S_oeis_a026004.G_trig_form hx0 hx1
  set Y : ℝ := OMA.S_oeis_a026004.evalPS OMA.S_oeis_a026004.T_ps x
  have hY_gt : 1 < Y := OMA.S_oeis_a026004.evalPS_T_gt_one hx0 hx1
  have hY_lt : Y < 3 / 2 := OMA.S_oeis_a026004.evalPS_T_lt hx0 hx1
  have hY_eq : Y = 1 + x * Y ^ 3 := OMA.S_oeis_a026004.evalPS_T_eq hx0.le hx1
  have hYy : Y = y := by
    have hdiff : (Y - y) * (1 - x * (Y ^ 2 + Y * y + y ^ 2)) = 0 := by
      nlinarith
    have hpos : 0 < 1 - x * (Y ^ 2 + Y * y + y ^ 2) := by
      have hbound : Y ^ 2 + Y * y + y ^ 2 < 27 / 4 := by nlinarith
      nlinarith
    have hzero : Y - y = 0 := (mul_eq_zero.mp hdiff).resolve_right hpos.ne'
    linarith
  have hrel := OMA.S_oeis_a026004.evalPS_A_rel hx0 hx1
  change (3 - 2 * Y) * OMA.S_oeis_a026004.evalPS OMA.S_oeis_a026004.A_ps x =
    Y ^ 2 * (2 - Y) at hrel
  rw [hYy] at hrel
  have h32y : 3 - 2 * y ≠ 0 := by linarith
  have hA_val : OMA.S_oeis_a026004.evalPS OMA.S_oeis_a026004.A_ps x = OMA.S_oeis_a026004.G x := by
    rw [hG_eq]
    exact eq_div_of_mul_eq h32y (by linarith)
  have hA_summable : Summable fun n : ℕ => (OMA.S_oeis_a026004.a n : ℝ) * x ^ n :=
    (OMA.S_oeis_a026004.summable_norm_a_mul_pow hx0.le hx1).of_norm
  have hsum := hA_summable.hasSum
  have htsum : (∑' n : ℕ, (OMA.S_oeis_a026004.a n : ℝ) * x ^ n) = OMA.S_oeis_a026004.G x := by
    simpa [OMA.S_oeis_a026004.evalPS, OMA.S_oeis_a026004.A_ps] using hA_val
  rwa [htsum] at hsum
