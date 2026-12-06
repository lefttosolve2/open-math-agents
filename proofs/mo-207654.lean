import OMAStatements.S_mo_207654
import Mathlib

/-!
# Proof of MathOverflow 207654: Hypergeometric transformations for four Ramanujan-type series

For each `i : Fin 4`, we show by induction on `n` that `factorialRatio i n` equals
`coeff r (1 - r) (1 / 2) 1 1 n * (scale i) ^ n`, and that multiplying the shifted
series `coeff (r + 1) (2 - r) (3 / 2) 2 2 n * z ^ n` by
`scale i * r * (1 - r) * (1 / 2) / C i` yields `(n + 1) * factorialRatio i (n + 1) / (C i) ^ (n + 1)`.
Majorizing both series by `(1 / 4) ^ n` gives `HasSum` and closes the identity.
-/

namespace OMA.P_mo_207654

open OMA.S_mo_207654

private lemma fac_pos (n : ℕ) : 0 < fac n := by
  dsimp only [fac]
  exact_mod_cast Nat.factorial_pos n

private lemma fac_ne_zero (n : ℕ) : fac n ≠ 0 := (fac_pos n).ne'

private lemma fac_succ (n : ℕ) : fac (n + 1) = fac n * ((n : ℝ) + 1) := by
  simp only [fac, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma rising_succ (r : ℝ) (n : ℕ) : rising r (n + 1) = rising r n * (r + n) := by
  simp [rising, Finset.prod_range_succ]

private lemma rising_succ' (r : ℝ) (n : ℕ) : rising r (n + 1) = r * rising (r + 1) n := by
  simp only [rising, Finset.prod_range_succ']
  rw [Nat.cast_zero, add_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma rising_one (n : ℕ) : rising 1 n = fac n := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih =>
    rw [rising_succ, ih, fac_succ]
    ring

private lemma rising_two (n : ℕ) : rising 2 n = fac (n + 1) := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih =>
    rw [rising_succ, ih, fac_succ (n + 1)]
    push_cast
    ring

private lemma rising_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ rising r n := by
  exact Finset.prod_nonneg fun j _ => by positivity

private lemma rising_le_fac {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    rising r n ≤ fac n := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih =>
    rw [rising_succ, fac_succ]
    exact mul_le_mul ih (by linarith) (by positivity) (fac_pos n).le

private lemma rising_le_fac_succ {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (n : ℕ) :
    rising r n ≤ fac (n + 1) := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih =>
    rw [rising_succ, fac_succ]
    push_cast
    exact mul_le_mul ih (by linarith) (by positivity) (fac_pos (n + 1)).le

private lemma nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  have h : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      omega
  exact_mod_cast h

private lemma alpha_bounds (i : Fin 4) : 0 ≤ alpha i ∧ alpha i ≤ 1 := by
  fin_cases i <;> simp [alpha] <;> norm_num

private lemma abs_z_le (i : Fin 4) : |scale i / C i| ≤ 1 / 8 := by
  fin_cases i <;> simp [scale, C] <;> norm_num

private lemma factorialRatio_eq (i : Fin 4) (n : ℕ) :
    factorialRatio i n = coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 n * (scale i) ^ n := by
  induction n with
  | zero =>
    fin_cases i <;> simp [factorialRatio, coeff, rising, fac]
  | succ n ih =>
    have hcoeff : coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 (n + 1) =
        coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 n *
          ((alpha i + n) * (1 - alpha i + n) * (1 / 2 + n)) / ((n : ℝ) + 1) ^ 3 := by
      simp only [coeff, rising_succ, rising_one, fac_succ]
      have hfn := fac_ne_zero n
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hstep : coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 (n + 1) * (scale i) ^ (n + 1) =
        factorialRatio i n *
          ((alpha i + (n : ℝ)) * (1 - alpha i + n) * (1 / 2 + n) * scale i) /
          ((n : ℝ) + 1) ^ 3 := by
      calc coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 (n + 1) * (scale i) ^ (n + 1)
          = (coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 n * (scale i) ^ n) *
              ((alpha i + (n : ℝ)) * (1 - alpha i + n) * (1 / 2 + n) * scale i) /
              ((n : ℝ) + 1) ^ 3 := by
            rw [hcoeff, pow_succ']
            ring
        _ = factorialRatio i n *
              ((alpha i + (n : ℝ)) * (1 - alpha i + n) * (1 / 2 + n) * scale i) /
              ((n : ℝ) + 1) ^ 3 := by
            rw [← ih]
    rw [hstep]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    fin_cases i
    · dsimp only
      simp only [factorialRatio, alpha, scale, fac]
      change ((6 * (n + 1)).factorial : ℝ) /
          (((3 * (n + 1)).factorial : ℝ) * ((n + 1).factorial : ℝ) ^ 3) =
        ((6 * n).factorial : ℝ) / (((3 * n).factorial : ℝ) * (n.factorial : ℝ) ^ 3) *
          (((1 / 6 : ℝ) + n) * (1 - 1 / 6 + n) * (1 / 2 + n) * 1728) / ((n : ℝ) + 1) ^ 3
      have h6 : ((6 * (n + 1)).factorial : ℝ) = ((6 * n).factorial : ℝ) *
          (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 2) * (6 * (n : ℝ) + 3) *
          (6 * (n : ℝ) + 4) * (6 * (n : ℝ) + 5) * (6 * (n : ℝ) + 6) := by
        have h : 6 * (n + 1) = 6 * n + 6 := by ring
        rw [h]
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      have h3 : ((3 * (n + 1)).factorial : ℝ) = ((3 * n).factorial : ℝ) *
          (3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 3) := by
        have h : 3 * (n + 1) = 3 * n + 3 := by ring
        rw [h]
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      have h1 : ((n + 1).factorial : ℝ) = (n.factorial : ℝ) * ((n : ℝ) + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [h6, h3, h1]
      have h3p : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
      have h3p2 : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
      have h3p3 : (3 * (n : ℝ) + 3) ≠ 0 := by positivity
      have hfn' : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hf3' : ((3 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (3 * n)
      field_simp
      ring
    · change ((4 * (n + 1)).factorial : ℝ) / ((n + 1).factorial : ℝ) ^ 4 =
        ((4 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 4 *
          (((1 / 4 : ℝ) + n) * (1 - 1 / 4 + n) * (1 / 2 + n) * 256) / ((n : ℝ) + 1) ^ 3
      have h4 : ((4 * (n + 1)).factorial : ℝ) = ((4 * n).factorial : ℝ) *
          (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 3) * (4 * (n : ℝ) + 4) := by
        have h : 4 * (n + 1) = 4 * n + 4 := by ring
        rw [h]
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      have h1 : ((n + 1).factorial : ℝ) = (n.factorial : ℝ) * ((n : ℝ) + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [h4, h1]
      have hfn' : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
      ring
    · change ((2 * (n + 1)).factorial : ℝ) * ((3 * (n + 1)).factorial : ℝ) /
          ((n + 1).factorial : ℝ) ^ 5 =
        ((2 * n).factorial : ℝ) * ((3 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 5 *
          (((1 / 3 : ℝ) + n) * (1 - 1 / 3 + n) * (1 / 2 + n) * 108) / ((n : ℝ) + 1) ^ 3
      have h2 : ((2 * (n + 1)).factorial : ℝ) = ((2 * n).factorial : ℝ) *
          (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by
        have h : 2 * (n + 1) = 2 * n + 2 := by ring
        rw [h]
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      have h3 : ((3 * (n + 1)).factorial : ℝ) = ((3 * n).factorial : ℝ) *
          (3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 3) := by
        have h : 3 * (n + 1) = 3 * n + 3 := by ring
        rw [h]
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      have h1 : ((n + 1).factorial : ℝ) = (n.factorial : ℝ) * ((n : ℝ) + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [h2, h3, h1]
      have hfn' : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
      ring
    · change ((2 * (n + 1)).factorial : ℝ) ^ 3 / ((n + 1).factorial : ℝ) ^ 6 =
        ((2 * n).factorial : ℝ) ^ 3 / (n.factorial : ℝ) ^ 6 *
          (((1 / 2 : ℝ) + n) * (1 - 1 / 2 + n) * (1 / 2 + n) * 64) / ((n : ℝ) + 1) ^ 3
      have h2 : ((2 * (n + 1)).factorial : ℝ) = ((2 * n).factorial : ℝ) *
          (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by
        have h : 2 * (n + 1) = 2 * n + 2 := by ring
        rw [h]
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      have h1 : ((n + 1).factorial : ℝ) = (n.factorial : ℝ) * ((n : ℝ) + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [h2, h1]
      have hfn' : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
      ring

private lemma coeff_shift (r : ℝ) (n : ℕ) :
    r * (1 - r) * (1 / 2) * coeff (r + 1) (2 - r) (3 / 2) 2 2 n =
      ((n : ℝ) + 1) * coeff r (1 - r) (1 / 2) 1 1 (n + 1) := by
  simp only [coeff, rising_one, rising_two, fac_succ]
  have hr1 : rising r (n + 1) = r * rising (r + 1) n := rising_succ' r n
  have hr2 : rising (1 - r) (n + 1) = (1 - r) * rising (2 - r) n := by
    have h := rising_succ' (1 - r) n
    have heq : 1 - r + 1 = 2 - r := by ring
    rwa [heq] at h
  have hr3 : rising (1 / 2) (n + 1) = (1 / 2) * rising (3 / 2) n := by
    have h := rising_succ' (1 / 2) n
    have heq : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rwa [heq] at h
  rw [hr1, hr2, hr3]
  have hfn := fac_ne_zero n
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma summable_geom_quarter : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma summable_hypergeom0 (i : Fin 4) :
    Summable (fun n : ℕ => coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 n * (scale i / C i) ^ n) := by
  refine Summable.of_norm_bounded summable_geom_quarter fun n => ?_
  obtain ⟨hr0, hr1⟩ := alpha_bounds i
  have h0 : 0 ≤ coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 n := by
    simp only [coeff, rising_one]
    exact div_nonneg (mul_nonneg (mul_nonneg (rising_nonneg hr0 n)
      (rising_nonneg (by linarith) n)) (rising_nonneg (by norm_num) n))
      (mul_nonneg (mul_nonneg (fac_pos n).le (fac_pos n).le) (fac_pos n).le)
  have h1 : coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 n ≤ 1 := by
    simp only [coeff, rising_one]
    rw [div_le_one (mul_pos (mul_pos (fac_pos n) (fac_pos n)) (fac_pos n))]
    exact mul_le_mul (mul_le_mul (rising_le_fac hr0 hr1 n)
      (rising_le_fac (by linarith) (by linarith) n)
      (rising_nonneg (by linarith) n) (fac_pos n).le)
      (rising_le_fac (by norm_num) (by norm_num) n)
      (rising_nonneg (by norm_num) n) (mul_nonneg (fac_pos n).le (fac_pos n).le)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  calc coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 n * |scale i / C i| ^ n
      ≤ 1 * (1 / 8 : ℝ) ^ n :=
        mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (abs_z_le i) n) (by positivity) zero_le_one
    _ ≤ (1 / 4 : ℝ) ^ n := by
        rw [one_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

private lemma summable_hypergeom1 (i : Fin 4) :
    Summable (fun n : ℕ =>
      coeff (alpha i + 1) (2 - alpha i) (3 / 2) 2 2 n * (scale i / C i) ^ n) := by
  refine Summable.of_norm_bounded summable_geom_quarter fun n => ?_
  obtain ⟨hr0, hr1⟩ := alpha_bounds i
  have h0 : 0 ≤ coeff (alpha i + 1) (2 - alpha i) (3 / 2) 2 2 n := by
    simp only [coeff, rising_two]
    exact div_nonneg (mul_nonneg (mul_nonneg (rising_nonneg (by linarith) n)
      (rising_nonneg (by linarith) n)) (rising_nonneg (by norm_num) n))
      (mul_nonneg (mul_nonneg (fac_pos (n + 1)).le (fac_pos (n + 1)).le) (fac_pos n).le)
  have h1 : coeff (alpha i + 1) (2 - alpha i) (3 / 2) 2 2 n ≤ (n : ℝ) + 1 := by
    simp only [coeff, rising_two]
    have hnum : rising (alpha i + 1) n * rising (2 - alpha i) n * rising (3 / 2) n ≤
        fac (n + 1) * fac (n + 1) * fac (n + 1) :=
      mul_le_mul (mul_le_mul (rising_le_fac_succ (by linarith) (by linarith) n)
        (rising_le_fac_succ (by linarith) (by linarith) n)
        (rising_nonneg (by linarith) n) (fac_pos (n + 1)).le)
        (rising_le_fac_succ (by norm_num) (by norm_num) n)
        (rising_nonneg (by norm_num) n) (mul_nonneg (fac_pos (n + 1)).le (fac_pos (n + 1)).le)
    have hden_pos : 0 < fac (n + 1) * fac (n + 1) * fac n :=
      mul_pos (mul_pos (fac_pos (n + 1)) (fac_pos (n + 1))) (fac_pos n)
    rw [div_le_iff₀ hden_pos]
    have hmul : fac (n + 1) * fac (n + 1) * fac (n + 1) =
        ((n : ℝ) + 1) * (fac (n + 1) * fac (n + 1) * fac n) := by
      rw [fac_succ n]
      ring
    exact hnum.trans_eq hmul
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  calc coeff (alpha i + 1) (2 - alpha i) (3 / 2) 2 2 n * |scale i / C i| ^ n
      ≤ ((n : ℝ) + 1) * (1 / 8 : ℝ) ^ n :=
        mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (abs_z_le i) n) (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ n * (1 / 8 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (nat_add_one_le_two_pow n) (by positivity)
    _ = (1 / 4 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num

theorem proof_main :
    ∀ i : Fin 4,
      let r := alpha i
      let z := scale i / C i
      HasSum (fun n : ℕ => factorialRatio i n * (1 / C i)^n *
        (A i * n + B i) / Real.sqrt (-C i))
        ((B i * hypergeom r (1-r) (1/2) 1 1 z +
          (A i * (scale i * r * (1-r) * (1/2)) / C i) *
            hypergeom (r+1) (2-r) (3/2) 2 2 z) / Real.sqrt (-C i)) := by
  intro i r z
  have hCne : C i ≠ 0 := by fin_cases i <;> simp [C]
  have hterm : ∀ n : ℕ, factorialRatio i n * (1 / C i) ^ n =
      coeff r (1 - r) (1 / 2) 1 1 n * z ^ n := by
    intro n
    rw [factorialRatio_eq i n, mul_assoc]
    congr 1
    dsimp only [z]
    rw [← mul_pow, mul_one_div]
  have hs0 : HasSum (fun n : ℕ => B i * (coeff r (1 - r) (1 / 2) 1 1 n * z ^ n))
      (B i * hypergeom r (1 - r) (1 / 2) 1 1 z) :=
    (summable_hypergeom0 i).hasSum.mul_left (B i)
  let c := A i * (scale i * r * (1 - r) * (1 / 2)) / C i
  have hs1_shift : HasSum (fun n : ℕ =>
      c * (coeff (r + 1) (2 - r) (3 / 2) 2 2 n * z ^ n))
      (c * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) :=
    (summable_hypergeom1 i).hasSum.mul_left c
  let g : ℕ → ℝ := fun n => A i * (n : ℝ) * (coeff r (1 - r) (1 / 2) 1 1 n * z ^ n)
  have hg_shift : (fun n : ℕ => g (n + 1)) =
      fun n : ℕ => c * (coeff (r + 1) (2 - r) (3 / 2) 2 2 n * z ^ n) := by
    funext n
    dsimp only [g, c]
    have hsh := coeff_shift r n
    calc A i * ((n + 1 : ℕ) : ℝ) * (coeff r (1 - r) (1 / 2) 1 1 (n + 1) * z ^ (n + 1))
        = A i * (((n : ℝ) + 1) * coeff r (1 - r) (1 / 2) 1 1 (n + 1)) * z ^ (n + 1) := by
          push_cast; ring
      _ = A i * (r * (1 - r) * (1 / 2) * coeff (r + 1) (2 - r) (3 / 2) 2 2 n) *
            (z * z ^ n) := by
          rw [← hsh, pow_succ']
      _ = A i * (scale i * r * (1 - r) * (1 / 2)) / C i *
            (coeff (r + 1) (2 - r) (3 / 2) 2 2 n * z ^ n) := by
          dsimp only [z]
          field_simp [hCne]
  have hs1 : HasSum g (c * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ∑ k ∈ Finset.range 1, g k = 0 := by
      simp [g]
    rw [h0, sub_zero, hg_shift]
    exact hs1_shift
  have hsum := (hs0.add hs1).div_const (Real.sqrt (-C i))
  refine hsum.congr_fun fun n => ?_
  dsimp only [g]
  rw [hterm n]
  ring

end OMA.P_mo_207654

theorem OMA.solution : type_of% @OMA.S_mo_207654.main := @OMA.P_mo_207654.proof_main
