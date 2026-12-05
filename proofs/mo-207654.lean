import OMAStatements.S_mo_207654
import Mathlib

namespace OMA.Aux207654

open OMA.S_mo_207654

theorem fac_succ (n : ℕ) : fac (n + 1) = ((n : ℝ) + 1) * fac n := by
  unfold fac
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

theorem rising_succ (r : ℝ) (n : ℕ) : rising r (n + 1) = rising r n * (r + n) := by
  unfold rising
  exact Finset.prod_range_succ _ _

theorem rising_succ' (r : ℝ) (n : ℕ) : rising r (n + 1) = r * rising (r + 1) n := by
  unfold rising
  rw [Finset.prod_range_succ']
  have h : ∀ j ∈ Finset.range n, r + ((j + 1 : ℕ) : ℝ) = r + 1 + (j : ℝ) := by
    intro j _
    push_cast
    ring
  rw [Finset.prod_congr rfl h]
  push_cast
  ring

theorem rising_one (n : ℕ) : rising 1 n = fac n := by
  induction n with
  | zero => simp [rising, fac]
  | succ k ih =>
    rw [rising_succ, ih, fac_succ]
    ring

theorem rising_two (n : ℕ) : rising 2 n = fac (n + 1) := by
  induction n with
  | zero => simp [rising, fac]
  | succ k ih =>
    rw [rising_succ, ih, fac_succ (k + 1)]
    push_cast
    ring

theorem rising_nonneg (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : 0 ≤ rising r n := by
  unfold rising
  exact Finset.prod_nonneg (fun j _ => by positivity)

theorem rising_le_fac (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : rising r n ≤ fac n := by
  induction n with
  | zero => simp [rising, fac]
  | succ k ih =>
    rw [rising_succ, fac_succ, mul_comm ((k : ℝ) + 1)]
    exact mul_le_mul ih (by linarith) (by positivity) (fac_pos k).le

theorem coeff_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    |coeff r (1 - r) (1 / 2) 1 1 n| ≤ 1 := by
  unfold coeff
  rw [rising_one]
  have hf := fac_pos n
  have h1 := rising_le_fac r hr0 hr1 n
  have h2 := rising_le_fac (1 - r) (by linarith) (by linarith) n
  have h3 := rising_le_fac (1 / 2) (by norm_num) (by norm_num) n
  have n1 := rising_nonneg r hr0 n
  have n2 := rising_nonneg (1 - r) (by linarith) n
  have n3 := rising_nonneg (1 / 2) (by norm_num) n
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact mul_le_mul (mul_le_mul h1 h2 n2 hf.le) h3 n3 (by positivity)

theorem coeff_succ (r : ℝ) (n : ℕ) :
    coeff r (1 - r) (1 / 2) 1 1 (n + 1) * ((n : ℝ) + 1) ^ 3 =
      ((r + n) * (1 - r + n) * (1 / 2 + n)) * coeff r (1 - r) (1 / 2) 1 1 n := by
  unfold coeff
  rw [rising_succ r, rising_succ (1 - r), rising_succ (1 / 2), rising_one, rising_one, fac_succ]
  have hf := (fac_pos n).ne'
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem coeff_shift (r : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * coeff r (1 - r) (1 / 2) 1 1 (n + 1) =
      (r * (1 - r) * (1 / 2)) * coeff (r + 1) (2 - r) (3 / 2) 2 2 n := by
  unfold coeff
  rw [rising_succ' r, rising_succ' (1 - r), rising_succ' (1 / 2), rising_one, rising_two,
    fac_succ]
  have e1 : (1 - r + 1 : ℝ) = 2 - r := by ring
  have e2 : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
  rw [e1, e2]
  have hf := (fac_pos n).ne'
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem ratio_eq (f : ℕ → ℝ) (s r : ℝ) (h0 : f 0 = 1)
    (hs : ∀ n : ℕ, f (n + 1) * ((n : ℝ) + 1) ^ 3 =
      s * ((r + n) * (1 - r + n) * (1 / 2 + n)) * f n) :
    ∀ n, f n = s ^ n * coeff r (1 - r) (1 / 2) 1 1 n := by
  intro n
  induction n with
  | zero => simp [h0, coeff, rising, fac]
  | succ k ih =>
    have hk : ((k : ℝ) + 1) ^ 3 ≠ 0 := by positivity
    have h1 := hs k
    have h2 := coeff_succ r k
    apply mul_right_cancel₀ hk
    linear_combination h1 + s * ((r + k) * (1 - r + k) * (1 / 2 + k)) * ih - s ^ (k + 1) * h2

theorem fac2 (n : ℕ) : fac (2 * (n + 1)) = (2 * (n : ℝ) + 2) * (2 * n + 1) * fac (2 * n) := by
  have : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
  rw [this]
  simp only [fac_succ]
  push_cast
  ring

theorem fac3 (n : ℕ) :
    fac (3 * (n + 1)) = (3 * (n : ℝ) + 3) * (3 * n + 2) * (3 * n + 1) * fac (3 * n) := by
  have : 3 * (n + 1) = 3 * n + 1 + 1 + 1 := by ring
  rw [this]
  simp only [fac_succ]
  push_cast
  ring

theorem fac4 (n : ℕ) :
    fac (4 * (n + 1)) =
      (4 * (n : ℝ) + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * fac (4 * n) := by
  have : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by ring
  rw [this]
  simp only [fac_succ]
  push_cast
  ring

theorem fac6 (n : ℕ) :
    fac (6 * (n + 1)) =
      (6 * (n : ℝ) + 6) * (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1) *
        fac (6 * n) := by
  have : 6 * (n + 1) = 6 * n + 1 + 1 + 1 + 1 + 1 + 1 := by ring
  rw [this]
  simp only [fac_succ]
  push_cast
  ring

theorem fr0 (n : ℕ) :
    fac (6 * n) / (fac (3 * n) * fac n ^ 3) =
      (1728 : ℝ) ^ n * coeff (1 / 6) (1 - 1 / 6) (1 / 2) 1 1 n := by
  refine ratio_eq (fun n => fac (6 * n) / (fac (3 * n) * fac n ^ 3)) 1728 (1 / 6) ?_ ?_ n
  · simp [fac]
  · intro n
    have h3 := (fac_pos (3 * n)).ne'
    have h1 := (fac_pos n).ne'
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn3 : (3 * (n : ℝ) + 3) ≠ 0 := by positivity
    have hn2 : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hn1 : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
    rw [fac6, fac3, fac_succ]
    field_simp
    ring

theorem fr1 (n : ℕ) :
    fac (4 * n) / fac n ^ 4 =
      (256 : ℝ) ^ n * coeff (1 / 4) (1 - 1 / 4) (1 / 2) 1 1 n := by
  refine ratio_eq (fun n => fac (4 * n) / fac n ^ 4) 256 (1 / 4) ?_ ?_ n
  · simp [fac]
  · intro n
    have h1 := (fac_pos n).ne'
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [fac4, fac_succ]
    field_simp
    ring

theorem fr2 (n : ℕ) :
    fac (2 * n) * fac (3 * n) / fac n ^ 5 =
      (108 : ℝ) ^ n * coeff (1 / 3) (1 - 1 / 3) (1 / 2) 1 1 n := by
  refine ratio_eq (fun n => fac (2 * n) * fac (3 * n) / fac n ^ 5) 108 (1 / 3) ?_ ?_ n
  · simp [fac]
  · intro n
    have h1 := (fac_pos n).ne'
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [fac2, fac3, fac_succ]
    field_simp
    ring

theorem fr3 (n : ℕ) :
    fac (2 * n) ^ 3 / fac n ^ 6 =
      (64 : ℝ) ^ n * coeff (1 / 2) (1 - 1 / 2) (1 / 2) 1 1 n := by
  refine ratio_eq (fun n => fac (2 * n) ^ 3 / fac n ^ 6) 64 (1 / 2) ?_ ?_ n
  · simp [fac]
  · intro n
    have h1 := (fac_pos n).ne'
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [fac2, fac_succ]
    field_simp
    ring

theorem key (r s Cc Aa Bb z : ℝ) (f : ℕ → ℝ) (hzdef : z = s / Cc)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz : |z| < 1)
    (hf : ∀ n, f n = s ^ n * coeff r (1 - r) (1 / 2) 1 1 n) :
    HasSum (fun n : ℕ => f n * (1 / Cc) ^ n * (Aa * n + Bb) / Real.sqrt (-Cc))
      ((Bb * hypergeom r (1 - r) (1 / 2) 1 1 z +
        (Aa * (s * r * (1 - r) * (1 / 2)) / Cc) *
          hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) / Real.sqrt (-Cc)) := by
  have hab : ∀ n, |coeff r (1 - r) (1 / 2) 1 1 n| ≤ 1 := fun n => coeff_bound r hr0 hr1 n
  have S1 : Summable (fun n : ℕ => coeff r (1 - r) (1 / 2) 1 1 n * z ^ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hz) ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |coeff r (1 - r) (1 / 2) 1 1 n| * |z| ^ n ≤ 1 * |z| ^ n := by
          gcongr
          exact hab n
      _ = |z| ^ n := one_mul _
  have S2 : Summable (fun n : ℕ => (n : ℝ) * coeff r (1 - r) (1 / 2) 1 1 n * z ^ n) := by
    have hg := summable_pow_mul_geometric_of_norm_lt_one 1 (r := |z|)
      (by rw [Real.norm_eq_abs, abs_abs]; exact hz)
    refine Summable.of_norm_bounded hg ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, pow_one, Nat.abs_cast]
    calc (n : ℝ) * |coeff r (1 - r) (1 / 2) 1 1 n| * |z| ^ n ≤ (n : ℝ) * 1 * |z| ^ n := by
          gcongr
          exact hab n
      _ = (n : ℝ) * |z| ^ n := by ring
  have T2 : ∑' n : ℕ, (n : ℝ) * coeff r (1 - r) (1 / 2) 1 1 n * z ^ n =
      (r * (1 - r) * (1 / 2) * z) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z := by
    rw [S2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    unfold hypergeom
    rw [← tsum_mul_left]
    refine tsum_congr ?_
    intro n
    have h := coeff_shift r n
    push_cast
    linear_combination z ^ (n + 1) * h
  have H1 : HasSum (fun n : ℕ => coeff r (1 - r) (1 / 2) 1 1 n * z ^ n)
      (hypergeom r (1 - r) (1 / 2) 1 1 z) := S1.hasSum
  have H2 := S2.hasSum
  rw [T2] at H2
  have H := ((H1.mul_left Bb).add (H2.mul_left Aa)).div_const (Real.sqrt (-Cc))
  have e1 : (fun n : ℕ => f n * (1 / Cc) ^ n * (Aa * n + Bb) / Real.sqrt (-Cc)) =
      fun n : ℕ => (Bb * (coeff r (1 - r) (1 / 2) 1 1 n * z ^ n) +
        Aa * ((n : ℝ) * coeff r (1 - r) (1 / 2) 1 1 n * z ^ n)) / Real.sqrt (-Cc) := by
    funext n
    have hp : z ^ n = s ^ n * (1 / Cc) ^ n := by
      rw [hzdef, div_eq_mul_one_div, mul_pow]
    rw [hf n, hp]
    ring
  have e2 : (Bb * hypergeom r (1 - r) (1 / 2) 1 1 z +
        (Aa * (s * r * (1 - r) * (1 / 2)) / Cc) *
          hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) / Real.sqrt (-Cc) =
      (Bb * hypergeom r (1 - r) (1 / 2) 1 1 z +
        Aa * (r * (1 - r) * (1 / 2) * z * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z)) /
          Real.sqrt (-Cc) := by
    rw [hzdef]
    ring
  rw [e1, e2]
  exact H

end OMA.Aux207654

open OMA.S_mo_207654 in
theorem OMA.solution : type_of% @OMA.S_mo_207654.main := by
  intro i
  refine OMA.Aux207654.key (alpha i) (scale i) (C i) (A i) (B i) (scale i / C i)
    (factorialRatio i) rfl ?_ ?_ ?_ ?_
  · fin_cases i <;> norm_num [alpha]
  · fin_cases i <;> norm_num [alpha]
  · fin_cases i <;> norm_num [scale, C, abs_lt]
  · intro n
    fin_cases i
    · exact OMA.Aux207654.fr0 n
    · exact OMA.Aux207654.fr1 n
    · exact OMA.Aux207654.fr2 n
    · exact OMA.Aux207654.fr3 n
