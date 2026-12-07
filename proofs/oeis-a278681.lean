import OMAStatements.S_oeis_a278681
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! The linear recurrence and generating function for the floor Pisot sequence
`T(3,16)`, OEIS A278681. -/

open OMA.S_oeis_a278681 Matrix PowerSeries

private def b : ℕ → ℤ
  | 0 => 3
  | 1 => 16
  | 2 => 85
  | 3 => 451
  | n + 4 => 6 * b (n + 3) - 4 * b (n + 2) + 2 * b (n + 1) - 2 * b n

private theorem b_step (n : ℕ) :
    b (n + 4) = 6 * b (n + 3) - 4 * b (n + 2) + 2 * b (n + 1) - 2 * b n := rfl

private def d (n : ℕ) : ℤ := b (n + 1) ^ 2 - b n * b (n + 2)

/-- The six signed minors of the two consecutive recurrence vectors. -/
private def minors (n : ℕ) : Fin 6 → ℤ :=
  ![d n,
    b (n + 1) * b (n + 2) - b n * b (n + 3),
    b (n + 1) * b (n + 3) - b n * b (n + 4),
    b (n + 2) ^ 2 - b (n + 1) * b (n + 3),
    b (n + 2) * b (n + 3) - b (n + 1) * b (n + 4),
    b (n + 3) ^ 2 - b (n + 2) * b (n + 4)]

private def M : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0;
    2, 0, 0, -4, 6, 0;
    0, 0, 0, 0, 0, 1;
    0, 2, 0, -2, 0, 6;
    0, 0, 2, 0, -2, 4]

private theorem minors_step (n : ℕ) :
    minors (n + 1) = M *ᵥ minors n := by
  have h4 := b_step n
  have h5 := b_step (n + 1)
  funext i
  fin_cases i <;>
    simp [minors, d, M, mulVec, dotProduct, Fin.sum_univ_succ, Nat.add_assoc]
  all_goals (rw [h5, h4]; ring)

private theorem minors_shift (n k : ℕ) :
    minors (n + k) = M ^ k *ᵥ minors n := by
  induction k with
  | zero => simp
  | succ k ih =>
      change minors (n + k + 1) = _
      rw [minors_step, ih, mulVec_mulVec, pow_succ']

private def M₅ : Matrix (Fin 6) (Fin 6) ℤ :=
  !![16, 8, 8, -36, 36, 36;
    88, 56, 56, -208, 188, 252;
    472, 296, 320, -1112, 992, 1376;
    16, 72, 72, -88, -16, 324;
    112, 376, 504, -512, -112, 1928;
    144, -32, 648, -240, -144, 1112]

set_option maxHeartbeats 4000000 in
private theorem fiveStep_eq : M ^ 5 = M₅ := by decide

set_option maxHeartbeats 8000000 in
private theorem matrix_certificate :
    M₅ ^ 6 + (32768 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) =
      (1304 : ℤ) • M₅ ^ 5 + (872800 : ℤ) • M₅ ^ 4 +
        (563365120 : ℤ) • M₅ ^ 3 + (27929600 : ℤ) • M₅ ^ 2 +
        (1335296 : ℤ) • M₅ := by
  decide

private theorem d_stride (n : ℕ) :
    d (n + 30) = 1304 * d (n + 25) + 872800 * d (n + 20) +
      563365120 * d (n + 15) + 27929600 * d (n + 10) + 1335296 * d (n + 5) -
      32768 * d n := by
  have h := matrix_certificate
  rw [← fiveStep_eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h
  have hv := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ => M *ᵥ minors n) h
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  have ha := congrFun hv (0 : Fin 6)
  simp only [Pi.add_apply, zsmul_eq_mul, ← minors_shift] at ha
  change d (n + 30) + 32768 * d n = 1304 * d (n + 25) + 872800 * d (n + 20) +
    563365120 * d (n + 15) + 27929600 * d (n + 10) + 1335296 * d (n + 5) at ha
  omega

set_option maxHeartbeats 8000000 in
private theorem d_growth (n : ℕ) (hn : 2 ≤ n) :
    0 < d n ∧ 1000 * d n ≤ d (n + 5) ∧ d (n + 5) ≤ 3000 * d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h : n < 27
      · interval_cases n <;> norm_num [d, b]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 25 := ⟨n - 25, by omega⟩
      obtain ⟨h0, h05, _⟩ := ih k (by omega) (by omega)
      obtain ⟨h5, h510, _⟩ := ih (k + 5) (by omega) (by omega)
      obtain ⟨h10, h1015, _⟩ := ih (k + 10) (by omega) (by omega)
      obtain ⟨h15, h1520, _⟩ := ih (k + 15) (by omega) (by omega)
      obtain ⟨h20, h2025, _⟩ := ih (k + 20) (by omega) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at h510 h1015 h1520 h2025 ⊢
      have hrec := d_stride k
      exact ⟨by omega, by omega, by omega⟩

private theorem b_growth (n : ℕ) : 0 < b n ∧ 5 * b n ≤ b (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h : n < 3
      · interval_cases n <;> norm_num [b]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      obtain ⟨h0, h01⟩ := ih k (by omega)
      obtain ⟨h1, h12⟩ := ih (k + 1) (by omega)
      obtain ⟨h2, h23⟩ := ih (k + 2) (by omega)
      have hrec := b_step k
      simp only [Nat.add_assoc, Nat.reduceAdd] at h12 h23 hrec ⊢
      exact ⟨by omega, by omega⟩

private theorem b_five (n : ℕ) : 3125 * b n ≤ b (n + 5) := by
  have h0 := (b_growth n).2
  have h1 := (b_growth (n + 1)).2
  have h2 := (b_growth (n + 2)).2
  have h3 := (b_growth (n + 3)).2
  have h4 := (b_growth (n + 4)).2
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4
  omega

private theorem d_bounds (n : ℕ) : 0 ≤ d n ∧ d n < b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h : n < 7
      · interval_cases n <;> norm_num [d, b]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      have hsmall := ih k (by omega)
      have hd := d_growth k (by omega)
      have hb := b_five k
      have hp := (b_growth k).1
      exact ⟨by omega, by omega⟩

private theorem a_eq_b (n : ℕ) : (a n : ℤ) = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h : n < 2
      · interval_cases n <;> rfl
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      change (↑(a (k + 1) ^ 2 / a k) : ℤ) = b (k + 2)
      rw [Int.natCast_ediv, Int.natCast_pow, ih (k + 1) (by omega), ih k (by omega)]
      have hb := (b_growth k).1
      obtain ⟨hlo, hhi⟩ := d_bounds k
      unfold d at hlo hhi
      apply (Int.ediv_eq_iff_of_pos hb).2
      rw [mul_comm (b (k + 2))]
      exact ⟨by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a278681.main := by
  simp only [a_eq_b]
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    exact b_step k
  · have hden : (1 - 6 * X + 4 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4 : ℤ⟦X⟧) =
        1 - C 6 * X ^ 1 + C 4 * X ^ 2 - C 2 * X ^ 3 + C 2 * X ^ 4 := by simp
    have hnum : (3 - 2 * X + X ^ 2 - X ^ 3 : ℤ⟦X⟧) =
        C 3 - C 2 * X ^ 1 + X ^ 2 - X ^ 3 := by simp
    rw [hden, hnum]
    ext n
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
      coeff_C_mul, coeff_X_pow_mul', coeff_mk,
      coeff_C, coeff_X_pow]
    by_cases h : n < 4
    · interval_cases n <;> norm_num [b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    change b (k + 4) - 6 * b (k + 3) + 4 * b (k + 2) - 2 * b (k + 1) + 2 * b k = _
    have hb := b_step k
    omega
