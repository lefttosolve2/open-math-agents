import OMAStatements.S_mo_426978
import Mathlib

namespace OMA.P_mo_426978

open Polynomial Filter

-- The Rudin–Shapiro pair, whose two coefficient blocks are disjoint.
private noncomputable def pair : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 1)
  | n + 1 =>
    let (p, q) := pair n
    (p + X ^ (2 ^ n : ℕ) * q, p - X ^ (2 ^ n : ℕ) * q)

private theorem coeff_bound (n d : ℕ) :
    ‖(pair n).1.coeff d‖ = (if d < 2 ^ n then 1 else 0) ∧
    ‖(pair n).2.coeff d‖ = (if d < 2 ^ n then 1 else 0) := by
  induction n generalizing d with
  | zero => cases d <;> simp [pair, coeff_one]
  | succ n ih =>
    change ‖((pair n).1 + X ^ (2 ^ n : ℕ) * (pair n).2).coeff d‖ = _ ∧
      ‖((pair n).1 - X ^ (2 ^ n : ℕ) * (pair n).2).coeff d‖ = _
    simp only [coeff_add, coeff_sub, coeff_X_pow_mul', pow_succ (2 : ℕ) n]
    by_cases hd : d < 2 ^ n
    · have hd' : d < 2 ^ n * 2 := by omega
      simp [not_le.mpr hd, hd, hd', (ih d).1]
    · have hzero : (pair n).1.coeff d = 0 :=
        norm_eq_zero.mp (by simpa [hd] using (ih d).1)
      have hsub : d - 2 ^ n < 2 ^ n ↔ d < 2 ^ n * 2 := by omega
      simp [hzero, not_lt.mp hd, (ih (d - 2 ^ n)).2, hsub]

private theorem energy (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(pair n).1.eval z‖ ^ 2 + ‖(pair n).2.eval z‖ ^ 2 ≤ (2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [pair]
  | succ n ih =>
    change ‖((pair n).1 + X ^ (2 ^ n : ℕ) * (pair n).2).eval z‖ ^ 2 +
      ‖((pair n).1 - X ^ (2 ^ n : ℕ) * (pair n).2).eval z‖ ^ 2 ≤ _
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X]
    rw [parallelogram_law_with_norm ℂ, norm_mul, norm_pow, mul_pow]
    have hunit : (‖z‖ ^ (2 ^ n : ℕ)) ^ 2 ≤ 1 := by
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hz)
    have hmul : (‖z‖ ^ (2 ^ n : ℕ)) ^ 2 * ‖(pair n).2.eval z‖ ^ 2 ≤
        ‖(pair n).2.eval z‖ ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hunit
        (sq_nonneg ‖(pair n).2.eval z‖)
    rw [pow_succ (2 : ℝ) (n + 1)]
    linarith

private theorem truncated_sum (n : ℕ) :
    (X * (pair n).1).sum (fun k a ↦ if k = 0 then 0 else ‖a‖) = (2 : ℝ) ^ n := by
  let p := X * (pair n).1
  have hcoeff (d : ℕ) : ‖p.coeff d‖ = if 1 ≤ d ∧ d ≤ 2 ^ n then 1 else 0 := by
    dsimp [p]
    rw [← pow_one (X : Polynomial ℂ), coeff_X_pow_mul']
    by_cases hd : 1 ≤ d
    · have h : d - 1 < 2 ^ n ↔ d ≤ 2 ^ n := by omega
      simp [hd, (coeff_bound n (d - 1)).1, h]
    · simp [hd]
  have hsupport : p.support = Finset.Icc 1 (2 ^ n) := by
    ext d
    rw [mem_support_iff, Finset.mem_Icc, ← norm_ne_zero_iff, hcoeff]
    split_ifs <;> simp_all
  change p.sum _ = _
  rw [Polynomial.sum, hsupport]
  calc
    (∑ d ∈ Finset.Icc 1 (2 ^ n : ℕ), if d = 0 then 0 else ‖p.coeff d‖) =
        ∑ _d ∈ Finset.Icc 1 (2 ^ n : ℕ), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have h := Finset.mem_Icc.mp hd
      have hd0 : d ≠ 0 := by omega
      simp [hd0, hcoeff, h]
    _ = _ := by simp [Nat.card_Icc]

private theorem main : ¬ ∃ C : ℝ, 0 < C ∧ ∀ p : Polynomial ℂ,
    p.sum (fun k a ↦ if k = 0 then 0 else ‖a‖) ≤
      C * sSup {r : ℝ | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ r = ‖p.eval z‖} := by
  rintro ⟨C, hC, h⟩
  have hinf := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨k, hk⟩ := (hinf.eventually_gt_atTop C).exists
  let n := 2 * k + 1
  let M : ℝ := 2 ^ (k + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hMsq : M ^ 2 = (2 : ℝ) ^ (n + 1) := by
    dsimp [M, n]
    rw [← pow_mul]
    congr 1
    omega
  let p := X * (pair n).1
  have hsup : sSup {r : ℝ | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ r = ‖p.eval z‖} ≤ M := by
    refine csSup_le ?_ ?_
    · exact ⟨‖p.eval 0‖, 0, by simp, rfl⟩
    rintro r ⟨z, hz, rfl⟩
    have henergy := energy n z hz
    have hsquare : ‖(pair n).1.eval z‖ ^ 2 ≤ M ^ 2 := by
      rw [hMsq]
      linarith [sq_nonneg ‖(pair n).2.eval z‖]
    have hnorm := (sq_le_sq₀ (norm_nonneg ((pair n).1.eval z)) hM.le).mp hsquare
    change ‖(X * (pair n).1).eval z‖ ≤ M
    rw [eval_mul, eval_X, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hnorm
  have hb := (h p).trans (mul_le_mul_of_nonneg_left hsup hC.le)
  change (X * (pair n).1).sum _ ≤ C * M at hb
  rw [truncated_sum] at hb
  have hsize : (2 : ℝ) ^ n = (2 : ℝ) ^ k * M := by
    dsimp [n, M]
    rw [← pow_add]
    congr 1
    omega
  rw [hsize, mul_le_mul_iff_left₀ hM] at hb
  exact hk.not_ge hb

end OMA.P_mo_426978

theorem OMA.solution : type_of% @OMA.S_mo_426978.main := OMA.P_mo_426978.main
