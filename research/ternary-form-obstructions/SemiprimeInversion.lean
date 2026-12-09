import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Real
namespace TernaryObstructions

private theorem trial_factor_le {M : ℕ} (hM : 8≤M) :
    4*M+2*M^2+1 ≤ 2^M := by
  induction M, hM using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith [Nat.mul_le_mul hm hm]

private theorem log_trial_bound {n M : ℕ} (hM : 8≤M)
    (h : n < 125*((4*M+2*M^2+1)*primorial (2*M+1))^2) : log n ≤ 8*(M:ℝ) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  have nb : n ≤ 2^(10*M+11) := calc
    n ≤ 2^7*(2^M*(2^2)^(2*M+1))^2 := h.le.trans <|
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left
        (Nat.mul_le_mul (trial_factor_le hM) (primorial_le_four_pow _)) 2)
    _ = _ := by rw [←pow_mul,←pow_add,←pow_mul,←pow_add]; congr 1; omega
  have realNb : (n:ℝ) ≤ 2^(10*M+11) := by exact_mod_cast nb
  have ln := log_le_log (by exact_mod_cast hn) realNb
  rw [log_pow] at ln
  push_cast at ln
  have c : (8:ℝ) ≤ M := by exact_mod_cast hM
  nlinarith only [ln,c,mul_le_mul_of_nonneg_left (show log 2≤7/10 by linarith [log_two_lt_d9])
    (by positivity : 0≤10*(M:ℝ)+11)]

private theorem count_lower {M : ℕ} (hM : 32≤M) :
    (M:ℝ)/2 ≤ (M.primeCounting:ℝ)*log M := by
  have c : (32:ℝ) ≤ M := by exact_mod_cast hM
  have pos := log_pos (show (1:ℝ)<M by linarith)
  have count := (div_le_iff₀ pos).mp (Chebyshev.pi_ge M)
  have l8 : log 8 ≤ 21/10 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num1
    linarith [log_two_lt_d9]
  have cap := log_le_sub_one_of_pos (show (0:ℝ) < (M+1:ℝ)/8 by positivity)
  rw [log_div (by positivity) (by norm_num)] at cap
  have low : (11/16:ℝ)≤log 2 := by linarith [log_two_gt_d9]
  nlinarith only [count,cap,l8,c,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg M)]

/-- The square of the prime count is bounded by twice the number of unordered
pairs of primes allowing the two factors to coincide. -/
private theorem prime_count_sq_le {q k : ℕ} (h : Nat.choose (q+1) 2 ≤ k) :
    q^2 ≤ 2*k := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel] at h
  rw [Nat.add_mul,one_mul,←sq] at h
  by_cases hz : q=0
  · simp [hz]
  · omega

/-- Taking M equal to the integer part of log n / 9 turns a bounded trial
into an explicit lower bound for the actual number of obstruction primes. -/
theorem semiprime_gap_count_lower {n k : ℕ} (large : 288≤log n)
    (sieve : ∀ M : ℕ, 1≤M → k < Nat.choose (M.primeCounting+1) 2 →
      n < 125*((4*M+2*M^2+1)*primorial (2*M+1))^2) :
    (log n)^2 ≤ 800*(k:ℝ)*(log (log n))^2 := by
  let M := ⌊log n / 9⌋₊
  have lower : 32≤M := Nat.le_floor (by norm_num; linarith)
  have upper : (M:ℝ)≤log n/9 := Nat.floor_le (by positivity)
  have close : log n/9 < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have count : Nat.choose (M.primeCounting+1) 2 ≤ k := by
    by_contra! more
    have bound := log_trial_bound (by omega : 8≤M) (sieve M (by omega) more)
    linarith
  have sq : (M.primeCounting:ℝ)^2 ≤ 2*(k:ℝ) := by exact_mod_cast prime_count_sq_le count
  have up : log M ≤ log (log n) := log_le_log (by exact_mod_cast (show 0<M by omega))
    (by linarith)
  have qr := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg M.primeCounting)
  have lowerM := count_lower lower
  have lin : log n ≤ 20*(M.primeCounting:ℝ)*log (log n) := by linarith
  have step := pow_le_pow_left₀ (log_natCast_nonneg n) lin 2
  nlinarith only [step,mul_le_mul_of_nonneg_right sq (sq_nonneg (log (log n)))]

/-- A regularized form of the inverse bound that applies to every input.
All logarithms are natural. -/
theorem semiprime_gap_uniform_lower {n k : ℕ}
    (sieve : ∀ M : ℕ, 1≤M → k < Nat.choose (M.primeCounting+1) 2 →
      n < 125*((4*M+2*M^2+1)*primorial (2*M+1))^2) :
    (log n / (64*(1+log (1+log n))))^2 ≤ (k:ℝ)+1 := by
  let L := log (n:ℝ)
  let D := 1+log (1+L)
  have non : 0≤L := log_natCast_nonneg n
  have dh : 1≤D := by dsimp [D]; linarith [log_nonneg (show 1≤1+L by linarith)]
  change (L/(64*D))^2 ≤ (k:ℝ)+1
  rw [div_pow, div_le_iff₀ (by positivity)]
  by_cases big : 288≤L
  · have cap := semiprime_gap_count_lower big sieve
    change L^2 ≤ 800*(k:ℝ)*(log L)^2 at cap
    have ld : log L ≤ D := by
      have := log_le_log (by linarith : 0<L) (show L≤1+L by linarith)
      dsimp [D]; linarith
    have sq := pow_le_pow_left₀ (log_nonneg (by linarith : 1≤L)) ld 2
    calc L^2 ≤ 800*(k:ℝ)*(log L)^2 := cap
      _ ≤ 800*(k:ℝ)*D^2 := mul_le_mul_of_nonneg_left sq (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg D, mul_nonneg (Nat.cast_nonneg k) (sq_nonneg D)]
  · have sm : L≤64*D := by
      by_cases low : L≤64
      · linarith
      · have l64 : 4≤log 64 := by
          rw [show (64:ℝ)=2^6 by norm_num,log_pow]
          norm_num1
          linarith [log_two_gt_d9]
        have hb := log_le_log (by norm_num : (0:ℝ)<64) (show 64≤1+L by linarith)
        dsimp [D]
        linarith
    have hh := pow_le_pow_left₀ non sm 2
    nlinarith only [hh, mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (64*D))]

end TernaryObstructions
