import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace TernaryObstructions
open Real

private theorem log_trial_size {n u v : ℕ} (hu : 16 ≤ u) (hv : v ≤ u^2)
    (h : n < 125*((4*u+2*v+1)*primorial (2*u+1))^2) :
    log n ≤ 8*(u:ℝ) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  have hfac : 4*u+2*v+1 ≤ 7*u^2 := by nlinarith [Nat.one_le_pow 2 u (by omega)]
  have hboard : n ≤ 125*((7*u^2)*4^(2*u+1))^2 :=
    h.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul hfac (primorial_le_four_pow _)) 2))
  have hre : (n:ℝ) ≤ 125*((7*(u:ℝ)^2)*4^(2*u+1))^2 := by exact_mod_cast hboard
  have up : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have cast : 16 ≤ (u:ℝ) := by exact_mod_cast hu
  have logPower {a : ℝ} {b : ℕ} (ha : 0<a) (bound : a≤2^b) : log a ≤ b*(7/10 : ℝ) := by
    have step := log_le_log ha bound
    rw [log_pow] at step
    exact step.trans (mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity))
  have l125 := logPower (a:=125) (b:=7) (by norm_num) (by norm_num)
  have l7 := logPower (a:=7) (b:=3) (by norm_num) (by norm_num)
  have l4 := logPower (a:=4) (b:=2) (by norm_num) (by norm_num)
  norm_num1 at l125 l7 l4
  have lu := log_le_sub_one_of_pos (by positivity : 0<(u:ℝ)/4)
  rw [log_div up.ne' (by norm_num)] at lu
  have l := log_le_log (by exact_mod_cast hn) hre
  rw [log_mul (by norm_num) (by positivity),log_pow,
      log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_pow] at l
  push_cast at l
  nlinarith only [l,l125,l7,l4,cast,lu,
    mul_le_mul_of_nonneg_left l4 (by positivity : 0≤2*(u:ℝ)+1)]

/-- Invert dyadic trials of length 2^(B*t) and cutoff 2^(A*t).
The equality A*X=B*Y determines the powers in the inverse bound. -/
theorem dyadic_sieve_ratio {n k A B C X Y : ℕ} (cut : 4≤A) (positive : 0<B)
    (span : B≤2*A) (threshold : 0<C) (ratio : A*X=B*Y)
    (sieve : ∀ t : ℕ, 1≤t → C*k < 2^(B*t) →
      n < 125*((4*2^(A*t)+2*2^(B*t)+1)*primorial (2*2^(A*t)+1))^2) :
    (log n)^X ≤ ((8^X*2^(A*X)*C^Y:ℕ):ℝ)*(k+1:ℝ)^Y := by
  have existsTrial : ∃ j : ℕ, C*k < 2^(B*(j+1)) := by
    refine ⟨C*k, Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) ?_)⟩
    have h := Nat.mul_le_mul_right (C*k+1) (show 1≤B by omega)
    omega
  let j := Nat.find existsTrial
  have hit : C*k < 2^(B*(j+1)) := Nat.find_spec existsTrial
  have preceding : 2^(B*j) ≤ C*(k+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    by_cases zero : j=0
    · rw [zero]; simp; omega
    · have pred := Nat.find_min existsTrial (show j-1 < j by omega)
      change ¬ C*k < 2^(B*(j-1+1)) at pred
      rw [Nat.sub_add_cancel (by omega)] at pred
      omega
  have grow : 2^(B*(j+1)) ≤ (2^(A*(j+1)))^2 := by
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (j+1) span
  have low : 16 ≤ 2^(A*(j+1)) := by
    apply Nat.pow_le_pow_right (by decide : 0<2) (i:=4)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have l := log_trial_size low grow (sieve (j+1) (by omega) hit)
  have powers : (2^(A*(j+1)))^X = 2^(A*X)*(2^(B*j))^Y := by
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    have same := congrArg (fun v => v*j) ratio
    nlinarith only [same]
  have upper : (2^(A*(j+1)))^X ≤ 2^(A*X)*(C*(k+1))^Y := by
    rw [powers]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left preceding Y)
  have realUpper : ((2:ℝ)^(A*(j+1)))^X ≤ 2^(A*X)*((C:ℝ)*(k+1))^Y := by exact_mod_cast upper
  push_cast at l ⊢
  calc
    (log n)^X ≤ (8*(2:ℝ)^(A*(j+1)))^X := pow_le_pow_left₀ (log_natCast_nonneg n) l X
    _ = 8^X*((2:ℝ)^(A*(j+1)))^X := mul_pow ..
    _ ≤ _ := by rw [mul_pow] at realUpper; linarith only [mul_le_mul_of_nonneg_left realUpper (by positivity : 0≤(8:ℝ)^X)]

/-- The trial length for the (4t,6t) window is the three-halves power of its cutoff. -/
theorem dyadic_sieve_power_inverse {n k : ℕ}
    (sieve : ∀ t : ℕ, 1≤t → 10*k < 2^(6*t) →
      n < 125*((4*2^(4*t)+2*2^(6*t)+1)*primorial (2*2^(4*t)+1))^2) :
    (log n)^3 ≤ 209715200*(k+1:ℝ)^2 := by
  have h := dyadic_sieve_ratio (X:=3) (Y:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) sieve
  norm_num at h
  exact h

/-- The obstruction count is at least a constant times the three-halves power
of the natural logarithm, with an explicit constant for every input. -/
theorem dyadic_sieve_card_lower {n k : ℕ}
    (sieve : ∀ t : ℕ, 1≤t → 10*k < 2^(6*t) →
      n < 125*((4*2^(4*t)+2*2^(6*t)+1)*primorial (2*2^(4*t)+1))^2) :
    log n * √(log n) / 14482 - 1 ≤ (k:ℝ) := by
  have cubic := dyadic_sieve_power_inverse sieve
  have sq : (log n*√(log n))^2 ≤ (14482*((k:ℝ)+1))^2 := calc
    (log n*√(log n))^2 = (log n)^3 := by rw [mul_pow,sq_sqrt (log_natCast_nonneg n)]; ring
    _ ≤ _ := cubic.trans (by nlinarith only [sq_nonneg ((k:ℝ)+1)])
  have root := le_of_sq_le_sq sq (by positivity : 0 ≤ 14482*((k:ℝ)+1))
  linarith

/-- The finer reciprocal-prime window (10t,16t) gives the exponent 8/5. -/
theorem dyadic_sieve_eight_fifths {n k : ℕ}
    (sieve : ∀ t : ℕ, 1≤t → 50*k < 2^(16*t) →
      n < 125*((4*2^(10*t)+2*2^(16*t)+1)*primorial (2*2^(10*t)+1))^2) :
    (log n)^8 ≤ (2:ℝ)^104*50^5*(k+1:ℝ)^5 := by
  have h := dyadic_sieve_ratio (X:=8) (Y:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) sieve
  norm_num at h ⊢
  exact h

/-- The effective prime count in the (10t,16t) window, in terms of the input. -/
theorem dyadic_sieve_eight_fifths_lower {n k : ℕ}
    (sieve : ∀ t : ℕ, 1≤t → 50*k < 2^(16*t) →
      n < 125*((4*2^(10*t)+2*2^(16*t)+1)*primorial (2*2^(10*t)+1))^2) :
    (log n)^(8/5:ℝ)/104857600 - 1 ≤ (k:ℝ) := by
  have p : ((log n)^(8/5:ℝ))^5 ≤ (104857600*((k:ℝ)+1))^5 := calc
    ((log n)^(8/5:ℝ))^5 = (log n)^8 := by
      rw [←rpow_mul_natCast (log_natCast_nonneg n)]
      norm_num
    _ ≤ _ := (dyadic_sieve_eight_fifths sieve).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have root := le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0)
    (by positivity : 0 ≤ 104857600*((k:ℝ)+1)) p
  linarith

end TernaryObstructions
