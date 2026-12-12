import OMAReductions.R_OeisA111291_colton_conjecture_R1_H4_R1
import Mathlib

/-!
# Reduction of Dusart's lower bound `x / (log x - 1) ≤ π(x)` (`5393 ≤ x`)

Partial summation (`Chebyshev.primeCounting_eq_theta_div_log_add_integral`) transfers a
one-sided explicit bound for Chebyshev's `ϑ` above `T = 5000000` to the desired lower
estimate on `π(x)`. Above `5000000`, the Abel integrand dominates the derivative of the
comparison function `t / (log t - 1) - t / log t + t / (5 * (log t)^3)`. Below `5000000`,
monotonicity of `t / (log t - 1)` and constancy of `π` between primes reduce the real
inequality to finite checks at `k + 1` where `k + 1` is prime (plus `k = 4999999`).
-/

namespace OMA.R_OeisA111291_colton_conjecture_R1_H4_R1_H1_R2

open Real MeasureTheory Set

private lemma log_ge_three {x : ℝ} (hx : 5393 ≤ x) : 3 ≤ log x := by
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5)
    (show (2 : ℝ) ^ 5 ≤ x by norm_num; linarith)
  rw [Real.log_pow] at hl
  norm_num1 at hl
  linarith [Real.log_two_gt_d9]

private lemma frac_mono {x y : ℝ} (hx : 5393 ≤ x) (hxy : x ≤ y) :
    x / (log x - 1) ≤ y / (log y - 1) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have lx := log_ge_three hx
  have ly := log_ge_three (hx.trans hxy)
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  have diff := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [Real.log_div yp.ne' xp.ne'] at diff
  have upper : (log y - log x + 1) * x ≤ y := by
    apply (le_div_iff₀ xp).mp
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ log x - 2 by linarith)]

private lemma finite_all
    (hfin : ∀ k : ℕ, 5393 ≤ k → k < 5000000 → (k + 1).Prime ∨ k = 4999999 →
      ((k + 1 : ℕ) : ℝ) ≤ (k.primeCounting : ℝ) * (log (k + 1 : ℕ) - 1)) :
    ∀ d k : ℕ, 5393 ≤ k → k + d = 4999999 →
      ((k + 1 : ℕ) : ℝ) ≤ (k.primeCounting : ℝ) * (log (k + 1 : ℕ) - 1) := by
  intro d
  induction d with
  | zero =>
    intro k hk hkd
    have hk_eq : k = 4999999 := by omega
    exact hfin k hk (by omega) (Or.inr hk_eq)
  | succ d ih =>
    intro k hk hkd
    by_cases hp : (k + 1).Prime
    · exact hfin k hk (by omega) (Or.inl hp)
    · have ih' := ih (k + 1) (by omega) (by omega)
      have hpc : (k + 1).primeCounting = k.primeCounting := by
        change Nat.count Nat.Prime (k + 1 + 1) = Nat.count Nat.Prime (k + 1)
        exact Nat.count_succ_eq_count_iff.mpr hp
      rw [hpc] at ih'
      have h5393_1 : (5393 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5393 ≤ k + 1)
      have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
      have hl1 : 0 < log ((k + 1 : ℕ) : ℝ) - 1 := by linarith [log_ge_three h5393_1]
      have hl2 : 0 < log ((k + 2 : ℕ) : ℝ) - 1 := by linarith [log_ge_three (h5393_1.trans hle)]
      have hdiv2 : ((k + 2 : ℕ) : ℝ) / (log ((k + 2 : ℕ) : ℝ) - 1) ≤ (k.primeCounting : ℝ) :=
        (div_le_iff₀ hl2).mpr ih'
      have hdiv1 : ((k + 1 : ℕ) : ℝ) / (log ((k + 1 : ℕ) : ℝ) - 1) ≤ (k.primeCounting : ℝ) :=
        (frac_mono h5393_1 hle).trans hdiv2
      exact (div_le_iff₀ hl1).mp hdiv1

private lemma log_large {t : ℝ} (ht : 5000000 ≤ t) : 14 ≤ log t := by
  apply (le_log_iff_exp_le (by linarith)).2
  calc
    exp 14 = exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ) ^ 14 := by gcongr; exact exp_one_lt_three.le
    _ ≤ t := by norm_num; linarith

private lemma slope_lower {L : ℝ} (h : 14 ≤ L) :
    1 / (L - 1) - 1 / (L - 1) ^ 2 - 1 / L + 1 / L ^ 2 + 1 / (5 * L ^ 3) - 3 / (5 * L ^ 4) ≤
      1 / L ^ 2 - 1 / (5 * L ^ 4) := by
  generalize he : L - 1 = D
  have hD : 0 < D := by linarith
  have hL : 0 < L := by linarith
  field_simp
  rw [← he]
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le h
  rw [← sub_nonneg]
  ring_nf
  positivity

private lemma model_deriv (t : ℝ) (ht : 5000000 ≤ t) :
    HasDerivAt (fun x : ℝ => x / (log x - 1) - x / log x + x / (5 * (log x) ^ 3))
      (1 / (log t - 1) - 1 / (log t - 1) ^ 2 - 1 / log t + 1 / (log t) ^ 2 +
        1 / (5 * (log t) ^ 3) - 3 / (5 * (log t) ^ 4)) t := by
  have hl := log_large ht
  have ht0 : t ≠ 0 := by linarith
  have hl0 : log t ≠ 0 := by linarith
  have hk : log t - 1 ≠ 0 := by linarith
  have l := hasDerivAt_log ht0
  have d := hasDerivAt_id t
  have der := ((d.div (l.sub_const 1) hk).sub (d.div l hl0)).add
    (d.div ((l.pow 3).const_mul 5) (mul_ne_zero (by norm_num) (pow_ne_zero _ hl0)))
  apply der.congr_deriv
  dsimp
  field_simp
  ring

private theorem transfer_large
    (anch : let T : ℝ := 5000000
      T / (log T - 1) - T / log T + T / (5 * (log T) ^ 3) ≤
        (Nat.primeCounting 5000000 : ℝ) - Chebyshev.theta T / log T)
    (bound : ∀ t : ℝ, 5000000 ≤ t → t - t / (5 * (log t) ^ 2) ≤ Chebyshev.theta t)
    (x : ℝ) (hx : 5000000 ≤ x) :
    x / (log x - 1) ≤ (⌊x⌋₊.primeCounting : ℝ) := by
  let T : ℝ := 5000000
  let v := fun t : ℝ => Chebyshev.theta t / (t * (log t) ^ 2)
  let G := fun t : ℝ => t / (log t - 1) - t / log t + t / (5 * (log t) ^ 3)
  let g := fun t : ℝ =>
    1 / (log t - 1) - 1 / (log t - 1) ^ 2 - 1 / log t + 1 / (log t) ^ 2 +
      1 / (5 * (log t) ^ 3) - 3 / (5 * (log t) ^ 4)
  have vi (y : ℝ) (hy2 : 2 ≤ y) : IntervalIntegrable v volume 2 y := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hy2).2
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq y).mono_set Ioc_subset_Icc_self
  have ht2 : (2 : ℝ) ≤ T := by norm_num [T]
  have hT := vi T ht2
  have hx2 : 2 ≤ x := ht2.trans hx
  have vx := hT.symm.trans (vi x hx2)
  have hgc : ContinuousOn g (uIcc T x) := by
    rw [uIcc_of_le hx]
    intro t ht
    have htT : 5000000 ≤ t := ht.1
    have hlog := log_large htT
    have ht0 : t ≠ 0 := by linarith
    have hl0 : log t ≠ 0 := by linarith
    have hd0 : log t - 1 ≠ 0 := by linarith
    dsimp only [g]
    fun_prop (disch := first | positivity | assumption)
  have gi := hgc.intervalIntegrable (μ := volume)
  have hmono : (∫ t in T..x, g t) ≤ ∫ t in T..x, v t := by
    apply intervalIntegral.integral_mono_on hx gi vx
    intro t ht
    have htT : 5000000 ≤ t := ht.1
    have t0 : 0 < t := by linarith
    have hlog := log_large htT
    have l0 : 0 < log t := by linarith
    calc
      g t ≤ 1 / (log t) ^ 2 - 1 / (5 * (log t) ^ 4) := slope_lower hlog
      _ = (t - t / (5 * (log t) ^ 2)) / (t * (log t) ^ 2) := by field_simp
      _ ≤ v t := div_le_div_of_nonneg_right (bound t htT) (by positivity)
  have ftc : (∫ t in T..x, g t) = G x - G T := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ gi
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact model_deriv t ht.1
  rw [ftc] at hmono
  have hsum := intervalIntegral.integral_add_adjacent_intervals hT vx
  have hbase := Chebyshev.primeCounting_eq_theta_div_log_add_integral ht2
  have htop := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  have hf : ⌊T⌋₊ = 5000000 := Nat.floor_natCast 5000000
  rw [hf] at hbase
  change (Nat.primeCounting 5000000 : ℝ) = Chebyshev.theta T / log T + ∫ t in (2 : ℝ)..T, v t at hbase
  change (⌊x⌋₊.primeCounting : ℝ) = Chebyshev.theta x / log x + ∫ t in (2 : ℝ)..x, v t at htop
  change G T ≤ (Nat.primeCounting 5000000 : ℝ) - Chebyshev.theta T / log T at anch
  have l0 := log_large hx
  have hlog : 0 < log x := by linarith
  have he : x / log x - x / (5 * (log x) ^ 3) ≤ Chebyshev.theta x / log x := by
    calc
      x / log x - x / (5 * (log x) ^ 3) = (x - x / (5 * (log x) ^ 2)) / log x := by
        field_simp
      _ ≤ Chebyshev.theta x / log x := div_le_div_of_nonneg_right (bound x hx) hlog.le
  dsimp only [G] at hmono anch ⊢
  linarith

/-- Finite verification at jump endpoints `k + 1` where `k + 1` is prime, plus `k = 4999999`. -/
def H1 : Prop :=
  ∀ k : ℕ, 5393 ≤ k → k < 5000000 → (k + 1).Prime ∨ k = 4999999 →
    ((k + 1 : ℕ) : ℝ) ≤ (k.primeCounting : ℝ) * (Real.log (k + 1 : ℕ) - 1)

/-- Partial-summation anchor at `T = 5000000`. -/
def H2 : Prop :=
  let T : ℝ := 5000000
  T / (Real.log T - 1) - T / Real.log T + T / (5 * (Real.log T) ^ 3) ≤
    (Nat.primeCounting 5000000 : ℝ) - Chebyshev.theta T / Real.log T

/-- Lower half of Dusart (2018), Theorem 4.2, with `k = 2` and `η = 0.2`. -/
def H3 : Prop :=
  ∀ t : ℝ, 5000000 ≤ t → t - t / (5 * (Real.log t) ^ 2) ≤ Chebyshev.theta t

theorem main : H1 → H2 → H3 → OMA.R_OeisA111291_colton_conjecture_R1_H4_R1.H1 := by
  intro hfin hanch htheta x hx
  by_cases hsmall : x < 5000000
  · let k : ℕ := ⌊x⌋₊
    have hk_ge : 5393 ≤ k := Nat.le_floor (by exact_mod_cast hx)
    have hk_lt : k < 5000000 := Nat.floor_lt' (by norm_num) |>.mpr hsmall
    have hfin_k := finite_all hfin (4999999 - k) k hk_ge (by omega)
    have h5393_1 : (5393 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5393 ≤ k + 1)
    have hl : 0 < log ((k + 1 : ℕ) : ℝ) - 1 := by linarith [log_ge_three h5393_1]
    have hbound : ((k + 1 : ℕ) : ℝ) / (log ((k + 1 : ℕ) : ℝ) - 1) ≤ (k.primeCounting : ℝ) :=
      (div_le_iff₀ hl).mpr hfin_k
    have hxk : x ≤ ((k + 1 : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one x
      push_cast
      linarith
    exact (frac_mono hx hxk).trans hbound
  · exact transfer_large hanch htheta x (le_of_not_gt hsmall)

end OMA.R_OeisA111291_colton_conjecture_R1_H4_R1_H1_R2
