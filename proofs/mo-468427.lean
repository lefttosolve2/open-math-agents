import OMAStatements.S_mo_468427
import Mathlib

/-!
Proof of mo-468427. For `Re s > 2`, the L-series of `ζ` is `ζ(s)`, and the L-series of
`n ↦ n` at `s` is the L-series of `1` at `s - 1`, i.e. `ζ(s - 1)`, since `n / n^s = 1 / n^(s-1)`
for `n ≥ 1`. Both converge absolutely, so the product is the L-series of the Dirichlet
convolution `ζ * id = σ₁` (`ArithmeticFunction.zeta_mul_pow_eq_sigma`).
-/

open OMA.S_mo_468427 LSeries ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_468427.main := by
  intro s hs
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s - 1).re := by simp; linarith
  set fz : ℕ → ℂ := fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ) with hfz
  set fp : ℕ → ℂ := fun n => ((ArithmeticFunction.pow 1 n : ℕ) : ℂ) with hfp
  have hterm : term fp s = term 1 (s - 1) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [term_of_ne_zero hn, term_of_ne_zero hn]
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [hfp, ArithmeticFunction.pow_apply, pow_one, Pi.one_apply, false_and, hn,
        and_false, ↓reduceIte, one_ne_zero]
      rw [Complex.cpow_sub _ _ hn', Complex.cpow_one]
      push_cast
      field_simp
  have hLp : LSeries fp s = riemannZeta (s - 1) := by
    rw [← LSeries_one_eq_riemannZeta hs2]
    unfold LSeries
    rw [hterm]
  have hSp : LSeriesSummable fp s := by
    unfold LSeriesSummable
    rw [hterm]
    exact LSeriesSummable_one_iff.2 hs2
  have hSz : LSeriesSummable fz s := LSeriesSummable_zeta_iff.2 hs1
  have hLz : LSeries fz s = riemannZeta s := LSeries_zeta_eq_riemannZeta hs1
  have hconv : LSeries.convolution fz fp = fun n => ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) := by
    funext n
    rw [convolution_def, ← zeta_mul_pow_eq_sigma, ArithmeticFunction.mul_apply]
    push_cast
    rfl
  rw [← hLz, ← hLp, ← LSeries_convolution' hSz hSp, hconv]
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn]
