import OMAStatements.S_mo_434656
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Monic

-- Problem: Is this FFT algorithm known? (MathOverflow 434656)
-- Credit: @yhay81
-- x^n + s and x^n - s both divide P - Q and are coprime ((f - g) / (2s) = 1), so their product
-- x^(2n) - s^2 divides P - Q.

namespace OMA.P434656

open Polynomial

theorem dvd_of_mod (f P Q : ℂ[X]) (h : P %ₘ f = Q %ₘ f) : f ∣ P - Q := by
  refine ⟨P /ₘ f - Q /ₘ f, ?_⟩
  have h1 := modByMonic_add_div P f
  have h2 := modByMonic_add_div Q f
  calc P - Q = (P %ₘ f + f * (P /ₘ f)) - (Q %ₘ f + f * (Q /ₘ f)) := by rw [h1, h2]
    _ = f * (P /ₘ f - Q /ₘ f) := by rw [h]; ring

theorem sol :
    ∀ (n : ℕ) (s : ℂ), 0 < n → s ≠ 0 → ∀ P Q : ℂ[X],
      P %ₘ (X ^ n + C s) = Q %ₘ (X ^ n + C s) →
      P %ₘ (X ^ n - C s) = Q %ₘ (X ^ n - C s) →
      P %ₘ (X ^ (2 * n) - C (s ^ 2)) = Q %ₘ (X ^ (2 * n) - C (s ^ 2)) := by
  intro n s hn hs P Q h1 h2
  have hf := dvd_of_mod _ P Q h1
  have hg := dvd_of_mod _ P Q h2
  have hcop : IsCoprime (X ^ n + C s : ℂ[X]) (X ^ n - C s) := by
    refine ⟨C (1 / (2 * s)), -C (1 / (2 * s)), ?_⟩
    have : C (1 / (2 * s)) * (X ^ n + C s) + -C (1 / (2 * s)) * (X ^ n - C s)
        = C (1 / (2 * s) * (2 * s)) := by
      rw [C_mul, C_mul, C_ofNat]; ring
    rw [this, one_div, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hs), C_1]
  have hprod := hcop.mul_dvd hf hg
  have he : (X ^ n + C s) * (X ^ n - C s) = (X ^ (2 * n) - C (s ^ 2) : ℂ[X]) := by
    rw [C_pow]; ring
  rw [he] at hprod
  exact modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C _ (by omega)) hprod

end OMA.P434656

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := OMA.P434656.sol
