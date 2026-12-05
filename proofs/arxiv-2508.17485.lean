import OMAStatements.S_arxiv_2508_17485
import Mathlib

/-!
Constants: take a complex cube root w of 1 - z^3. Conversely, if x, y are nonzero, clear
denominators and apply Fermat's last theorem for polynomials (exponent 3): the numerator and the
common denominator are unit multiples of a common factor, so x is constant. If y = 0, then
x^3 = 1 and (a x)^3 + a^3 = 1 with a^3 = 1/2 reduces to the previous case.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17485.main := by
  have H : ∀ x y : RatFunc ℂ, x ≠ 0 → y ≠ 0 → x ^ 3 + y ^ 3 = 1 →
      ∃ z : ℂ, algebraMap ℂ (RatFunc ℂ) z = x := by
    intro x y hx hy h
    have hinj := RatFunc.algebraMap_injective ℂ
    have hnum : ∀ u : RatFunc ℂ, algebraMap ℂ[X] (RatFunc ℂ) u.num =
        u * algebraMap ℂ[X] (RatFunc ℂ) u.denom := by
      intro u
      have hd : algebraMap ℂ[X] (RatFunc ℂ) u.denom ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (RatFunc.denom_ne_zero u)
      have := RatFunc.num_div_denom u
      rwa [div_eq_iff hd] at this
    have ha : x.num * y.denom ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hx) (RatFunc.denom_ne_zero y)
    have hb : y.num * x.denom ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hy) (RatFunc.denom_ne_zero x)
    have hd : x.denom * y.denom ≠ 0 :=
      mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)
    have heq : (x.num * y.denom) ^ 3 + (y.num * x.denom) ^ 3 = (x.denom * y.denom) ^ 3 := by
      apply hinj
      simp only [map_add, map_pow, map_mul, hnum]
      linear_combination (algebraMap ℂ[X] (RatFunc ℂ) x.denom *
        algebraMap ℂ[X] (RatFunc ℂ) y.denom) ^ 3 * h
    have hax : algebraMap ℂ[X] (RatFunc ℂ) (x.num * y.denom) =
        x * algebraMap ℂ[X] (RatFunc ℂ) (x.denom * y.denom) := by
      simp only [map_mul, hnum]
      ring
    obtain ⟨e, a', b', d', ⟨ea, -, ed⟩, ua, -, ud⟩ :=
      fermatLastTheoremWith'_polynomial (k := ℂ) (n := 3) (by norm_num) (by norm_num)
        _ _ _ ha hb hd heq
    obtain ⟨α, -, rfl⟩ := Polynomial.isUnit_iff.mp ua
    obtain ⟨δ, hδ, rfl⟩ := Polynomial.isUnit_iff.mp ud
    rw [ea, ed] at hax
    rw [ed] at hd
    have he : algebraMap ℂ[X] (RatFunc ℂ) e ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (right_ne_zero_of_mul hd)
    have hCd : algebraMap ℂ[X] (RatFunc ℂ) (C δ) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (left_ne_zero_of_mul hd)
    rw [map_mul, map_mul, ← mul_assoc] at hax
    have h2 := mul_right_cancel₀ he hax
    refine ⟨α / δ, ?_⟩
    rw [map_div₀, IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) α,
      IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) δ, Polynomial.algebraMap_eq,
      div_eq_iff hCd]
    exact h2
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - z ^ 3) (n := 3) (by norm_num)
    refine ⟨algebraMap ℂ (RatFunc ℂ) w, ?_⟩
    rw [← map_pow, ← map_pow, ← map_add, hw]
    simp
  · rintro ⟨y, h⟩
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, map_zero]⟩
    by_cases hy : y = 0
    · subst hy
      have hx3 : x ^ 3 = 1 := by simpa using h
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((1 : ℂ) / 2) (n := 3) (by norm_num)
      have hα0 : α ≠ 0 := by
        rintro rfl
        norm_num at hα
      have hA : algebraMap ℂ (RatFunc ℂ) α ≠ 0 := by simpa using hα0
      obtain ⟨z, hz⟩ := H (algebraMap ℂ (RatFunc ℂ) α * x) (algebraMap ℂ (RatFunc ℂ) α)
        (mul_ne_zero hA hx) hA (by
          rw [mul_pow, ← map_pow, hα, hx3, mul_one, ← map_add]
          norm_num)
      refine ⟨z / α, ?_⟩
      rw [map_div₀, hz]
      exact mul_div_cancel_left₀ x hA
    · exact H x y hx hy h
