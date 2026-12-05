import OMAStatements.S_arxiv_2508_17485
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17485.main := by
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - z ^ 3) (n := 3) (by norm_num)
    refine ⟨algebraMap ℂ (RatFunc ℂ) w, ?_⟩
    rw [← map_pow, ← map_pow, ← map_add, hw]
    simp
  · rintro ⟨y, hxy⟩
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) x
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) y
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have hinj : Function.Injective (algebraMap ℂ[X] (RatFunc ℂ)) := IsFractionRing.injective _ _
    have hQ : algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 := fun h => hq0 (hinj (by rw [h, map_zero]))
    have hS : algebraMap ℂ[X] (RatFunc ℂ) s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
    have heq : (p * s) ^ 3 + (r * q) ^ 3 = (q * s) ^ 3 := by
      apply hinj
      simp only [map_add, map_mul, map_pow]
      field_simp at hxy
      linear_combination hxy
    by_cases hp : p = 0
    · exact ⟨0, by simp [hp]⟩
    by_cases hr : r = 0
    · have hx3 : (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) ^ 3 = 1 := by
        simpa [hr] using hxy
      have hint : IsIntegral ℂ (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) :=
        ⟨X ^ 3 - C 1, monic_X_pow_sub_C 1 (by norm_num), by simp [hx3]⟩
      have hdeg := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hint)
      exact minpoly.mem_range_of_degree_eq_one ℂ _ hdeg
    · obtain ⟨d, a', b', c', ⟨ha, hb, hc⟩, ha', hb', hc'⟩ :=
        fermatLastTheoremWith'_polynomial (k := ℂ) (n := 3) le_rfl (by norm_num)
          (p * s) (r * q) (q * s)
          (mul_ne_zero hp hs0) (mul_ne_zero hr hq0) (mul_ne_zero hq0 hs0) heq
      obtain ⟨α, hα, rfl⟩ := Polynomial.isUnit_iff.1 ha'
      obtain ⟨γ, hγ, rfl⟩ := Polynomial.isUnit_iff.1 hc'
      refine ⟨α / γ, ?_⟩
      have hd : d ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hc
        exact (mul_ne_zero hq0 hs0) hc
      have hD : algebraMap ℂ[X] (RatFunc ℂ) d ≠ 0 := fun h => hd (hinj (by rw [h, map_zero]))
      have h1 : algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
          = algebraMap ℂ[X] (RatFunc ℂ) (p * s) / algebraMap ℂ[X] (RatFunc ℂ) (q * s) := by
        rw [map_mul, map_mul, mul_div_mul_right _ _ hS]
      rw [h1, ha, hc, map_mul, map_mul, mul_div_mul_right _ _ hD, map_div₀]
      simp [RatFunc.algebraMap_eq_C]
