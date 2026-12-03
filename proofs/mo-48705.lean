import OMAStatements.S_mo_48705
import Mathlib

open Polynomial IntermediateField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  have d1 : (-5 : ZMod 7) = 2 := by decide
  have d2 : ∀ b : ZMod 7, b ^ 2 ≠ 5 := by decide
  have d3 : (5 : ZMod 7) ^ 8 = 4 := by decide
  have d4 : (5 : ZMod 7) ≠ 0 := by decide
  have d5 : (4 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply h 0 2
  have hC : (C (2 : ZMod 7)) = -C 5 := by
    rw [← map_neg, d1]
  have e : (X ^ 6 + C (0 : ZMod 7) * X + C 2 : (ZMod 7)[X]) = X ^ (3 * 2) - C 5 := by
    rw [hC, map_zero, zero_mul, add_zero, sub_eq_add_neg]
  rw [e]
  have h5 : Irreducible (X ^ 2 - C (5 : ZMod 7)) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two d2
  apply X_pow_mul_sub_C_irreducible h5
  intro E _ _ x hx
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
  intro b hb
  have hint : IsIntegral (ZMod 7) x := by
    by_contra hni
    rw [minpoly.eq_zero hni] at hx
    have := congrArg natDegree hx
    rw [natDegree_X_pow_sub_C] at this
    simp at this
  have hfr : Module.finrank (ZMod 7) (ZMod 7)⟮x⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank hint, hx, natDegree_X_pow_sub_C]
  have : FiniteDimensional (ZMod 7) (ZMod 7)⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : Finite (ZMod 7)⟮x⟯ := Module.finite_of_finite (ZMod 7)
  letI := Fintype.ofFinite (ZMod 7)⟮x⟯
  have hcard : Fintype.card (ZMod 7)⟮x⟯ = 49 := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod 7), hfr, Nat.card_zmod]; norm_num
  have hgen : (AdjoinSimple.gen (ZMod 7) x) ^ 2 = algebraMap (ZMod 7) (ZMod 7)⟮x⟯ 5 := by
    apply Subtype.ext
    have h1 := minpoly.aeval (ZMod 7) x
    rw [hx] at h1
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h1
    simpa using h1
  have hb6 : b ^ 6 = algebraMap (ZMod 7) (ZMod 7)⟮x⟯ 5 := by
    rw [show 6 = 3 * 2 from rfl, pow_mul, hb, hgen]
  have hb0 : b ≠ 0 := by
    rintro rfl
    have h5 : algebraMap (ZMod 7) (ZMod 7)⟮x⟯ 5 = algebraMap (ZMod 7) (ZMod 7)⟮x⟯ 0 := by
      rw [← hb6, map_zero]; simp
    exact d4 ((algebraMap (ZMod 7) (ZMod 7)⟮x⟯).injective h5)
  have h48 := FiniteField.pow_card_sub_one_eq_one b hb0
  rw [hcard] at h48
  have h48' : b ^ 48 = algebraMap (ZMod 7) (ZMod 7)⟮x⟯ ((5 : ZMod 7) ^ 8) := by
    rw [show 48 = 6 * 8 from rfl, pow_mul, hb6, map_pow]
  rw [h48', d3] at h48
  exact d5 ((algebraMap (ZMod 7) (ZMod 7)⟮x⟯).injective (h48.trans (map_one _).symm))
