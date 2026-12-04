import OMAStatements.S_mo_48705
import Mathlib

open Polynomial

instance opus54_fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma opus54_not_cube (E : Type) [Field E] [Algebra (ZMod 7) E] (x : E)
    (hx : minpoly (ZMod 7) x = X ^ 2 - C 5) :
    ∀ b : IntermediateField.adjoin (ZMod 7) {x},
      b ^ 3 ≠ IntermediateField.AdjoinSimple.gen (ZMod 7) x := by
  intro b hb
  have hne : (X ^ 2 - C (5 : ZMod 7)) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have hint : IsIntegral (ZMod 7) x := by
    by_contra hni
    rw [minpoly.eq_zero hni] at hx
    exact hne hx.symm
  have hx2 : x ^ 2 = algebraMap (ZMod 7) E 5 := by
    have h0 := minpoly.aeval (ZMod 7) x
    rw [hx] at h0
    simp at h0
    linear_combination h0
  have hfr : Module.finrank (ZMod 7) (IntermediateField.adjoin (ZMod 7) {x}) = 2 := by
    rw [IntermediateField.adjoin.finrank hint, hx, natDegree_X_pow_sub_C]
  haveI : FiniteDimensional (ZMod 7) (IntermediateField.adjoin (ZMod 7) {x}) :=
    Module.finite_of_finrank_pos (by rw [hfr]; norm_num)
  haveI : Finite (IntermediateField.adjoin (ZMod 7) {x}) := Module.finite_of_finite (ZMod 7)
  letI : Fintype (IntermediateField.adjoin (ZMod 7) {x}) := Fintype.ofFinite _
  have hcard : Fintype.card (IntermediateField.adjoin (ZMod 7) {x}) = 49 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), hfr, ZMod.card]
    norm_num
  -- work in E via the coercion
  have hbE : ((b : E)) ^ 3 = x := by
    have := congrArg (fun y : IntermediateField.adjoin (ZMod 7) {x} => (y : E)) hb
    simpa using this
  have hb0 : b ≠ 0 := by
    intro h0
    have h0' : (b : E) = 0 := by rw [h0]; rfl
    have hx0 : x = 0 := by rw [← hbE, h0']; ring
    rw [hx0] at hx2
    have h5 : algebraMap (ZMod 7) E 5 = algebraMap (ZMod 7) E 0 := by rw [← hx2, map_zero]; ring
    have := (algebraMap (ZMod 7) E).injective h5
    exact absurd this (by decide)
  have h48 : b ^ 48 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one b hb0
    rw [hcard] at this
    exact this
  have h48E : ((b : E)) ^ 48 = 1 := by
    have := congrArg (fun y : IntermediateField.adjoin (ZMod 7) {x} => (y : E)) h48
    simpa using this
  have : ((b : E)) ^ 48 = algebraMap (ZMod 7) E (5 ^ 8) := by
    rw [show (48 : ℕ) = 3 * 16 from rfl, pow_mul, hbE, show (16 : ℕ) = 2 * 8 from rfl, pow_mul,
      hx2, map_pow]
  rw [h48E] at this
  have h1 : (1 : ZMod 7) = 5 ^ 8 := (algebraMap (ZMod 7) E).injective (by rw [map_one]; exact this)
  exact absurd h1 (by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  apply h 0 2
  have heq : (X ^ 6 + C (0 : ZMod 7) * X + C 2 : (ZMod 7)[X]) = X ^ (3 * 2) - C 5 := by
    have h25 : (C (2 : ZMod 7)) = - C 5 := by rw [← C_neg]; congr 1
    rw [h25]; simp; ring
  rw [heq]
  apply X_pow_mul_sub_C_irreducible
  · exact X_pow_sub_C_irreducible_of_prime Nat.prime_two (by decide)
  · intro E _ _ x hx
    exact X_pow_sub_C_irreducible_of_prime Nat.prime_three (opus54_not_cube E x hx)
