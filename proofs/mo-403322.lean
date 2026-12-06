import OMAStatements.S_mo_403322
import Mathlib

open Polynomial

theorem OMA.key (a b q d : ℚ) (hd : d^2 = a^2 - 4*(b-2*q)) {E : Type*} [Field E] [Algebra ℚ E]
    (z : E) (hz : aeval z (X^4 - C a * X^3 + C b * X^2 - C (q*a) * X + C (q^2) : ℚ[X]) = 0) :
    ∃ w : E, ∀ σ : E ≃ₐ[ℚ] E, σ z = z ∨ σ z = w := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast] at hz
  push_cast at hz
  have h1 : (((a+d)/2 : ℚ) : E) + (((a-d)/2 : ℚ) : E) = (a:E) := by
    rw [← Rat.cast_add]; congr 1; ring
  have h2 : (((a+d)/2 : ℚ) : E) * (((a-d)/2 : ℚ) : E) = (b:E) - 2*(q:E) := by
    have : (((a+d)/2) * ((a-d)/2) : ℚ) = b - 2*q := by linear_combination (-1/4 : ℚ) * hd
    rw [← Rat.cast_mul, this]; push_cast; ring
  have hf : (z^2 - (((a+d)/2 : ℚ) : E) * z + (q:E)) * (z^2 - (((a-d)/2 : ℚ) : E) * z + (q:E)) = 0 := by
    linear_combination hz - (z^3 + (q:E) * z) * h1 + z^2 * h2
  have main : ∀ y : ℚ, z^2 - (y:E) * z + (q:E) = 0 → ∃ w : E, ∀ σ : E ≃ₐ[ℚ] E, σ z = z ∨ σ z = w := by
    intro y hy
    refine ⟨(y:E) - z, fun σ => ?_⟩
    have hs := congrArg σ hy
    simp only [map_sub, map_add, map_mul, map_pow, map_ratCast, map_zero] at hs
    have : (σ z - z) * (σ z - ((y:E) - z)) = 0 := by linear_combination hs - hy
    rcases mul_eq_zero.mp this with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact sub_eq_zero.mp h
  rcases mul_eq_zero.mp hf with h | h
  · exact main _ h
  · exact main _ h

theorem OMA.solution : type_of% @OMA.S_mo_403322.main := by
  intro K L _ _ _ _ _ _ _ _ _ f _ _ _ q a b P hex z hz
  obtain ⟨d, hd⟩ := hex
  exact OMA.key a b q d hd z hz
