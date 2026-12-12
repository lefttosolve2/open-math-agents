import OMAStatements.S_mo_328156
import Mathlib

/-!
Part 1 is unfolding of the jet definitions. Part 2 is Euclidean division by a monic
polynomial (existence from `modByMonic_add_div`, uniqueness from `div_modByMonic_unique`).
Part 3 uses the explicit Bezout pair `U = C (pInv * nInv) * X`, `V = -C pInv`.
Part 4 is a direct computation with the Jacobian pair.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_328156.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K _ f hf
    exact ⟨hf.1, Or.inr (Or.inr hf.2)⟩
  · intro K _ _
    refine ⟨⟨rfl, Or.inl ?_⟩, ?_, ⟨rfl, Or.inr (Or.inl ?_)⟩, ?_⟩
    · show (-1 : K) ≠ 0
      exact neg_ne_zero.mpr one_ne_zero
    · intro h
      exact h.2 rfl
    · show (-1 : K) ≠ 0
      exact neg_ne_zero.mpr one_ne_zero
    · intro h
      exact h.2 rfl
  · intro A _ _ f hf _ g
    refine ⟨(g %ₘ f, g /ₘ f), ⟨(modByMonic_add_div g f).symm, degree_modByMonic_lt g hf⟩, ?_⟩
    rintro ⟨r, q⟩ ⟨h1, h2⟩
    obtain ⟨hq, hr⟩ := div_modByMonic_unique q r hf ⟨h1.symm, h2⟩
    exact Prod.ext hr.symm hq.symm
  · intro R _ n hn p nInv pInv h1 h2
    refine ⟨C (pInv * nInv) * X, -C pInv, ?_⟩
    unfold OMA.S_mo_328156.eisensteinDerivPoly OMA.S_mo_328156.eisensteinPoly
    have hX : (X : R[X]) * X ^ (n - 1) = X ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have e1 : (C (pInv * nInv) : R[X]) * C (n : R) = C pInv := by
      rw [← C_mul, mul_assoc, h1, mul_one]
    have e2 : (C pInv : R[X]) * C p = 1 := by
      rw [← C_mul, h2, C_1]
    linear_combination (X ^ n) * e1 + e2 + C (pInv * nInv) * C (n : R) * hX
  · intro K _ n hn
    refine ⟨fun x => Or.inl ?_, ?_, ?_⟩
    · show (-1 : K) ≠ 0
      exact neg_ne_zero.mpr one_ne_zero
    · show (n : K) * 0 ^ (n - 1) = 0
      rw [zero_pow (by omega), mul_zero]
    · intro h x
      show (n : K) * x ^ (n - 1) = 0
      rw [h, zero_mul]
