import FormalConjectures.OEIS.«105751»

-- SPDX-License-Identifier: Apache-2.0
-- Original proof by @eitanteperman, with pairing by @B221393 and simplifications by @science-prince.

/-! Pair the Gaussian factors modulo the prime. If the imaginary part vanishes
as an integer, multiplying by the next factor gives the required nonzero term. -/

open Finset OeisA105751

theorem OMA.solution : type_of% @OeisA105751.prime_divides_some_term := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨m, hm⟩
  · exact ⟨4, by norm_num [a_4]⟩
  let g : ℕ → GaussianInt := fun k => ⟨1, k⟩
  have value n : a n = (∏ k ∈ range (n + 1), g k).im := by
    unfold a
    convert Int.floor_intCast (R := ℝ) (∏ k ∈ range (n + 1), g k).im using 1
    rw [GaussianInt.intCast_im, map_prod]
    simp [g, GaussianInt.toComplex_def]
  let z := ∏ k ∈ range p, g k
  have divisible : (p : ℤ) ∣ z.im := by
    conv_rhs =>
      dsimp [z]
      rw [hm, prod_range_succ', two_mul, prod_range_add,
        ← prod_range_reflect (fun k => g (m + k + 1)) m,
        show g 0 = 1 by rfl, mul_one, ← prod_mul_distrib]
    refine prod_induction _ (fun z : GaussianInt => (p : ℤ) ∣ z.im) ?_ (dvd_zero _) ?_
    · intro a b ha hb
      exact dvd_add (hb.mul_left _) (ha.mul_right _)
    · intro k hk
      have := mem_range.mp hk
      exact ⟨1, by simp [Zsqrtd.im_mul, g]; omega⟩
  by_cases h : z.im = 0
  · have hr : z.re ≠ 0 := fun e =>
      (prod_ne_zero_iff.2 (by simp [g, Zsqrtd.ext_iff]) : z ≠ 0) (Zsqrtd.ext e h)
    refine ⟨p, ?_⟩
    rw [value, prod_range_succ]
    change (z * g p).im ≠ 0 ∧ (p : ℤ) ∣ (z * g p).im
    simp [Zsqrtd.im_mul, g, h, hr, hp.ne_zero]
  · exact ⟨2 * m, by simpa [value, ← hm] using And.intro h divisible⟩
