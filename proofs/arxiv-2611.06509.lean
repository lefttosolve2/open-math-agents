import OMAStatements.S_arxiv_2611_06509

open scoped Polynomial
open Finset

namespace OMA.S_arxiv_2611_06509

theorem regularPair_eval_zero {K : Type*} [Field K] (r : K) :
    (regularPair r).eval 0 = 1 := by
  simp [regularPair]

theorem cancel_pairFactor {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    (pairFactor RatFunc.X (RatFunc.C r))⁻¹ *
      algebraMap K[X] (RatFunc K) (regularPair r) = RatFunc.X / RatFunc.C r := by
  have hc : RatFunc.C r ≠ 0 := (map_ne_zero RatFunc.C).2 hr
  have hlinear :
      1 + (RatFunc.X : RatFunc K) * (RatFunc.C r)⁻¹ =
        (1 + RatFunc.X⁻¹ * RatFunc.C r) * (RatFunc.X / RatFunc.C r) := by
    field_simp [RatFunc.X_ne_zero, hc]
    ring
  have hmap : algebraMap K[X] (RatFunc K) (regularPair r) =
      pairFactor RatFunc.X (RatFunc.C r) * (RatFunc.X / RatFunc.C r) := by
    simp only [regularPair, map_mul, map_add, map_one, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, map_inv₀, pairFactor, hlinear, mul_assoc]
  have hregular : regularPair r ≠ 0 := by
    intro h
    have heval := regularPair_eval_zero r
    rw [h, Polynomial.eval_zero] at heval
    exact zero_ne_one heval
  have hpair : pairFactor RatFunc.X (RatFunc.C r) ≠ 0 := by
    intro h
    exact RatFunc.algebraMap_ne_zero hregular (by rw [hmap, h, zero_mul])
  rw [hmap, ← mul_assoc, inv_mul_cancel₀ hpair, one_mul]

end OMA.S_arxiv_2611_06509

open OMA.S_arxiv_2611_06509

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coefficient, pairFactor, inv_inv, mul_comm]
  · simp [regularDenominator, Polynomial.eval_prod, regularPair_eval_zero]
  · exact div_ne_zero (pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => hx i))
      (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  · rw [coefficient, regularDenominator, map_prod, ← prod_mul_distrib]
    calc
      _ = ∏ i, (RatFunc.X : RatFunc K) ^ 2 * RatFunc.C (x i ^ 2 / (a * b)) := by
        apply prod_congr rfl
        intro i _
        rw [map_mul, mul_inv, mul_mul_mul_comm,
          cancel_pairFactor _ (div_ne_zero ha (hx i)),
          cancel_pairFactor _ (div_ne_zero hb (hx i))]
        simp only [map_div₀, div_div_eq_mul_div, div_mul_div_comm, map_pow, map_mul]
        ring
      _ = _ := by
        rw [prod_mul_distrib, Fin.prod_const, ← map_prod RatFunc.C, prod_div_distrib,
          prod_pow, Fin.prod_const, mul_pow, ← pow_mul, mul_comm]
