import OMAStatements.S_arxiv_2611_06509
import Mathlib

/-!
Bar symmetry: pairFactor is invariant under u ↦ u⁻¹. The denominator evaluates to 1 at 0
factor by factor, and c is a quotient of nonzero elements. For the main identity, with
R = C r and X the variable, (1 + X R⁻¹) = X R⁻¹ (1 + X⁻¹ R), so each regular pair divided by
the matching pairFactor equals X * C r⁻¹; the product over the eight factors is C c * X ^ 8.
-/

open scoped Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx u q c
  have hX : (RatFunc.X : RatFunc K) * (RatFunc.X)⁻¹ = 1 := mul_inv_cancel₀ RatFunc.X_ne_zero
  have hL : ∀ r : K, r ≠ 0 →
      (OMA.S_arxiv_2611_06509.pairFactor (RatFunc.X : RatFunc K) (RatFunc.C r))⁻¹ *
        algebraMap K[X] (RatFunc K) (OMA.S_arxiv_2611_06509.regularPair r)
        = RatFunc.X * RatFunc.C r⁻¹ := by
    intro r hr
    have hR : (RatFunc.C r : RatFunc K) * (RatFunc.C r)⁻¹ = 1 :=
      mul_inv_cancel₀ ((map_ne_zero _).mpr hr)
    have himg : algebraMap K[X] (RatFunc K) (OMA.S_arxiv_2611_06509.regularPair r)
        = (1 + RatFunc.X * RatFunc.C r) * (1 + RatFunc.X * (RatFunc.C r)⁻¹) := by
      unfold OMA.S_arxiv_2611_06509.regularPair
      simp only [map_mul, map_add, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_inv₀]
    have hP : (1 + RatFunc.X * RatFunc.C r : RatFunc K) ≠ 0 := by
      have h1 : (1 + Polynomial.X * Polynomial.C r : K[X]) ≠ 0 := by
        intro h
        have := congrArg (Polynomial.eval 0) h
        simp at this
      have h2 := (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr h1
      simpa only [map_add, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h2
    have hS : (RatFunc.X + RatFunc.C r : RatFunc K) ≠ 0 := by
      have h2 := (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
        (Polynomial.X_add_C_ne_zero r)
      simpa only [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h2
    have hQ : (1 + (RatFunc.X : RatFunc K)⁻¹ * RatFunc.C r) ≠ 0 := by
      intro h
      apply hS
      linear_combination (-(RatFunc.C r : RatFunc K)) * hX + RatFunc.X * h
    rw [himg]
    unfold OMA.S_arxiv_2611_06509.pairFactor
    rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hP hQ), map_inv₀]
    linear_combination (-(1 + RatFunc.X * RatFunc.C r : RatFunc K)) * hX +
      (-(1 + RatFunc.X * RatFunc.C r : RatFunc K) * RatFunc.X * (RatFunc.X)⁻¹) * hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp : ∀ r : RatFunc K, OMA.S_arxiv_2611_06509.pairFactor (RatFunc.X : RatFunc K)⁻¹ r
        = OMA.S_arxiv_2611_06509.pairFactor RatFunc.X r := by
      intro r
      unfold OMA.S_arxiv_2611_06509.pairFactor
      rw [inv_inv]
      ring
    show OMA.S_arxiv_2611_06509.coefficient a b x (RatFunc.X)⁻¹
      = OMA.S_arxiv_2611_06509.coefficient a b x RatFunc.X
    unfold OMA.S_arxiv_2611_06509.coefficient
    simp only [hp]
  · show (OMA.S_arxiv_2611_06509.regularDenominator a b x).eval 0 = 1
    unfold OMA.S_arxiv_2611_06509.regularDenominator
    rw [Polynomial.eval_prod]
    simp [OMA.S_arxiv_2611_06509.regularPair]
  · exact div_ne_zero (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ => hx i))
      (mul_ne_zero (pow_ne_zero 4 ha) (pow_ne_zero 4 hb))
  · show OMA.S_arxiv_2611_06509.coefficient a b x RatFunc.X *
        algebraMap K[X] (RatFunc K) (OMA.S_arxiv_2611_06509.regularDenominator a b x)
        = RatFunc.C ((∏ i, x i) ^ 2 / (a ^ 4 * b ^ 4)) * RatFunc.X ^ 8
    unfold OMA.S_arxiv_2611_06509.coefficient OMA.S_arxiv_2611_06509.regularDenominator
    rw [map_prod, ← Finset.prod_mul_distrib]
    have hfac : ∀ i, (OMA.S_arxiv_2611_06509.pairFactor (RatFunc.X : RatFunc K)
          (RatFunc.C (a / x i)) *
        OMA.S_arxiv_2611_06509.pairFactor RatFunc.X (RatFunc.C (b / x i)))⁻¹ *
        algebraMap K[X] (RatFunc K) (OMA.S_arxiv_2611_06509.regularPair (a / x i) *
          OMA.S_arxiv_2611_06509.regularPair (b / x i))
        = RatFunc.C ((a / x i)⁻¹ * (b / x i)⁻¹) * RatFunc.X ^ 2 := by
      intro i
      rw [map_mul, mul_inv]
      calc _ = ((OMA.S_arxiv_2611_06509.pairFactor (RatFunc.X : RatFunc K)
                (RatFunc.C (a / x i)))⁻¹ *
              algebraMap K[X] (RatFunc K) (OMA.S_arxiv_2611_06509.regularPair (a / x i))) *
            ((OMA.S_arxiv_2611_06509.pairFactor (RatFunc.X : RatFunc K)
                (RatFunc.C (b / x i)))⁻¹ *
              algebraMap K[X] (RatFunc K) (OMA.S_arxiv_2611_06509.regularPair (b / x i))) := by
            ring
        _ = _ := by
            rw [hL _ (div_ne_zero ha (hx i)), hL _ (div_ne_zero hb (hx i)), map_mul]
            ring
    rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hc : ∏ i, ((a / x i)⁻¹ * (b / x i)⁻¹) = (∏ i, x i) ^ 2 / (a ^ 4 * b ^ 4) := by
      simp only [inv_div, Fin.prod_univ_four]
      ring
    rw [hc]
    ring
