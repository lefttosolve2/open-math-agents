import OMAStatements.S_arxiv_2611_06509
import Mathlib

open OMA.S_arxiv_2611_06509 in
theorem OMA.a2611_pair {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    (pairFactor (RatFunc.X : RatFunc K) (RatFunc.C r))⁻¹ *
      algebraMap (Polynomial K) (RatFunc K) (regularPair r) = RatFunc.C r⁻¹ * RatFunc.X := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hinj := IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hC : (RatFunc.C r : RatFunc K) ≠ 0 := (map_ne_zero RatFunc.C).2 hr
  have h1 : (1 + RatFunc.X * RatFunc.C r : RatFunc K) ≠ 0 := by
    have e : (1 + RatFunc.X * RatFunc.C r : RatFunc K) =
        algebraMap (Polynomial K) (RatFunc K) (1 + Polynomial.X * Polynomial.C r) := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      ring
    rw [e]
    intro h
    rw [map_eq_zero_iff _ hinj] at h
    have := congrArg (fun p => Polynomial.coeff p 0) h
    simp at this
  have h2 : (RatFunc.X + RatFunc.C r : RatFunc K) ≠ 0 := by
    have e : (RatFunc.X + RatFunc.C r : RatFunc K) =
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.X + Polynomial.C r) := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [e]
    intro h
    rw [map_eq_zero_iff _ hinj] at h
    exact Polynomial.X_add_C_ne_zero r h
  have h3 : (1 + (RatFunc.X : RatFunc K)⁻¹ * RatFunc.C r) ≠ 0 := by
    rw [show (1 + (RatFunc.X : RatFunc K)⁻¹ * RatFunc.C r) = (RatFunc.X + RatFunc.C r) / RatFunc.X by
      rw [add_div, div_self hX, div_eq_inv_mul]]
    exact div_ne_zero h2 hX
  simp only [regularPair, pairFactor, map_mul, map_add, map_one, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, map_inv₀]
  field_simp
  ring

open OMA.S_arxiv_2611_06509 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coefficient, pairFactor, inv_inv]
    exact Finset.prod_congr rfl fun i _ => by ring
  · simp [regularDenominator, regularPair, Polynomial.eval_prod]
  · exact div_ne_zero (pow_ne_zero 2 (Finset.prod_ne_zero_iff.2 fun i _ => hx i))
      (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  · simp only [coefficient, regularDenominator, map_prod, map_mul]
    rw [← Finset.prod_mul_distrib]
    have each : ∀ i : Fin 4,
        (pairFactor (RatFunc.X : RatFunc K) (RatFunc.C (a / x i)) *
          pairFactor (RatFunc.X : RatFunc K) (RatFunc.C (b / x i)))⁻¹ *
        (algebraMap (Polynomial K) (RatFunc K) (regularPair (a / x i)) *
          algebraMap (Polynomial K) (RatFunc K) (regularPair (b / x i))) =
        RatFunc.C (a / x i)⁻¹ * RatFunc.X * (RatFunc.C (b / x i)⁻¹ * RatFunc.X) := by
      intro i
      rw [mul_inv, mul_mul_mul_comm, OMA.a2611_pair _ (div_ne_zero ha (hx i)),
        OMA.a2611_pair _ (div_ne_zero hb (hx i))]
    rw [Finset.prod_congr rfl fun i _ => each i, Fin.prod_univ_four, Fin.prod_univ_four]
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have hc : (x 0 * x 1 * x 2 * x 3) ^ 2 / (a ^ 4 * b ^ 4) =
        (a / x 0)⁻¹ * (b / x 0)⁻¹ * ((a / x 1)⁻¹ * (b / x 1)⁻¹) *
          ((a / x 2)⁻¹ * (b / x 2)⁻¹) * ((a / x 3)⁻¹ * (b / x 3)⁻¹) := by
      field_simp
    rw [hc]
    simp only [map_mul]
    ring
