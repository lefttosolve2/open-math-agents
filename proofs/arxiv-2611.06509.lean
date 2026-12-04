import OMAStatements.S_arxiv_2611_06509
import Mathlib

open OMA.S_arxiv_2611_06509 Polynomial

theorem X_ne_zero' {K : Type*} [Field K] : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero

theorem one_add_X_mul_ne {K : Type*} [Field K] (r : K) :
    (1 + RatFunc.X * RatFunc.C r : RatFunc K) ≠ 0 := by
  have h : (1 + RatFunc.X * RatFunc.C r : RatFunc K)
      = algebraMap K[X] (RatFunc K) (1 + Polynomial.X * Polynomial.C r) := by
    simp only [map_add, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  intro h0
  have h1 := (map_eq_zero_iff (algebraMap K[X] (RatFunc K))
    (IsFractionRing.injective K[X] (RatFunc K))).mp h0
  have h2 := congrArg (fun p => Polynomial.coeff p 0) h1
  simp at h2

theorem X_add_ne {K : Type*} [Field K] (r : K) :
    (RatFunc.X + RatFunc.C r : RatFunc K) ≠ 0 := by
  have h : (RatFunc.X + RatFunc.C r : RatFunc K)
      = algebraMap K[X] (RatFunc K) (Polynomial.X + Polynomial.C r) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  intro h0
  have h1 := (map_eq_zero_iff (algebraMap K[X] (RatFunc K))
    (IsFractionRing.injective K[X] (RatFunc K))).mp h0
  exact Polynomial.X_add_C_ne_zero r h1

theorem pair_ratio {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    (pairFactor (RatFunc.X : RatFunc K) (RatFunc.C r))⁻¹
      * algebraMap K[X] (RatFunc K) (regularPair r)
      = RatFunc.X * (RatFunc.C r)⁻¹ := by
  have hX := X_ne_zero' (K := K)
  have h1 := one_add_X_mul_ne r
  have h2 := X_add_ne r
  have hC : (RatFunc.C r : RatFunc K) ≠ 0 := by
    simpa using (map_ne_zero (RatFunc.C (K := K))).mpr hr
  have h3 : (1 + (RatFunc.X : RatFunc K)⁻¹ * RatFunc.C r) = RatFunc.X⁻¹ * (RatFunc.X + RatFunc.C r) := by
    field_simp
  simp only [pairFactor, regularPair, map_mul, map_add, map_one, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, map_inv₀]
  rw [h3]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx
  simp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coefficient, pairFactor, inv_inv]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring
  · simp [regularDenominator, regularPair, Polynomial.eval_prod]
  · have : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact div_ne_zero (pow_ne_zero _ this) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  · simp only [coefficient, regularDenominator, map_prod, map_mul]
    rw [← Finset.prod_mul_distrib]
    have hfac : ∀ i, ((pairFactor (RatFunc.X : RatFunc K) (RatFunc.C (a / x i)))
          * pairFactor RatFunc.X (RatFunc.C (b / x i)))⁻¹
        * (algebraMap K[X] (RatFunc K) (regularPair (a / x i))
          * algebraMap K[X] (RatFunc K) (regularPair (b / x i)))
        = (RatFunc.X * (RatFunc.C (a / x i))⁻¹) * (RatFunc.X * (RatFunc.C (b / x i))⁻¹) := by
      intro i
      rw [← pair_ratio (a / x i) (div_ne_zero ha (hx i)),
        ← pair_ratio (b / x i) (div_ne_zero hb (hx i)), mul_inv]
      ring
    simp only [hfac]
    have hCa : (RatFunc.C a : RatFunc K) ≠ 0 := by
      simpa using (map_ne_zero (RatFunc.C (K := K))).mpr ha
    have hCb : (RatFunc.C b : RatFunc K) ≠ 0 := by
      simpa using (map_ne_zero (RatFunc.C (K := K))).mpr hb
    have hCx : ∀ i, (RatFunc.C (x i) : RatFunc K) ≠ 0 := fun i => by
      simpa using (map_ne_zero (RatFunc.C (K := K))).mpr (hx i)
    simp only [Fin.prod_univ_four, map_div₀, map_mul, map_pow]
    have h0 := hCx 0
    have h1 := hCx 1
    have h2 := hCx 2
    have h3 := hCx 3
    field_simp
