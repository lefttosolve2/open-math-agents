import OMAStatements.S_arxiv_2611_06509
import Mathlib

open OMA.S_arxiv_2611_06509 in
theorem OMA.aux_single_2611_06509 {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    (pairFactor (RatFunc.X : RatFunc K) (RatFunc.C r))⁻¹ *
      algebraMap (Polynomial K) (RatFunc K) (regularPair r) = RatFunc.X * RatFunc.C r⁻¹ := by
  have hinj := RatFunc.algebraMap_injective K
  have h2 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h4 : (RatFunc.C r : RatFunc K) ≠ 0 := by
    simpa using hr
  have h1 : (1 + RatFunc.X * RatFunc.C r : RatFunc K) ≠ 0 := by
    have hp : (1 + Polynomial.X * Polynomial.C r : Polynomial K) ≠ 0 := by
      intro h
      have := congrArg (fun p => Polynomial.coeff p 0) h
      simp at this
    have := (map_ne_zero_iff _ hinj).mpr hp
    rw [map_add, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at this
    exact this
  have h3 : (RatFunc.X + RatFunc.C r : RatFunc K) ≠ 0 := by
    have := (map_ne_zero_iff _ hinj).mpr (Polynomial.X_add_C_ne_zero r)
    simpa using this
  have h5 : (1 + (RatFunc.X : RatFunc K)⁻¹ * RatFunc.C r) ≠ 0 := by
    have h6 : (1 + (RatFunc.X : RatFunc K)⁻¹ * RatFunc.C r) =
        (RatFunc.X + RatFunc.C r) / RatFunc.X := by
      field_simp
    rw [h6]
    exact div_ne_zero h3 h2
  simp only [pairFactor, regularPair, map_mul, map_add, map_one, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, map_inv₀]
  generalize (RatFunc.X : RatFunc K) = u at *
  generalize (RatFunc.C r : RatFunc K) = R at *
  rw [mul_inv, mul_comm (1 + u * R)⁻¹, mul_assoc, ← mul_assoc (1 + u * R)⁻¹,
    inv_mul_cancel₀ h1, one_mul]
  have h7 : (1 + u⁻¹ * R) = (u + R) / u := by field_simp
  have h8 : (1 + u * R⁻¹) = (u + R) / R := by field_simp; ring
  rw [h7, h8]
  field_simp

open OMA.S_arxiv_2611_06509 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx u q c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coefficient, pairFactor, inv_inv]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring
  · simp [q, regularDenominator, regularPair, Polynomial.eval_prod]
  · exact div_ne_zero (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ => hx i))
      (mul_ne_zero (pow_ne_zero 4 ha) (pow_ne_zero 4 hb))
  · have hax : ∀ i, a / x i ≠ 0 := fun i => div_ne_zero ha (hx i)
    have hbx : ∀ i, b / x i ≠ 0 := fun i => div_ne_zero hb (hx i)
    have key : coefficient a b x u * algebraMap (Polynomial K) (RatFunc K) q =
        ∏ i, ((u * RatFunc.C (a / x i)⁻¹) * (u * RatFunc.C (b / x i)⁻¹)) := by
      simp only [coefficient, q, regularDenominator, map_prod, map_mul,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← OMA.aux_single_2611_06509 (a / x i) (hax i),
        ← OMA.aux_single_2611_06509 (b / x i) (hbx i), mul_inv]
      ring
    rw [key]
    have hscal : ∏ i, ((a / x i)⁻¹ * (b / x i)⁻¹) = c := by
      simp only [c, Fin.prod_univ_four]
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      have h3 := hx 3
      field_simp
    rw [← hscal]
    simp only [Fin.prod_univ_four, map_mul]
    ring
