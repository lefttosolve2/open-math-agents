import OMAStatements.S_arxiv_2611_06509

namespace OMA.X_arxiv_2611_06509
open OMA.S_arxiv_2611_06509
open scoped Polynomial

theorem rp_eval {K : Type*} [Field K] (r : K) : (regularPair r).eval 0 = 1 := by
  simp [regularPair]

theorem rp_ne {K : Type*} [Field K] (r : K) :
    algebraMap K[X] (RatFunc K) (regularPair r) ≠ 0 := by
  intro h
  have h2 : regularPair r = 0 := by
    have := (IsFractionRing.injective K[X] (RatFunc K))
    exact this (by simpa using h)
  have := rp_eval r
  rw [h2] at this
  simp at this

theorem rp_map {K : Type*} [Field K] (r : K) :
    algebraMap K[X] (RatFunc K) (regularPair r) =
      (1 + RatFunc.X * RatFunc.C r) * (1 + RatFunc.X * (RatFunc.C r)⁻¹) := by
  simp [regularPair, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  ring

theorem pf_eq {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    pairFactor (RatFunc.X : RatFunc K) (RatFunc.C r) =
      RatFunc.C r * (RatFunc.X : RatFunc K)⁻¹ * algebraMap K[X] (RatFunc K) (regularPair r) := by
  rw [rp_map, pairFactor]
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hr' : (RatFunc.C r : RatFunc K) ≠ 0 := by simpa using hr
  field_simp
  ring

theorem factor_eq {K : Type*} [Field K] (r s : K) (hr : r ≠ 0) (hs : s ≠ 0) :
    (pairFactor (RatFunc.X : RatFunc K) (RatFunc.C r) *
      pairFactor (RatFunc.X : RatFunc K) (RatFunc.C s))⁻¹ *
      algebraMap K[X] (RatFunc K) (regularPair r * regularPair s) =
      RatFunc.C ((r * s)⁻¹) * RatFunc.X ^ 2 := by
  rw [pf_eq r hr, pf_eq s hs, map_mul]
  have h1 := rp_ne r
  have h2 := rp_ne s
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hr' : (RatFunc.C r : RatFunc K) ≠ 0 := by simpa using hr
  have hs' : (RatFunc.C s : RatFunc K) ≠ 0 := by simpa using hs
  rw [map_inv₀, map_mul]
  field_simp

end OMA.X_arxiv_2611_06509

open scoped Polynomial

open OMA.S_arxiv_2611_06509 OMA.X_arxiv_2611_06509 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx u q c
  have hc : c ≠ 0 := by
    simp only [c]
    have : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    positivity
  refine ⟨?_, ?_, hc, ?_⟩
  · simp only [coefficient, pairFactor, inv_inv]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring
  · simp only [q, regularDenominator, Polynomial.eval_prod, Polynomial.eval_mul, rp_eval]
    simp
  · simp only [coefficient, q, regularDenominator, map_prod, u]
    rw [← Finset.prod_mul_distrib]
    have : ∀ i ∈ Finset.univ, ((pairFactor (RatFunc.X : RatFunc K) (RatFunc.C (a / x i)) *
        pairFactor RatFunc.X (RatFunc.C (b / x i)))⁻¹ *
        algebraMap K[X] (RatFunc K) (regularPair (a / x i) * regularPair (b / x i))) =
        RatFunc.C ((a / x i * (b / x i))⁻¹) * RatFunc.X ^ 2 := by
      intro i _
      exact factor_eq _ _ (div_ne_zero ha (hx i)) (div_ne_zero hb (hx i))
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, ← map_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 2
    simp only [c, Fin.prod_univ_four]
    have := hx 0; have := hx 1; have := hx 2; have := hx 3
    field_simp

