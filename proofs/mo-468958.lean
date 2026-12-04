import OMAStatements.S_mo_468958
import Mathlib

namespace OMA.P_mo_468958

open OMA.S_mo_468958 MvPolynomial

private noncomputable def alpha :
    MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin 2) (ZMod 2) :=
  aeval ![X 0 + X 1 ^ 2, X 1]

private noncomputable def tau :
    MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin 2) (ZMod 2) :=
  aeval ![X 0, X 0 ^ 2 + X 1]

private noncomputable def sigma :
    MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin 2) (ZMod 2) :=
  aeval ![X 0, X 1 ^ 4]

private lemma two_eq_zero_mv : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma add_self_mv (p : MvPolynomial (Fin 2) (ZMod 2)) : p + p = 0 := by
  rw [← two_mul, two_eq_zero_mv, zero_mul]

private lemma alpha_comp_alpha : alpha.comp alpha = AlgHom.id (ZMod 2) _ := by
  apply algHom_ext
  intro i
  fin_cases i
  · simp [alpha, add_assoc, add_self_mv]
  · simp [alpha]

private lemma alpha_injective : Function.Injective alpha :=
  Function.LeftInverse.injective fun p => by
    simpa using congrArg (fun f => f p) alpha_comp_alpha

private lemma tau_comp_tau : tau.comp tau = AlgHom.id (ZMod 2) _ := by
  apply algHom_ext
  intro i
  fin_cases i
  · simp [tau]
  · simp [tau, ← add_assoc, add_self_mv]

private lemma tau_injective : Function.Injective tau :=
  Function.LeftInverse.injective fun p => by
    simpa using congrArg (fun f => f p) tau_comp_tau

private lemma sigma_injective : Function.Injective sigma := by
  intro p q hpq
  let emb : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun d =>
    Finsupp.single 0 (d 0) + Finsupp.single 1 (4 * d 1)
  have hemb_inj : Function.Injective emb := by
    intro d₁ d₂ h
    ext i
    fin_cases i
    · simpa [emb] using congrArg (fun f => f 0) h
    · have h1 : 4 * d₁ 1 = 4 * d₂ 1 := by
        simpa [emb] using congrArg (fun f => f 1) h
      change d₁ 1 = d₂ 1
      omega
  have hsigma_eq : ∀ r : MvPolynomial (Fin 2) (ZMod 2),
      sigma r = ∑ d ∈ r.support, monomial (emb d) (coeff d r) := by
    intro r
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold sigma
    rw [monomial_eq, map_mul, aeval_C, map_finsuppProd, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two]
    rw [map_pow, map_pow, aeval_X, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← pow_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul,
      MvPolynomial.algebraMap_eq, C_mul_monomial]
    simp [emb]
  have hcoeff : ∀ (r : MvPolynomial (Fin 2) (ZMod 2)) (d : Fin 2 →₀ ℕ),
      coeff (emb d) (sigma r) = coeff d r := by
    intro r d
    rw [hsigma_eq r, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb
      simp [hemb_inj.ne hb]
    · intro hd
      rw [notMem_support_iff.mp hd]
      simp
  ext d
  rw [← hcoeff p d, ← hcoeff q d, hpq]

theorem solution : type_of% @OMA.S_mo_468958.main := by
  refine ⟨?_, ?_, ?_⟩
  · have hcomp : aeval ![f1, g] = (alpha.comp sigma).comp tau := by
      apply algHom_ext
      intro i
      fin_cases i
      · simp [alpha, sigma, tau, f1]
      · dsimp only
        change aeval ![f1, g] (X 1) = alpha (sigma (tau (X 1)))
        have htau : tau (X 1) = X 0 ^ 2 + X 1 := by simp [tau]
        have hsigma : sigma (X 0 ^ 2 + X 1) = X 0 ^ 2 + X 1 ^ 4 := by simp [sigma]
        have halpha : alpha (X 0 ^ 2 + X 1 ^ 4) = (X 0 + X 1 ^ 2) ^ 2 + X 1 ^ 4 := by
          simp [alpha]
        rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, htau, hsigma, halpha]
        have hsq : (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 = X 0 ^ 2 + X 1 ^ 4 := by
          have h1 : (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 =
              X 0 ^ 2 + (X 0 * X 1 ^ 2 + X 0 * X 1 ^ 2) + X 1 ^ 4 := by ring
          rw [h1, add_self_mv, add_zero]
        rw [hsq, add_assoc, add_self_mv, add_zero, g]
    rw [algebraicIndependent_iff_injective_aeval, hcomp]
    exact (alpha_injective.comp sigma_injective).comp tau_injective
  · have hcomp : aeval ![f1, h] = alpha.comp sigma := by
      apply algHom_ext
      intro i
      fin_cases i
      · simp [alpha, sigma, f1]
      · simp [alpha, sigma, h]
    rw [algebraicIndependent_iff_injective_aeval, hcomp]
    exact alpha_injective.comp sigma_injective
  · intro hind
    have hinj := algebraicIndependent_iff_injective_aeval.mp hind
    let p : MvPolynomial (Fin 2) (ZMod 2) := X 0 ^ 2 - X 1
    have hp0 : aeval (R := ZMod 2) ![f1, f2] p = aeval (R := ZMod 2) ![f1, f2] 0 := by
      simp only [p, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_zero, f1, f2, g, h]
      have h1 : (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 - (X 0 ^ 2 + X 1 ^ 4) =
          X 0 * X 1 ^ 2 + X 0 * X 1 ^ 2 := by ring
      rw [h1, add_self_mv]
    have hp_eq : p = 0 := hinj hp0
    have hc : coeff (Finsupp.single 1 1) p = 0 := by rw [hp_eq, coeff_zero]
    have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := by
      intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp at h0
    have hc' : coeff (Finsupp.single 1 1) p = -1 := by
      simp [p, coeff_X, coeff_X_pow, hne]
    rw [hc'] at hc
    exact absurd hc (by decide)

end OMA.P_mo_468958

theorem OMA.solution : type_of% @OMA.S_mo_468958.main :=
  OMA.P_mo_468958.solution
