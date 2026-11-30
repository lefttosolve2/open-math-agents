import OMAStatements.S_arxiv_1802_04685
import Mathlib

/-!
Write `φ = aeval ![A, B]` and `w = φ u` (surjectivity). The chain rule
`∂ᵢ(φ u) = φ(∂₀u) ∂ᵢA + φ(∂₁u) ∂ᵢB` (induction on `u`) gives `Jac(A, φ u) = φ(∂₁u) Jac(A, B)`.
As `Jac(A, B)` is a unit constant and `φ` is injective, `∂₁u = 0`; in characteristic zero every
monomial of `u` is then a power of `x`, so `u = p(x)` and `w = φ(p(x)) = p(A)`.
-/

open OMA.S_arxiv_1802_04685 MvPolynomial

namespace PF6_180204685

variable {D : Type*} [CommRing D]

theorem chain (A B : MvPolynomial (Fin 2) D) (i : Fin 2) (u : MvPolynomial (Fin 2) D) :
    pderiv i (aeval ![A, B] u) =
      aeval ![A, B] (pderiv 0 u) * pderiv i A + aeval ![A, B] (pderiv 1 u) * pderiv i B := by
  induction u using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_mul, pderiv_mul, map_add, map_add, map_mul, map_mul,
      map_mul, map_mul, aeval_X]
    fin_cases j <;> simp [pderiv_X] <;> ring

theorem single_var [IsDomain D] [CharZero D] (u : MvPolynomial (Fin 2) D)
    (h : pderiv 1 u = 0) : ∃ p : Polynomial D, u = Polynomial.aeval (X 0) p := by
  classical
  have hm : ∀ m ∈ u.support, m 1 = 0 := by
    intro m hm
    by_contra hne
    set m' : Fin 2 →₀ ℕ := m - Finsupp.single 1 1 with hm'
    have hc := coeff_pderiv (i := (1 : Fin 2)) u m'
    rw [h, coeff_zero] at hc
    have e : m' + Finsupp.single 1 1 = m := by
      ext k; fin_cases k <;> simp [hm'] <;> omega
    rw [e] at hc
    have e2 : ((m' 1 : ℕ) : D) + 1 = (m 1 : D) := by
      have : m' 1 + 1 = m 1 := by simp [hm']; omega
      exact_mod_cast this
    rw [e2] at hc
    rcases mul_eq_zero.1 hc.symm with h1 | h1
    · exact (mem_support_iff.1 hm) h1
    · exact hne (by exact_mod_cast h1)
  refine ⟨∑ m ∈ u.support, Polynomial.monomial (m 0) (coeff m u), ?_⟩
  conv_lhs => rw [u.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hmem
  rw [Polynomial.aeval_monomial]
  have e : m = Finsupp.single 0 (m 0) := by
    ext k; fin_cases k
    · simp
    · simp [hm m hmem]
  rw [show monomial m (coeff m u) = monomial (Finsupp.single 0 (m 0)) (coeff m u) from
    congrArg (fun m' => monomial m' (coeff m u)) e]
  rw [monomial_eq, Finsupp.prod_single_index (by simp), algebraMap_eq]

end PF6_180204685

open PF6_180204685 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1802_04685.main := by
  intro D _ _ _ A B w ⟨d, hd, hJ⟩ hw hφ
  obtain ⟨u, rfl⟩ := hφ.2 w
  have key : jac A (aeval ![A, B] u) = aeval ![A, B] (pderiv 1 u) * jac A B := by
    unfold jac
    rw [chain A B 0 u, chain A B 1 u]
    ring
  rw [key, hJ] at hw
  have hC : (C d : MvPolynomial (Fin 2) D) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact hd.ne_zero
  have h0 : aeval ![A, B] (pderiv 1 u) = 0 := (mul_eq_zero.1 hw).resolve_right hC
  have h1 : pderiv 1 u = 0 := hφ.1 (by rw [h0, map_zero])
  obtain ⟨p, hp⟩ := single_var u h1
  refine ⟨p, ?_⟩
  rw [hp, ← Polynomial.aeval_algHom_apply, aeval_X]
  rfl
