import OMAStatements.S_mo_334247
import Mathlib

-- Credit: @Oceanswave
/-! We exhibit both non-identity Keller maps over any field `k` of characteristic zero:
(1) `(p, q) = (X 0, X 1 - X 0)` has Jacobian `1`, `(1, -1)`-leading monomials `X 0` and `-X 0`
    (both of weight degree `1`), and `X 0 + (-X 0) = 0`;
(2) `(p, q) = (X 0 + 1, X 1)` has Jacobian `1`, `(1, -1)`-leading monomials `X 0` (degree `1`)
    and `X 1` (degree `-1`), and `1 + (-1) = 0`. -/

namespace OMA.RefutB44_mo_334247

open MvPolynomial

private lemma X_ne_zero {k : Type} [Field k] (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) k) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at h1
  exact one_ne_zero h1

private lemma wdeg_single_zero : OMA.S_mo_334247.wdeg (Finsupp.single (0 : Fin 2) 1) = 1 := by
  simp only [OMA.S_mo_334247.wdeg, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  norm_num

private lemma wdeg_single_one : OMA.S_mo_334247.wdeg (Finsupp.single (1 : Fin 2) 1) = -1 := by
  simp only [OMA.S_mo_334247.wdeg, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  norm_num

private lemma wdeg_zero : OMA.S_mo_334247.wdeg (0 : Fin 2 →₀ ℕ) = 0 := by
  simp only [OMA.S_mo_334247.wdeg, Finsupp.zero_apply, Nat.cast_zero, sub_self]

private lemma neg_X0_eq_monomial {k : Type} [Field k] :
    (-X 0 : MvPolynomial (Fin 2) k) = monomial (Finsupp.single (0 : Fin 2) 1) (-1) := by
  rw [MvPolynomial.X, map_neg]

private lemma support_neg_X0 {k : Type} [Field k] :
    (-X 0 : MvPolynomial (Fin 2) k).support = {Finsupp.single (0 : Fin 2) 1} := by
  classical
  rw [neg_X0_eq_monomial, MvPolynomial.support_monomial, if_neg (neg_ne_zero.mpr one_ne_zero)]

private lemma keller_examples (k : Type) [Field k] [CharZero k] :
    (∃ (p q Lp Lq : MvPolynomial (Fin 2) k) (dp dq : ℤ),
        OMA.S_mo_334247.IsKeller p q ∧ (p, q) ≠ (X 0, X 1) ∧
          OMA.S_mo_334247.IsLead p Lp dp ∧ OMA.S_mo_334247.IsLead q Lq dq ∧
          OMA.S_mo_334247.IsMonomial Lp ∧ OMA.S_mo_334247.IsMonomial Lq ∧ Lp + Lq = 0) ∧
    (∃ (p q Lp Lq : MvPolynomial (Fin 2) k) (dp dq : ℤ),
        OMA.S_mo_334247.IsKeller p q ∧ (p, q) ≠ (X 0, X 1) ∧
          OMA.S_mo_334247.IsLead p Lp dp ∧ OMA.S_mo_334247.IsLead q Lq dq ∧
          OMA.S_mo_334247.IsMonomial Lp ∧ OMA.S_mo_334247.IsMonomial Lq ∧ dp + dq = 0) := by
  constructor
  · refine ⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, add_neg_cancel _⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [map_sub, map_sub, pderiv_X_self, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        map_one]
      ring
    · intro h
      have h2 : (X 1 - X 0 : MvPolynomial (Fin 2) k) = X 1 := congrArg Prod.snd h
      have h0 : (X 0 : MvPolynomial (Fin 2) k) = 0 := by
        have := congrArg (fun u => X 1 - u) h2
        rw [sub_sub_cancel, sub_self] at this
        exact this
      exact X_ne_zero 0 h0
    · refine ⟨X_ne_zero 0, ?_, ?_⟩
      · intro s hs
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
        rw [hs, wdeg_single_zero]
      · intro s hs
        rw [sub_self, MvPolynomial.support_zero] at hs
        exact False.elim (Finset.notMem_empty s hs)
    · refine ⟨neg_ne_zero.mpr (X_ne_zero 0), ?_, ?_⟩
      · intro s hs
        rw [support_neg_X0, Finset.mem_singleton] at hs
        rw [hs, wdeg_single_zero]
      · intro s hs
        have hsub : (X 1 - X 0 : MvPolynomial (Fin 2) k) - (-X 0) = X 1 := by ring
        rw [hsub, MvPolynomial.support_X, Finset.mem_singleton] at hs
        rw [hs, wdeg_single_one]
        norm_num
    · exact ⟨Finsupp.single 0 1, 1, one_ne_zero, rfl⟩
    · exact ⟨Finsupp.single 0 1, -1, neg_ne_zero.mpr one_ne_zero, neg_X0_eq_monomial⟩
  · refine ⟨X 0 + 1, X 1, X 0, X 1, 1, -1, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [map_add, map_add, pderiv_one, pderiv_one, pderiv_X_self, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        map_one]
      ring
    · intro h
      have h1 : (X 0 + 1 : MvPolynomial (Fin 2) k) = X 0 := congrArg Prod.fst h
      have h0 : (1 : MvPolynomial (Fin 2) k) = 0 := by
        have := congrArg (fun u => u - X 0) h1
        rw [add_sub_cancel_left, sub_self] at this
        exact this
      exact one_ne_zero h0
    · refine ⟨X_ne_zero 0, ?_, ?_⟩
      · intro s hs
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
        rw [hs, wdeg_single_zero]
      · intro s hs
        have hsub : (X 0 + 1 : MvPolynomial (Fin 2) k) - X 0 = 1 := by ring
        rw [hsub, MvPolynomial.support_one, Finset.mem_singleton] at hs
        rw [hs, wdeg_zero]
        norm_num
    · refine ⟨X_ne_zero 1, ?_, ?_⟩
      · intro s hs
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
        rw [hs, wdeg_single_one]
      · intro s hs
        rw [sub_self, MvPolynomial.support_zero] at hs
        exact False.elim (Finset.notMem_empty s hs)
    · exact ⟨Finsupp.single 0 1, 1, one_ne_zero, rfl⟩
    · exact ⟨Finsupp.single 1 1, 1, one_ne_zero, rfl⟩

end OMA.RefutB44_mo_334247

theorem OMA.solution : type_of% @OMA.S_mo_334247.main :=
  OMA.RefutB44_mo_334247.keller_examples
