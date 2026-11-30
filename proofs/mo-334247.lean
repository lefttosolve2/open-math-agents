import OMAStatements.S_mo_334247
import Mathlib.Algebra.MvPolynomial.CommRing

-- Problem: Concerning certain Keller maps of k[x,y] (MathOverflow 334247)
-- Credit: @yhay81
-- Literal reading of (ii): (x, y - x) with leading terms x and -x.
-- Degree reading of (ii): (x + 1, y) with leading terms x (degree 1) and y (degree -1).

namespace OMA.P334247

open MvPolynomial OMA.S_mo_334247

theorem wdeg_X0 : wdeg (Finsupp.single (0 : Fin 2) 1) = 1 := by
  simp [wdeg]

theorem wdeg_X1 : wdeg (Finsupp.single (1 : Fin 2) 1) = -1 := by
  simp [wdeg]

theorem sol :
    ∀ (k : Type) [Field k] [CharZero k],
      (∃ (p q Lp Lq : MvPolynomial (Fin 2) k) (dp dq : ℤ),
          IsKeller p q ∧ (p, q) ≠ (X 0, X 1) ∧ IsLead p Lp dp ∧ IsLead q Lq dq ∧
            IsMonomial Lp ∧ IsMonomial Lq ∧ Lp + Lq = 0) ∧
        (∃ (p q Lp Lq : MvPolynomial (Fin 2) k) (dp dq : ℤ),
          IsKeller p q ∧ (p, q) ≠ (X 0, X 1) ∧ IsLead p Lp dp ∧ IsLead q Lq dq ∧
            IsMonomial Lp ∧ IsMonomial Lq ∧ dp + dq = 0) := by
  intro k _ _
  have hX0 : (X 0 : MvPolynomial (Fin 2) k) ≠ 0 := X_ne_zero 0
  have hX1 : (X 1 : MvPolynomial (Fin 2) k) ≠ 0 := X_ne_zero 1
  have mX0 : IsMonomial (X 0 : MvPolynomial (Fin 2) k) :=
    ⟨Finsupp.single 0 1, 1, one_ne_zero, rfl⟩
  have mX1 : IsMonomial (X 1 : MvPolynomial (Fin 2) k) :=
    ⟨Finsupp.single 1 1, 1, one_ne_zero, rfl⟩
  refine ⟨⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ?_, ?_, ?_, ?_, mX0, ?_, ?_⟩,
    ⟨X 0 + 1, X 1, X 0, X 1, 1, -1, ?_, ?_, ?_, ?_, mX0, mX1, by norm_num⟩⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    simp [pderiv_X]
  · intro h
    simp only [Prod.mk.injEq, sub_eq_self] at h
    exact hX0 h.2
  · refine ⟨hX0, ?_, ?_⟩
    · intro s hs
      rw [support_X, Finset.mem_singleton] at hs
      rw [hs, wdeg_X0]
    · simp
  · refine ⟨neg_ne_zero.2 hX0, ?_, ?_⟩
    · intro s hs
      rw [support_neg, support_X, Finset.mem_singleton] at hs
      rw [hs, wdeg_X0]
    · intro s hs
      rw [sub_neg_eq_add, sub_add_cancel, support_X, Finset.mem_singleton] at hs
      rw [hs, wdeg_X1]; norm_num
  · refine ⟨Finsupp.single 0 1, -1, by norm_num, ?_⟩
    rw [map_neg]; rfl
  · exact add_neg_cancel _
  · refine ⟨1, one_ne_zero, ?_⟩
    simp [pderiv_X]
  · intro h
    simp only [Prod.mk.injEq, add_eq_left] at h
    exact one_ne_zero h.1
  · refine ⟨hX0, ?_, ?_⟩
    · intro s hs
      rw [support_X, Finset.mem_singleton] at hs
      rw [hs, wdeg_X0]
    · intro s hs
      rw [add_sub_cancel_left, support_one, Finset.mem_singleton] at hs
      rw [hs]; simp [wdeg]
  · refine ⟨hX1, ?_, ?_⟩
    · intro s hs
      rw [support_X, Finset.mem_singleton] at hs
      rw [hs, wdeg_X1]
    · simp

end OMA.P334247

theorem OMA.solution : type_of% @OMA.S_mo_334247.main := OMA.P334247.sol
