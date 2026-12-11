import OMAStatements.S_mo_179626
import Mathlib

-- Problem: mo-179626
-- Upstream: https://mathoverflow.net/questions/179626
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_179626

open OMA.S_mo_179626

def shear : Z3PairAut where
  toFun u := (z3Add u.1 u.2, u.2)
  invFun u := (z3Add u.1 (z3Add u.2 u.2), u.2)
  left_inv := by decide
  right_inv := by decide
  map_add := by decide

def flip : Z3PairAut where
  toFun u := (u.1, z3Add u.2 u.2)
  invFun u := (u.1, z3Add u.2 u.2)
  left_inv := by decide
  right_inv := by decide
  map_add := by decide

def swap : Z3PairAut where
  toFun u := (u.2, u.1)
  invFun u := (u.2, u.1)
  left_inv := by decide
  right_inv := by decide
  map_add := by decide

theorem add_eq_right : ∀ a b : Z3, z3Add a b = b → a = 0 := by decide

theorem char_zero (χ : Z3 × Z3 → Z3) (h : IsZ3Char χ)
    (h1 : χ (1, 0) = 0) (h2 : χ (0, 1) = 0) :
    ∀ w, χ w = 0 := by
  have h00 : χ (0, 0) = 0 := by
    apply add_eq_right _ (χ (0, 0))
    exact (h (0, 0) (0, 0)).symm
  have h20 : χ (2, 0) = 0 := by
    calc
      χ (2, 0) = z3Add (χ (1, 0)) (χ (1, 0)) := h (1, 0) (1, 0)
      _ = 0 := by rw [h1]; rfl
  have h02 : χ (0, 2) = 0 := by
    calc
      χ (0, 2) = z3Add (χ (0, 1)) (χ (0, 1)) := h (0, 1) (0, 1)
      _ = 0 := by rw [h2]; rfl
  rintro ⟨a,b⟩
  have ha : χ (a, 0) = 0 := by fin_cases a <;> assumption
  have hb : χ (0, b) = 0 := by fin_cases b <;> assumption
  calc
    χ (a, b) = χ (z3PairAdd (a, 0) (0, b)) := by
      congr 1
      apply Prod.ext <;> apply Fin.ext <;> simp [z3PairAdd, z3Add, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
    _ = z3Add (χ (a, 0)) (χ (0, b)) := h _ _
    _ = 0 := by rw [ha,hb]; rfl

theorem equivariant_zero
    (Φ : (Z3 × Z3) → (Z3 × Z3 → Z3))
    (hc : ∀ v, IsZ3Char (Φ v))
    (he : ∀ (g : Z3PairAut) (v w : Z3 × Z3), Φ (g.toFun v) (g.toFun w) = Φ v w) :
    ∀ v w : Z3 × Z3, v ≠ (0, 0) → Φ v w = 0 := by
  have h1 : Φ (1, 0) (1, 0) = 0 := by
    apply add_eq_right _ (Φ (1, 0) (0, 1))
    exact (hc (1, 0) (1, 0) (0, 1)).symm.trans (he shear (1, 0) (0, 1))
  have h2 : Φ (1, 0) (0, 1) = 0 := by
    apply add_eq_right _ (Φ (1, 0) (0, 1))
    exact (hc (1, 0) (0, 1) (0, 1)).symm.trans (he flip (1, 0) (0, 1))
  have step (g : Z3PairAut) (v : Z3 × Z3) (hv : ∀ w, Φ v w = 0) :
      ∀ w, Φ (g.toFun v) w = 0 := by
    intro w
    rw [← g.right_inv w, he, hv]
  have h10 : ∀ w, Φ (1, 0) w = 0 := char_zero _ (hc _) h1 h2
  have h01 : ∀ w, Φ (0, 1) w = 0 := step swap (1,0) h10
  have h11 : ∀ w, Φ (1, 1) w = 0 := step shear (0,1) h01
  have h21 : ∀ w, Φ (2, 1) w = 0 := step shear (1,1) h11
  have h12 : ∀ w, Φ (1, 2) w = 0 := step flip (1,1) h11
  have h22 : ∀ w, Φ (2, 2) w = 0 := step flip (2,1) h21
  have h02 : ∀ w, Φ (0, 2) w = 0 := step flip (0,1) h01
  have h20 : ∀ w, Φ (2, 0) w = 0 := step swap (0,2) h02
  rintro ⟨a,b⟩ w hv
  fin_cases a <;> fin_cases b <;> first | exact (hv rfl).elim | apply h10 | apply h01 | apply h11 | apply h21 | apply h12 | apply h22 | apply h02 | apply h20

end OMA.Aux_mo_179626

open OMA.S_mo_179626 OMA.Aux_mo_179626 in
theorem OMA.solution : type_of% @OMA.S_mo_179626.main := by
  refine ⟨equivariant_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ f g x y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [BinCubic.eval, BinCubic.actS, BinCubic.actT, cubicDisc, sympPairing] <;> ring
  · intro g
    constructor
    · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ f
      refine ⟨f.a * g.d - f.d * g.a - f.b * c + f.c * b, ?_⟩
      rw [sympPairing, hb, hc]
      ring
    · intro h
      obtain ⟨k,hk⟩ := h ⟨0,0,1,0⟩
      obtain ⟨l,hl⟩ := h ⟨0,1,0,0⟩
      refine ⟨⟨k, ?_⟩, ⟨-l, ?_⟩⟩
      · simpa [sympPairing] using hk
      · simp [sympPairing] at hl
        linarith
  · intro a b c d
    refine ⟨⟨-c,b,?_,?_⟩,⟨a+b,a+2*b+c,?_,?_⟩⟩ <;>
      simp only [BinCubic.actS, BinCubic.actT, dualForm] <;> ring
  · intro R _ f x y
    constructor <;> simp only [quadDisc, hessian, cubicDisc, jacobian, BinCubic.eval, BinQuad.eval] <;> ring
  · intro R _ a b c d x y
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [cubicDisc, dualForm, dualDisc, hessian, BinQuad.eval, dualHessian, quadDisc,
        jacobian, BinCubic.eval, dualJacobian] <;> ring
