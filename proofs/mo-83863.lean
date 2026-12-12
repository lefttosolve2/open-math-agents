import OMAStatements.S_mo_83863
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

open OMA.S_mo_83863

namespace OMA.P_mo_83863

variable {R : Type*} [CommRing R]

abbrev Quad (R : Type*) := R × R × R × R

def unitMat : Quad R := (1, 0, 0, 1)

theorem mul_assoc_mat (A B C : Quad R) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  rcases C with ⟨i, j, k, l⟩
  simp only [mat2Mul, Prod.mk.injEq] <;> (repeat' apply And.intro) <;> ring

theorem unit_mul (A : Quad R) : mat2Mul unitMat A = A := by
  rcases A with ⟨a, b, c, d⟩
  simp [unitMat, mat2Mul]

theorem mul_unit (A : Quad R) : mat2Mul A unitMat = A := by
  rcases A with ⟨a, b, c, d⟩
  simp [unitMat, mat2Mul]

theorem trace_swap (A B : Quad R) : mat2Trace (mat2Mul A B) = mat2Trace (mat2Mul B A) := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  simp only [mat2Mul, mat2Trace]
  ring

theorem det_mul (A B : Quad R) : mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  simp only [mat2Mul, mat2Det]
  ring

def asHom (φ : R → R) (h₁ : φ 1 = 1)
    (ha : ∀ a b, φ (a + b) = φ a + φ b)
    (hm : ∀ a b, φ (a * b) = φ a * φ b) : R →+* R where
  toFun := φ
  map_one' := h₁
  map_zero' := add_left_cancel ((ha 0 0).symm.trans (by rw [zero_add, add_zero]))
  map_add' := ha
  map_mul' := hm

def mapMat (φ : R →+* R) (A : Quad R) : Quad R :=
  (φ A.1, φ A.2.1, φ A.2.2.1, φ A.2.2.2)

def addMat (A B : Quad R) : Quad R :=
  (A.1 + B.1, A.2.1 + B.2.1, A.2.2.1 + B.2.2.1, A.2.2.2 + B.2.2.2)

theorem map_mul_mat (φ : R →+* R) (A B : Quad R) :
    mapMat φ (mat2Mul A B) = mat2Mul (mapMat φ A) (mapMat φ B) := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  simp [mapMat, mat2Mul, map_add, map_mul]

theorem conj_add (P Q : Quad R) (φ : R →+* R) (A B : Quad R) :
    twistedConj P Q φ (addMat A B) =
      addMat (twistedConj P Q φ A) (twistedConj P Q φ B) := by
  rcases P with ⟨a, b, c, d⟩
  rcases Q with ⟨e, f, g, h⟩
  rcases A with ⟨i, j, k, l⟩
  rcases B with ⟨m, n, o, p⟩
  simp only [twistedConj, addMat, mat2Mul, map_add, Prod.mk.injEq] <;>
    (repeat' apply And.intro) <;> ring

theorem diag_fixed (σ : R → R) (A : Quad R) :
    twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ A = A ↔
      σ A.1 = A.1 ∧ σ A.2.1 = -A.2.1 ∧ σ A.2.2.1 = -A.2.2.1 ∧ σ A.2.2.2 = A.2.2.2 := by
  rcases A with ⟨a, b, c, d⟩
  simp [twistedConj, mat2Mul, neg_eq_iff_eq_neg]

end OMA.P_mo_83863

open OMA.P_mo_83863

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_83863.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ f g
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩ ⟨e, h, i, j⟩ ⟨k, l, m, n⟩
      simp only [quatMul, Prod.mk.injEq] <;> (repeat' apply And.intro) <;> ring
    · simp [quatMul]
    · rintro ⟨a, b, c, d⟩ ⟨e, h, i, j⟩
      simp only [quatConj, quatMul, Prod.mk.injEq] <;> (repeat' apply And.intro) <;> ring
    · rintro ⟨a, b, c, d⟩
      simp only [quatMul, quatTrace, quatNorm, Prod.mk.injEq] <;>
        (repeat' apply And.intro) <;> ring
    · rintro ⟨a, b, c, d⟩ ⟨e, h, i, j⟩
      simp only [quatNorm, quatMul]
      ring
    · simp [quatTrace, quatMul] <;> ring
  · intro R _ u v g
    constructor <;> simp [quatTrace, quatMul] <;> ring
  · intro R _ f s
    refine ⟨by simp [splitHom], ?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩ ⟨e, h, i, j⟩
      simp only [splitHom, quatMul, mat2Mul, Prod.mk.injEq] <;>
        (repeat' apply And.intro) <;> ring
    · rintro ⟨a, b, c, d⟩
      simp only [mat2Trace, splitHom, quatTrace]
      ring
    · rintro ⟨a, b, c, d⟩
      simp only [mat2Det, splitHom, quatNorm]
      ring
  · intro R _ P Q φ hPQ hQP h₁ ha hm
    change mat2Mul P Q = unitMat at hPQ
    change mat2Mul Q P = unitMat at hQP
    let F := asHom φ h₁ ha hm
    refine ⟨?_, ?_, ?_⟩
    · change mat2Mul (mat2Mul P (mapMat F unitMat)) Q = unitMat
      have hu : mapMat F unitMat = unitMat := by simp [mapMat, unitMat]
      rw [hu, mul_unit, hPQ]
    · intro A B hA hB
      change mat2Mul (mat2Mul P (mapMat F A)) Q = A at hA
      change mat2Mul (mat2Mul P (mapMat F B)) Q = B at hB
      constructor
      · change mat2Mul (mat2Mul P (mapMat F (mat2Mul A B))) Q = mat2Mul A B
        rw [map_mul_mat]
        conv_rhs => rw [← hA, ← hB]
        rw [← mul_assoc_mat (mat2Mul (mat2Mul P (mapMat F A)) Q) (mat2Mul P (mapMat F B)) Q,
          mul_assoc_mat (mat2Mul P (mapMat F A)) Q (mat2Mul P (mapMat F B)),
          ← mul_assoc_mat Q P (mapMat F B), hQP, unit_mul, mul_assoc_mat P (mapMat F A) (mapMat F B)]
      · change twistedConj P Q F (addMat A B) = addMat A B
        rw [conj_add, show twistedConj P Q F A = A from hA,
          show twistedConj P Q F B = B from hB]
    · intro A hA
      change mat2Mul (mat2Mul P (mapMat F A)) Q = A at hA
      have ht : mat2Trace (mapMat F A) = mat2Trace A := by
        calc
          _ = mat2Trace (mat2Mul (mat2Mul P (mapMat F A)) Q) := by
            rw [trace_swap (mat2Mul P (mapMat F A)) Q, ← mul_assoc_mat, hQP, unit_mul]
          _ = _ := congrArg mat2Trace hA
      have hd : mat2Det (mapMat F A) = mat2Det A := by
        calc
          _ = (mat2Det P * mat2Det (mapMat F A)) * mat2Det Q := by
            have h : mat2Det P * mat2Det Q = 1 := by
              rw [← det_mul, hPQ]
              simp [mat2Det, unitMat]
            rw [mul_right_comm, h, one_mul]
          _ = _ := by rw [← det_mul, ← det_mul, hA]
      exact ⟨by change F (mat2Trace A) = _; simpa only [mat2Trace, mapMat, map_add] using ht,
        by change F (mat2Det A) = _; simpa only [mat2Det, mapMat, map_sub, map_mul] using hd⟩
  · intro R _ σ _ _ hm
    refine ⟨diag_fixed σ, ?_⟩
    intro y f hy hf
    subst f
    constructor
    · rintro ⟨a, b, c, d⟩ ⟨e, h, i, j⟩ ⟨k, l, m, n⟩
      simp only [ramOrderMul, Prod.mk.injEq] <;> (repeat' apply And.intro) <;> ring
    · rintro ⟨a, b, c, d⟩ ⟨e, h, i, j⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [mat2Mul, ramOrderMul, Prod.mk.injEq] <;>
          (repeat' apply And.intro) <;> ring
      · simp only [mat2Det]
        ring
      · intro ha hb hc hd
        apply (diag_fixed σ _).2
        exact ⟨ha, by rw [hm, hy, hb, neg_mul], by rw [hm, hy, hc, neg_mul], hd⟩
