import OMAStatements.S_mo_513914
import Mathlib

-- Problem: mo-513914
-- Upstream: https://mathoverflow.net/questions/513914
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_513914
namespace OMA.Aux_mo_513914
variable {F : Type} [Field F]

lemma dm (X Y : Mat2 F) : det2 (matMul X Y) = det2 X * det2 Y := by
  dsimp [det2, matMul]
  ring

lemma dt (X : Mat2 F) : det2 (matTrans X) = det2 X := by
  dsimp [det2, matTrans]
  ring

lemma dp (A B : SL2 F) (X : Mat2 F) : det2 (phiAction A B X) = det2 X := by
  rw [phiAction, dm, dm, dt, A.det_eq_one, B.det_eq_one, one_mul, mul_one]

lemma nonzero (A : SL2 F) (h : A.mat.a21 = 0) : A.mat.a11 ≠ 0 := by
  intro e
  have d := A.det_eq_one
  simp [det2,h,e] at d

lemma col (A : SL2 F) (x : F) (h : x * A.mat.a11 = 0)
    (k : x * A.mat.a21 = 0) : x = 0 := by
  by_contra e
  exact nonzero A ((mul_eq_zero.mp k).resolve_left e) ((mul_eq_zero.mp h).resolve_left e)

lemma kernel (A B : SL2 F) (h : ∀ X, phiAction A B X = X) :
    (A = sl2One F ∧ B = sl2One F) ∨ (A = sl2NegOne F ∧ B = sl2NegOne F) := by
  have p := h ⟨1,0,0,0⟩
  have q := h ⟨0,0,0,1⟩
  have r := h ⟨0,1,0,0⟩
  simp [phiAction,matMul,matTrans] at p q r
  have a := left_ne_zero_of_mul_eq_one p.1
  have b := right_ne_zero_of_mul_eq_one p.1
  have d := right_ne_zero_of_mul_eq_one q.2.2.2
  have u := p.2.1.resolve_left a
  have v := p.2.2.1.resolve_right b
  have w := q.2.1.resolve_right d
  have z := r.1.resolve_left a
  have t := mul_right_cancel₀ d (r.2.1.trans q.2.2.2.symm)
  have s := mul_left_cancel₀ a (p.1.trans r.2.1.symm)
  have e := A.det_eq_one
  simp only [det2,w,zero_mul,sub_zero,← t] at e
  have j := mul_left_cancel₀ a (p.1.trans e.symm)
  obtain ⟨⟨aa,ab,ac,ad⟩,ha⟩ := A
  obtain ⟨⟨ba,bb,bc,bd⟩,hb⟩ := B
  rcases mul_self_eq_one_iff.mp e with l|l <;>
    simp only at u v w z t s j l <;> subst_vars <;>
    simp [sl2One,sl2NegOne,matNeg,matOne]

end OMA.Aux_mo_513914
open OMA.Aux_mo_513914

theorem OMA.solution : type_of% @OMA.S_mo_513914.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F inst
    refine ⟨dp, ?_, ?_, ?_⟩
    · intro A C B D X
      simp only [phiAction,sl2Mul,matMul,matTrans,Mat2.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · intro X
      simp [phiAction,sl2One,matOne,matMul,matTrans]
    · intro A B
      refine ⟨kernel A B, ?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) X <;>
        simp [phiAction,sl2One,sl2NegOne,matNeg,matOne,matMul,matTrans]
  · intro F inst
    refine ⟨dt, fun _ => rfl, ?_, fun A B X => by rw [dp]⟩
    intro A B X
    simp only [phiAction,matMul,matTrans,Mat2.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro F inst
    refine ⟨?_, ?_, ?_, fun _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B
      constructor
      · rintro ⟨c,_,e⟩
        simp only [phiAction,matE11,matMul,matTrans,matSmul,mul_zero,mul_one,
          zero_mul,add_zero,Mat2.mk.injEq] at e
        exact ⟨col B _ e.2.2.1 e.2.2.2, col A _ (mul_comm _ _ |>.trans e.2.1)
          (mul_comm _ _ |>.trans e.2.2.2)⟩
      · rintro ⟨ha,hb⟩
        refine ⟨_, mul_ne_zero (nonzero A ha) (nonzero B hb), ?_⟩
        unfold IsUpperTri at ha hb
        simp [phiAction,matE11,matMul,matTrans,matSmul,ha,hb]
    · rintro X ⟨a,b⟩
      simp [det2,a,b]
    · rintro X ⟨a,b⟩
      simp [det2,a,b]
    · intro A B
      constructor
      · intro h
        have e := h (matE11 F) ⟨rfl,rfl⟩
        simp only [InWL,phiAction,matE11,matMul,matTrans,mul_zero,mul_one,zero_mul,add_zero] at e
        exact col B _ e.1 e.2
      · unfold IsUpperTri
        rintro h X ⟨a,b⟩
        simp [InWL,phiAction,matMul,matTrans,h,a,b]
    · intro A B
      constructor
      · intro h
        have e := h (matE11 F) ⟨rfl,rfl⟩
        simp only [InWR,phiAction,matE11,matMul,matTrans,mul_zero,mul_one,zero_mul,add_zero] at e
        exact col A _ ((mul_comm _ _).trans e.1) ((mul_comm _ _).trans e.2)
      · unfold IsUpperTri
        rintro h X ⟨a,b⟩
        simp [InWR,phiAction,matMul,matTrans,h,a,b]
    · intro A B
      have m : phiAction A B (matOne F) = matMul A.mat (matTrans B.mat) := by
        simp [phiAction,matMul,matOne]
      rw [← m]
      constructor
      · rintro ⟨c,_,e⟩
        have d := dp A B (matOne F)
        rw [e] at d
        simp [det2,matSmul,matOne,mul_self_eq_one_iff] at d
        rcases d with rfl|rfl <;> rw [e] <;> simp [matSmul,matOne,matNeg]
      · rintro (e|e)
        · exact ⟨1,one_ne_zero,by simpa [matSmul,matOne] using e⟩
        · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by simpa [matSmul,matOne,matNeg] using e⟩
    · rintro X Y ⟨a,b⟩ ⟨c,d⟩
      simp [det2,matAdd,a,b,c,d,sub_eq_add_neg]
    · rintro A B X (⟨⟨a,b⟩,⟨c,d⟩⟩|⟨⟨a,b⟩,⟨c,d⟩⟩) <;>
        constructor <;> rintro ⟨e,f⟩ <;>
        simp [IsDiag,IsAntiDiag,phiAction,matMul,matTrans,a,b,c,d,e,f]
    · rintro A B X (⟨⟨a,b⟩,⟨c,d⟩⟩|⟨⟨a,b⟩,⟨c,d⟩⟩) <;>
        constructor <;> rintro ⟨e,f⟩ <;>
        simp [IsDiag,IsAntiDiag,phiAction,matMul,matTrans,a,b,c,d,e,f]
  · intro G K H
    have io (L : Grp) : L.inv L.one = L.one := by
      simpa only [L.mul_one] using L.inv_mul L.one
    refine ⟨⟨H.one_mem, ?_, ?_, ?_⟩, ⟨H.one_mem, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b ha hb
      simpa only [K.one_mul] using H.mul_mem ha hb
    · intro a ha
      simpa only [io K] using H.inv_mem ha
    · intro g n hn
      obtain ⟨k,h⟩ := H.surj_left g
      simpa only [K.mul_one,K.mul_inv] using H.mul_mem (H.mul_mem h hn) (H.inv_mem h)
    · intro a b ha hb
      simpa only [G.one_mul] using H.mul_mem ha hb
    · intro a ha
      simpa only [io G] using H.inv_mem ha
    · intro k n hn
      obtain ⟨g,h⟩ := H.surj_right k
      simpa only [G.mul_one,G.mul_inv] using H.mul_mem (H.mul_mem h hn) (H.inv_mem h)
    · intro a b c d h k
      have l := H.mul_mem (H.inv_mem h) k
      constructor
      · intro t
        simpa only [G.inv_mul,io K,K.one_mul] using H.mul_mem (H.inv_mem t) l
      · intro t
        simpa only [K.inv_mul,io G,G.one_mul] using H.mul_mem (H.inv_mem t) l
    · intro a b c d h p q
      simpa only [G.mul_one,K.one_mul,← G.mul_assoc,← K.mul_assoc,G.mul_inv,
        K.mul_inv,G.one_mul] using H.mul_mem h (H.mul_mem p q)
