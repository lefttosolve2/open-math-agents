import OMAStatements.S_mo_263970
import Mathlib

-- Problem: mo-263970
-- Upstream: https://mathoverflow.net/questions/263970
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_263970
namespace OMA.Aux_mo_263970

lemma disc (A : Mat2) : formDisc (matToForm A) = mTr A * mTr A - 4 * mDet A := by
  unfold formDisc matToForm mTr mDet
  dsimp
  ring

lemma back (A : Mat2) : formToMat (mTr A) (matToForm A) = A := by
  obtain ⟨p,q,r,s⟩ := A
  simp [formToMat, matToForm, mTr]
  omega

lemma forward (t d : ℤ) (Q : Form2) (h : formDisc Q = t*t - 4*d) :
    mTr (formToMat t Q) = t ∧ mDet (formToMat t Q) = d ∧ matToForm (formToMat t Q) = Q := by
  obtain ⟨a,b,c⟩ := Q
  simp only [formDisc] at h
  have sq (x : ℤ) : x*x % 2 = x % 2 := by
    rw [Int.mul_emod]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with e | e <;> rw [e] <;> norm_num
  have p := sq b
  have q := sq t
  have e : b % 2 = t % 2 := by
    rw [← p, ← q]
    have : b*b = t*t + (2*a*c - 2*d)*2 := by linarith
    rw [this, Int.add_mul_emod_self_right]
  have u : 2*((t-b)/2) = t-b := by omega
  have v : 2*((t+b)/2) = t+b := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [formToMat, mTr]
    omega
  · simp only [formToMat, mDet]
    nlinarith [congrArg₂ (· * ·) u v]
  · simp [formToMat, matToForm]
    omega

lemma equiv (U A : Mat2) (h : IsGL2 U) :
    let Q := qAct (mInv U) (matToForm A)
    matToForm (mMul (mMul U A) (mInv U)) =
      (mDet U * Q.1, mDet U * Q.2.1, mDet U * Q.2.2) := by
  rcases h with h | h <;>
    simp only [matToForm, mMul, mInv, h, qAct, Prod.mk.injEq] <;>
    exact ⟨by ring, by ring, by ring⟩

lemma mul (U V : Mat2) : mDet (mMul U V) = mDet U * mDet V := by
  simp only [mMul,mDet]
  ring

lemma act (U V : Mat2) (Q : Form2) :
    qAct (mMul U V) Q = qAct V (qAct U Q) := by
  simp only [mMul,qAct,Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma preserve (U : Mat2) (Q : Form2) (h : IsSL2 U) :
    formDisc (qAct U Q) = formDisc Q := by
  calc
    _ = mDet U ^ 2 * formDisc Q := by
      simp only [formDisc,qAct,mDet]
      ring
    _ = _ := by rw [show mDet U = 1 from h]; ring

lemma reduce (Q : Form2) (ha : 0 < Q.1) (hd : formDisc Q < 0) :
    ∃ U : Mat2, IsSL2 U ∧ OMA.S_mo_263970.IsReduced (qAct U Q) ∧ formDisc (qAct U Q) = formDisc Q := by
  classical
  let P (n : ℕ) := ∃ U, IsSL2 U ∧ 0 < (qAct U Q).1 ∧ (qAct U Q).1 = ↑n
  have ex : ∃ n, P n := by
    refine ⟨Q.1.toNat, (1,0,0,1), by rfl, ?_, ?_⟩ <;> simp [qAct, ha, Int.toNat_of_nonneg ha.le]
  obtain ⟨U,hU,hpos,he⟩ := Nat.find_spec ex
  let a := (qAct U Q).1
  let b := (qAct U Q).2.1
  let k := (a-b) / (2*a)
  let V := mMul U (1,k,0,1)
  have hv : IsSL2 V := by
    unfold V IsSL2
    rw [mul, show mDet U = 1 from hU]
    simp [mDet]
  have va : (qAct V Q).1 = a := by unfold V; rw [act]; simp [qAct,a]
  have vb : (qAct V Q).2.1 = b + 2*a*k := by
    rw [show V = _ from rfl, act]
    simp only [qAct,b,a]
    ring
  change 0 < a at hpos
  have bounds : -a < (qAct V Q).2.1 ∧ (qAct V Q).2.1 ≤ a := by
    rw [vb]
    unfold k
    have hh : 0 < 2*a := by omega
    have eq := Int.emod_add_mul_ediv (a-b) (2*a)
    have lo := Int.emod_nonneg (a-b) hh.ne'
    have hi := Int.emod_lt_of_pos (a-b) hh
    omega
  let W := mMul V (0,-1,1,0)
  have hw : IsSL2 W := by
    unfold W IsSL2
    rw [mul, show mDet V = 1 from hv]
    decide
  have rot : qAct W Q = ((qAct V Q).2.2, -(qAct V Q).2.1, a) := by
    rw [← va]
    unfold W
    rw [act]
    simp only [qAct,Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have hc : 0 < (qAct V Q).2.2 := by
    have hn := (preserve V Q hv).trans_lt hd
    unfold formDisc at hn
    rw [va] at hn
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le h]
  have ac : a ≤ (qAct V Q).2.2 := by
    have hm := Nat.find_min' ex (m := (qAct V Q).2.2.toNat)
      ⟨W,hw,by rw [rot]; exact hc,by rw [rot, Int.toNat_of_nonneg hc.le]⟩
    change a = _ at he
    omega
  by_cases bad : a = (qAct V Q).2.2 ∧ (qAct V Q).2.1 < 0
  · refine ⟨W, hw, ?_, preserve W Q hw⟩
    rw [rot]
    simp only [OMA.S_mo_263970.IsReduced]
    omega
  · refine ⟨V, hv, ?_, preserve V Q hv⟩
    unfold OMA.S_mo_263970.IsReduced
    rw [va]
    omega

lemma bound (Q : Form2) (h : OMA.S_mo_263970.IsReduced Q) : 3 * Q.1 * Q.1 ≤ -formDisc Q := by
  obtain ⟨p,l,r,s,_⟩ := h
  unfold formDisc
  nlinarith [mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ Q.1 + Q.2.1 by omega)]

lemma trace (U A : Mat2) (h : IsGL2 U) :
    mTr (mMul (mMul U A) (mInv U)) = mTr A := by
  calc
    _ = mDet U ^ 2 * mTr A := by
      simp only [mTr,mMul,mInv,mDet]
      ring
    _ = _ := by rcases h with h | h <;> rw [h] <;> ring

lemma classify (A : Mat2) (t : mTr A = 0) (p : 0 < mDet A) :
    ∃ Q, OMA.S_mo_263970.IsReduced Q ∧ formDisc Q = -4 * mDet A ∧
      GL2Conj A (formToMat 0 Q) := by
  let F := matToForm A
  have hd : formDisc F = -4 * mDet A := by unfold F; rw [disc,t]; ring
  have nz : F.1 ≠ 0 := by
    intro z
    unfold formDisc at hd
    rw [z] at hd
    nlinarith [sq_nonneg F.2.1]
  obtain ⟨e,he,hp⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ 0 < e * F.1 := by
    rcases lt_or_gt_of_ne nz with h | h
    · exact ⟨-1,Or.inr rfl,by simpa⟩
    · exact ⟨1,Or.inl rfl,by simpa⟩
  let G : Form2 := (e*F.1,F.2.1,e*F.2.2)
  have dg : formDisc G = -4 * mDet A := by
    rw [← hd]
    unfold G formDisc
    rcases he with h | h <;> rw [h] <;> dsimp <;> ring
  obtain ⟨V,hv,hr,hdv⟩ := reduce G hp (by rw [dg]; omega)
  let B := mMul (1,0,0,e) V
  have db : mDet B = e := by
    unfold B
    rw [mul,show mDet V = 1 from hv]
    simp [mDet]
  have di : mDet (mInv B) = e := by
    simp only [mInv, db]
    simp only [mDet]
    change B.1 * B.2.2.2 - B.2.1 * B.2.2.1 = e at db
    rcases he with h | h <;> rw [h] at db ⊢ <;> linarith
  have ii : mInv (mInv B) = B := by
    conv => lhs; rw [mInv]; rw [di]
    simp only [mInv, db]
    rcases he with h | h <;> rw [h] <;> simp
  have gl : IsGL2 (mInv B) := by unfold IsGL2; rw [di]; exact he
  refine ⟨_,hr,hdv.trans dg,mInv B,gl,?_⟩
  let C := mMul (mMul (mInv B) A) (mInv (mInv B))
  have tc : mTr C = 0 := (trace _ _ gl).trans t
  have fc : matToForm C = qAct V G := by
    unfold C
    rw [equiv _ _ gl]
    rw [di,ii]
    unfold B
    rw [act]
    change (e * (qAct V (qAct (1,0,0,e) F)).1, e * (qAct V (qAct (1,0,0,e) F)).2.1,
      e * (qAct V (qAct (1,0,0,e) F)).2.2) = _
    unfold G
    rcases he with h | h <;> rw [h] <;> simp only [qAct,Prod.mk.injEq] <;>
      exact ⟨by ring, by ring, by ring⟩
  exact (back C).symm.trans (by rw [tc,fc])

lemma distinct : ¬ GL2Conj (0,-5,1,0) (-1,-3,2,1) := by
  rintro ⟨U,hu,h⟩
  have eq := equiv U (0,-5,1,0) hu
  rw [h] at eq
  have f := congrArg Prod.fst eq
  generalize (mInv U) = V at f
  simp [matToForm,qAct] at f
  let x := V.1
  let y := V.2.2.1
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  change 2 = mDet U * (x*x + 5*y*y) at f
  rcases hu with e | e <;> rw [e] at f
  · have z : y = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with l | l <;> nlinarith
    rw [z] at f
    rcases le_or_gt x (-2) with l | l
    · nlinarith
    rcases le_or_gt 2 x with k | k
    · nlinarith
    interval_cases x <;> norm_num at f
  · nlinarith

end OMA.Aux_mo_263970
open OMA.Aux_mo_263970

theorem OMA.solution : type_of% @OMA.S_mo_263970.main := by
  refine ⟨⟨disc,back,forward,OMA.Aux_mo_263970.equiv⟩,⟨reduce,bound⟩,?_,?_,distinct⟩
  · intro A t d
    obtain ⟨⟨a,b,c⟩,hr,hd,h⟩ := classify A t (by omega)
    have hb := bound _ hr
    rw [hd,d] at hb
    rw [d] at hd
    simp only [OMA.S_mo_263970.IsReduced,formDisc] at hr hd hb
    obtain ⟨ha,_,hl,hu,_⟩ := hr
    have ea : a = 1 := by nlinarith
    subst a
    have ec : b = 0 ∧ c = 1 := by interval_cases b <;> norm_num at hd <;> omega
    rw [ec.1,ec.2] at h
    exact h
  · intro A t d
    obtain ⟨⟨a,b,c⟩,hr,hd,h⟩ := classify A t (by omega)
    have hb := bound _ hr
    rw [hd,d] at hb
    rw [d] at hd
    simp only [OMA.S_mo_263970.IsReduced,formDisc] at hr hd hb
    obtain ⟨ha,_,hl,hu,_⟩ := hr
    have ea : a ≤ 2 := by nlinarith
    interval_cases a
    · have ec : b = 0 ∧ c = 5 := by interval_cases b <;> norm_num at hd <;> omega
      rw [ec.1,ec.2] at h
      exact Or.inl h
    · have ec : b = 2 ∧ c = 3 := by interval_cases b <;> norm_num at hd <;> omega
      rw [ec.1,ec.2] at h
      exact Or.inr h
