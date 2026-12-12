import OMAStatements.S_mo_263970
import Mathlib

open OMA.S_mo_263970

namespace OMA.P_mo_263970

def scale (e : Int) (Q : Form2) : Form2 := (e * Q.1, e * Q.2.1, e * Q.2.2)

theorem det_mul (U V : Mat2) : mDet (mMul U V) = mDet U * mDet V := by
  simp only [mDet, mMul]
  ring

theorem act_mul (U V : Mat2) (Q : Form2) :
    qAct V (qAct U Q) = qAct (mMul U V) Q := by
  simp only [qAct, mMul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem act_scale (U : Mat2) (Q : Form2) (e : Int) :
    qAct U (scale e Q) = scale e (qAct U Q) := by
  simp only [qAct, scale, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem disc_act (U : Mat2) (Q : Form2) :
    formDisc (qAct U Q) = mDet U ^ 2 * formDisc Q := by
  simp only [formDisc, mDet, qAct]
  ring

theorem disc_mat (A : Mat2) : formDisc (matToForm A) = mTr A * mTr A - 4 * mDet A := by
  simp only [formDisc, matToForm, mTr, mDet]
  ring

theorem mat_round (A : Mat2) : formToMat (mTr A) (matToForm A) = A := by
  rcases A with ⟨p,q,r,s⟩
  have hp : (p+s-(s-p))/2 = p := by omega
  have hs : (p+s+(s-p))/2 = s := by omega
  change ((p+s-(s-p))/2, -(-q), r, (p+s+(s-p))/2) = (p,q,r,s)
  rw [hp, hs, neg_neg]

theorem form_round (t d : Int) (Q : Form2) (h : formDisc Q = t * t - 4 * d) :
    mTr (formToMat t Q) = t ∧ mDet (formToMat t Q) = d ∧ matToForm (formToMat t Q) = Q := by
  rcases Q with ⟨a,b,c⟩
  change b*b - 4*a*c = t*t - 4*d at h
  have he : b*b = t*t + 4*(a*c-d) := by nlinarith
  have hs : b*b % 2 = t*t % 2 := by rw [he]; omega
  rw [Int.mul_emod b b, Int.mul_emod t t] at hs
  have hp : b % 2 = t % 2 := by
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hb with hb | hb <;> rcases ht with ht | ht <;>
      rw [hb, ht] at hs ⊢ <;> norm_num at *
  have hm : 2 * ((t - b) / 2) = t - b := by omega
  have ha : 2 * ((t + b) / 2) = t + b := by omega
  have hd : (2 * ((t - b) / 2)) * (2 * ((t + b) / 2)) = (t - b) * (t + b) := by rw [hm, ha]
  simp only [mTr, mDet, matToForm, formToMat, Prod.mk.injEq, true_and]
  change ((t-b)/2 + (t+b)/2 = t) ∧ ((t-b)/2*((t+b)/2) - -c*a = d) ∧
    ((t+b)/2 - (t-b)/2 = b ∧ -(-c) = c)
  exact ⟨by linarith only [hm, ha], by nlinarith only [h, hd],
    by linarith only [hm, ha], neg_neg c⟩

theorem equiv (U A : Mat2) (h : IsGL2 U) :
    matToForm (mMul (mMul U A) (mInv U)) = scale (mDet U) (qAct (mInv U) (matToForm A)) := by
  rcases h with h | h <;>
    simp only [mInv, h, matToForm, mMul, qAct, scale, Prod.mk.injEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem tr_conj (U A : Mat2) (h : IsGL2 U) :
    mTr (mMul (mMul U A) (mInv U)) = mTr A := by
  have htr : mTr (mMul (mMul U A) (mInv U)) = mDet U ^ 2 * mTr A := by
    simp only [mTr, mMul, mInv, mDet]
    ring
  rcases h with h | h <;> rw [htr, h] <;> ring

theorem inv_gl (U : Mat2) (h : IsGL2 U) : mDet (mInv U) = mDet U := by
  have hd : mDet (mInv U) = mDet U ^ 3 := by
    simp only [mInv, mDet]
    ring
  rcases h with h | h <;> rw [hd, h] <;> norm_num

theorem inv_inv (U : Mat2) (h : IsGL2 U) : mInv (mInv U) = U := by
  have hd := inv_gl U h
  change (mDet (mInv U) * (mInv U).2.2.2, -(mDet (mInv U) * (mInv U).2.1),
    -(mDet (mInv U) * (mInv U).2.2.1), mDet (mInv U) * (mInv U).1) = U
  rw [hd]
  rcases U with ⟨p,q,r,s⟩
  rcases h with h | h <;> simp [mInv, h]

theorem act_pos (U : Mat2) (Q : Form2) (hu : IsSL2 U)
    (ha : 0 < Q.1) (hd : formDisc Q < 0) : 0 < (qAct U Q).1 := by
  rcases Q with ⟨a,b,c⟩
  rcases U with ⟨x,z,y,w⟩
  change x*w - z*y = 1 at hu
  change 0 < a at ha
  change b*b - 4*a*c < 0 at hd
  change 0 < a*x*x + b*x*y + c*y*y
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := by rintro rfl; simp at hu
    have hp := mul_pos ha (mul_self_pos.mpr hx)
    nlinarith
  · have hp := mul_pos (show 0 < 4*a*c - b*b by linarith) (mul_self_pos.mpr hy)
    have hsum : 0 < 4*a*(a*x*x + b*x*y + c*y*y) := by
      nlinarith [sq_nonneg (2*a*x + b*y)]
    exact pos_of_mul_pos_right hsum (by positivity)

theorem reduced (Q : Form2) (ha : 0 < Q.1) (hd : formDisc Q < 0) :
    ∃ U : Mat2, IsSL2 U ∧ IsReduced (qAct U Q) ∧ formDisc (qAct U Q) = formDisc Q := by
  classical
  let P (n : Nat) := ∃ U : Mat2, IsSL2 U ∧ (qAct U Q).1 = n
  have hn : ∃ n, P n := by
    exact ⟨Q.1.toNat, (1,0,0,1), by norm_num [IsSL2, mDet], by
      simp [qAct, Int.toNat_of_nonneg ha.le]⟩
  obtain ⟨U, hu, hU⟩ := Nat.find_spec hn
  have hmin (V : Mat2) (hv : IsSL2 V) : (qAct U Q).1 ≤ (qAct V Q).1 := by
    have hp := Int.toNat_of_nonneg (act_pos V Q hv ha hd).le
    have hm := Nat.find_min' hn (show P (qAct V Q).1.toNat from ⟨V,hv,hp.symm⟩)
    rw [hU, ← hp]
    exact_mod_cast hm
  have hu_pos := act_pos U Q hu ha hd
  let a := (qAct U Q).1
  let b := (qAct U Q).2.1
  let k := (a-b)/(2*a)
  let V : Mat2 := mMul U (1,k,0,1)
  let W : Mat2 := mMul V (0,-1,1,0)
  have hv : IsSL2 V := by unfold IsSL2 V; rw [det_mul, hu]; simp [mDet]
  have hw : IsSL2 W := by unfold IsSL2 W; rw [det_mul, hv]; simp [mDet]
  have hshear : qAct V Q = qAct (1,k,0,1) (qAct U Q) := (act_mul U _ Q).symm
  have haV : (qAct V Q).1 = a := by rw [hshear]; simp [qAct, a]
  have hbV : (qAct V Q).2.1 = b+2*a*k := by
    rw [hshear]
    simp [qAct, a, b] <;> ring
  have hW : qAct W Q = ((qAct V Q).2.2, -(qAct V Q).2.1, (qAct V Q).1) := by
    change qAct (mMul V (0,-1,1,0)) Q = _
    rw [← act_mul]
    simp [qAct] <;> ring
  have hc := hmin W hw
  rw [hW] at hc
  change a ≤ (qAct V Q).2.2 at hc
  have hap : 0 < a := hu_pos
  have h2 : 0 < 2*a := by omega
  have kr := Int.emod_lt_of_pos (a-b) h2
  have kn := Int.emod_nonneg (a-b) (ne_of_gt h2)
  have ke := Int.ediv_mul_add_emod (a-b) (2*a)
  change (a-b)/(2*a)*(2*a) + (a-b)%(2*a) = a-b at ke
  have kb : b + 2*a*k = a - (a-b)%(2*a) := by
    dsimp [k]
    rw [mul_comm (2*a)]
    linarith
  have hb₁ : -a < b+2*a*k := by omega
  have hb₂ : b+2*a*k ≤ a := by omega
  by_cases hs : a = (qAct V Q).2.2 ∧ b+2*a*k < 0
  · refine ⟨W, hw, ?_, by rw [disc_act, hw]; ring⟩
    rw [hW, hbV, haV, ← hs.1]
    change 0 < a ∧ a ≤ a ∧ -a < -(b+2*a*k) ∧ -(b+2*a*k) ≤ a ∧ (a = a → 0 ≤ -(b+2*a*k))
    exact ⟨hap, le_rfl, by omega, by omega, fun _ => by omega⟩
  · refine ⟨V, hv, ?_, by rw [disc_act, hv]; ring⟩
    unfold OMA.S_mo_263970.IsReduced
    rw [haV, hbV]
    exact ⟨hap, hc, hb₁, hb₂, fun hh => by omega⟩

theorem bound (Q : Form2) (h : IsReduced Q) : 3 * Q.1 * Q.1 ≤ -formDisc Q := by
  rcases h with ⟨ha,hc,hb₁,hb₂,_⟩
  unfold formDisc
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hb₂) (show 0 ≤ Q.1 + Q.2.1 by linarith)]

theorem positive_reduced (A : Mat2) (hd : formDisc (matToForm A) < 0) :
    ∃ B, GL2Conj A B ∧ IsReduced (matToForm B) ∧
      formDisc (matToForm B) = formDisc (matToForm A) ∧ mTr B = mTr A := by
  let Q := matToForm A
  change formDisc Q < 0 at hd
  have hq : Q.1 ≠ 0 := by
    intro hz
    unfold formDisc at hd
    rw [hz] at hd
    nlinarith [sq_nonneg Q.2.1]
  let e : Int := if 0 < Q.1 then 1 else -1
  have he : e = 1 ∨ e = -1 := by dsimp [e]; split <;> simp
  let D : Mat2 := (e,0,0,1)
  have hD : mDet D = e := by simp [D, mDet]
  have he2 : e*e = 1 := by rcases he with he | he <;> rw [he] <;> decide
  have hpos : 0 < (scale e (qAct D Q)).1 := by
    change 0 < e * (Q.1 * e * e + Q.2.1 * e * 0 + Q.2.2 * 0 * 0)
    have heq : Q.1 * e * e + Q.2.1 * e * 0 + Q.2.2 * 0 * 0 = Q.1 := by
      calc
        _ = Q.1 * (e*e) := by ring
        _ = _ := by rw [he2, mul_one]
    rw [heq]
    dsimp [e]
    split <;> simp_all <;> omega
  have hdisc : formDisc (scale e (qAct D Q)) = formDisc Q := by
    have hscale (F : Form2) : formDisc (scale e F) = e^2 * formDisc F := by
      simp only [formDisc, scale]
      ring
    rw [hscale, disc_act, hD, pow_two, he2]
    simp
  obtain ⟨U, hu, hr, hru⟩ := reduced _ hpos (hdisc ▸ hd)
  let V := mMul D U
  have hV : mDet V = e := by
    change mDet (mMul D U) = e
    rw [det_mul, hD, hu, mul_one]
  have hv : IsGL2 V := by simpa only [IsGL2, hV] using he
  let W := mInv V
  have hW : mDet W = e := (inv_gl V hv).trans hV
  have hw : IsGL2 W := by simpa only [IsGL2, hW] using he
  let B := mMul (mMul W A) (mInv W)
  have hb : matToForm B = qAct U (scale e (qAct D Q)) := by
    change matToForm (mMul (mMul W A) (mInv W)) = _
    rw [equiv _ _ hw, hW]
    change scale e (qAct (mInv (mInv V)) Q) = _
    rw [inv_inv V hv, act_scale, act_mul]
  exact ⟨B, ⟨W, hw, rfl⟩, hb ▸ hr, hb ▸ hru.trans hdisc, tr_conj W A hw⟩

theorem small_forms (Q : Form2) (h : IsReduced Q) (hd : formDisc Q = -4 ∨ formDisc Q = -20) :
    Q = (1,0,1) ∨ Q = (1,0,5) ∨ Q = (2,2,3) := by
  rcases Q with ⟨a,b,c⟩
  have hb := bound _ h
  change b*b - 4*a*c = -4 ∨ b*b - 4*a*c = -20 at hd
  change 3*a*a ≤ -(b*b - 4*a*c) at hb
  rcases h with ⟨ha,hc,hl,hu,_⟩
  change 0 < a at ha
  change a ≤ c at hc
  change -a < b at hl
  change b ≤ a at hu
  have ham : a ≤ 2 := by
    by_contra hh
    have h3 : 0 ≤ (a-3)*(a+3) := mul_nonneg (by omega) (by omega)
    rcases hd with hd | hd <;> nlinarith
  interval_cases a <;> interval_cases b <;>
    norm_num at hd ⊢ <;> omega

theorem distinct : ¬ GL2Conj (0,-5,1,0) (-1,-3,2,1) := by
  rintro ⟨U, hu, hc⟩
  have h := congrArg (fun Q : Form2 => Q.1) (equiv U (0,-5,1,0) hu)
  change (matToForm (mMul (mMul U (0,-5,1,0)) (mInv U))).1 = _ at h
  rw [hc] at h
  generalize mInv U = V at h
  let x := V.1
  let y := V.2.2.1
  change 2 = mDet U * (1*x*x+0*x*y+5*y*y) at h
  have hs (z : Int) (hz : z ≠ 0) : 1 ≤ z*z := by
    exact (Int.add_one_le_iff.mpr (mul_self_pos.mpr hz))
  rcases hu with hu | hu
  · rw [hu] at h
    have hy : y = 0 := by by_contra hy; nlinarith [hs y hy, sq_nonneg x]
    rw [hy] at h
    have hx : x*x = 2 := by nlinarith
    have hxx : 0 ≤ (x-2)*(x+2) ∨ x = -1 ∨ x = 0 ∨ x = 1 := by
      by_cases hh : x ≤ -2
      · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))
      by_cases hh' : 2 ≤ x
      · exact Or.inl (mul_nonneg (by omega) (by omega))
      exact Or.inr (by omega)
    rcases hxx with hxx | hxx | hxx | hxx <;> nlinarith
  · rw [hu] at h
    nlinarith [sq_nonneg x, sq_nonneg y]

theorem classes (A : Mat2) (ht : mTr A = 0) (d : Int) (hd : mDet A = d)
    (hc : d = 1 ∨ d = 5) :
    (d = 1 → GL2Conj A (0,-1,1,0)) ∧
    (d = 5 → GL2Conj A (0,-5,1,0) ∨ GL2Conj A (-1,-3,2,1)) := by
  have hda : formDisc (matToForm A) = -4*d := by rw [disc_mat, ht, hd]; ring
  have hdisc : formDisc (matToForm A) = -4 ∨ formDisc (matToForm A) = -20 := by
    rcases hc with hc | hc <;> rw [hda, hc] <;> norm_num
  obtain ⟨B, hB, hr, hrdisc, htr⟩ := positive_reduced A (by rcases hdisc with h | h <;> omega)
  have hr' := hrdisc.trans hda
  have hback := mat_round B
  rw [htr, ht] at hback
  rcases small_forms _ hr (hrdisc ▸ hdisc) with h | h | h <;>
    rw [h] at hback hr' <;> norm_num [formDisc] at hr' <;>
    rw [← hback] at hB <;> norm_num [formToMat] at hB <;>
    exact ⟨fun hd => by first | exact hB | omega,
      fun hd => by first | exact Or.inl hB | exact Or.inr hB | omega⟩

end OMA.P_mo_263970

open OMA.P_mo_263970

theorem OMA.solution : type_of% @OMA.S_mo_263970.main := by
  exact ⟨⟨disc_mat, mat_round, form_round, equiv⟩, ⟨reduced, bound⟩,
    fun A ht hd => (classes A ht 1 hd (Or.inl rfl)).1 rfl,
    fun A ht hd => (classes A ht 5 hd (Or.inr rfl)).2 rfl, distinct⟩
