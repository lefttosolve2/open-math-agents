import OMAStatements.S_mo_263970
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

-- Crux
-- ∀ (Q : Form2), 0 < Q.1 → formDisc Q < 0 →
--   ∃ (U : Mat2), IsSL2 U ∧ IsReduced (qAct U Q) ∧ formDisc (qAct U Q) = formDisc Q

open OMA.S_mo_263970

private theorem det_mul (U V : Mat2) : mDet (mMul U V) = mDet U * mDet V := by
  simp only [mDet, mMul]
  ring

private theorem act_mul (U V : Mat2) (Q : Form2) :
    qAct V (qAct U Q) = qAct (mMul U V) Q := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [qAct, mMul] <;> ring

private theorem disc_act (U : Mat2) (Q : Form2) :
    formDisc (qAct U Q) = mDet U * mDet U * formDisc Q := by
  simp only [formDisc, qAct, mDet]
  ring

private theorem disc_act_sl (U : Mat2) (Q : Form2) (hU : IsSL2 U) :
    formDisc (qAct U Q) = formDisc Q := by
  change mDet U = 1 at hU
  simp [disc_act, hU]

private theorem form_last_pos (Q : Form2) (ha : 0 < Q.1) (hd : formDisc Q < 0) :
    0 < Q.2.2 := by
  by_contra! hc
  have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * Q.1 by omega) hc
  unfold formDisc at hd
  linarith [mul_self_nonneg Q.2.1]

private def rotation : Mat2 := (0, -1, 1, 0)

private theorem rotation_sl : IsSL2 rotation := by
  norm_num [rotation, IsSL2, mDet]

private theorem act_rotation (Q : Form2) : qAct rotation Q = (Q.2.2, -Q.2.1, Q.1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [qAct, rotation]

private theorem reduce_form (Q : Form2) (ha : 0 < Q.1) (hd : formDisc Q < 0) :
    ∃ U : Mat2, IsSL2 U ∧ IsReduced (qAct U Q) ∧ formDisc (qAct U Q) = formDisc Q := by
  suffices h : ∀ (n : Nat) (P : Form2), P.1.toNat = n → 0 < P.1 → formDisc P < 0 →
      ∃ U : Mat2, IsSL2 U ∧ IsReduced (qAct U P) ∧ formDisc (qAct U P) = formDisc P by
    exact h Q.1.toNat Q rfl ha hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hn hp hdisc
    -- The shear moves the middle coefficient into the interval (-P.1, P.1].
    let k := (P.1 - P.2.1) / (2 * P.1)
    let T : Mat2 := (1, k, 0, 1)
    let R := qAct T P
    have hT : IsSL2 T := by simp [IsSL2, mDet, T]
    have hRa : R.1 = P.1 := by simp [R, T, qAct]
    have hRb : R.2.1 = P.2.1 + 2 * P.1 * k := by simp [R, T, qAct, add_comm]
    have hr0 := Int.emod_nonneg (P.1 - P.2.1) (show 2 * P.1 ≠ 0 by omega)
    have hr1 := Int.emod_lt_of_pos (P.1 - P.2.1) (show 0 < 2 * P.1 by omega)
    have hrEq : (P.1 - P.2.1) % (2 * P.1) + 2 * P.1 * k = P.1 - P.2.1 :=
      Int.emod_add_mul_ediv _ _
    have hlow : -R.1 < R.2.1 := by omega
    have hup : R.2.1 ≤ R.1 := by omega
    have hRpos : 0 < R.1 := by omega
    have hRdisc : formDisc R = formDisc P := disc_act_sl T P hT
    have hRneg : formDisc R < 0 := hRdisc.trans_lt hdisc
    have hRc : 0 < R.2.2 := form_last_pos R hRpos hRneg
    have hTS : IsSL2 (mMul T rotation) := by
      change mDet (mMul T rotation) = 1
      rw [det_mul, hT, rotation_sl, one_mul]
    by_cases hlt : R.2.2 < R.1
    -- The swap lets the induction hypothesis apply to the smaller leading coefficient.
    · let S := qAct rotation R
      have hSa : S.1 = R.2.2 := by simp [S, act_rotation]
      have hSpos : 0 < S.1 := by omega
      have hSneg : formDisc S < 0 := (disc_act_sl rotation R rotation_sl).trans_lt hRneg
      have hSn : S.1.toNat < n := by
        rw [← hn, Int.toNat_lt_toNat hp]
        omega
      obtain ⟨V, hV, hVred, _⟩ := ih S.1.toNat hSn S rfl hSpos hSneg
      have hTSV : IsSL2 (mMul (mMul T rotation) V) := by
        change mDet (mMul (mMul T rotation) V) = 1
        rw [det_mul, hTS, hV, one_mul]
      refine ⟨mMul (mMul T rotation) V, hTSV, ?_, disc_act_sl _ P hTSV⟩
      simpa only [S, R, act_mul] using hVred
    · by_cases htie : R.1 = R.2.2 ∧ R.2.1 < 0
      · refine ⟨mMul T rotation, hTS, ?_, disc_act_sl _ P hTS⟩
        rw [← act_mul]
        change IsReduced (qAct rotation R)
        rw [act_rotation]
        unfold OMA.S_mo_263970.IsReduced
        dsimp only
        omega
      · refine ⟨T, hT, ?_, hRdisc⟩
        have horder : R.1 ≤ R.2.2 := by omega
        have hsign : R.1 = R.2.2 → 0 ≤ R.2.1 := by omega
        exact ⟨hRpos, horder, hlow, hup, hsign⟩


private theorem disc_mat (A : Mat2) :
    formDisc (matToForm A) = mTr A * mTr A - 4 * mDet A := by
  simp only [formDisc, matToForm, mTr, mDet]
  ring

private theorem reconstruction (A : Mat2) : formToMat (mTr A) (matToForm A) = A := by
  rcases A with ⟨a, b, c, d⟩
  change ((a + d - (d - a)) / 2, -(-b), c, (a + d + (d - a)) / 2) = (a, b, c, d)
  rw [show (a + d - (d - a)) / 2 = a by omega, neg_neg,
    show (a + d + (d - a)) / 2 = d by omega]

private theorem square_mod_two (z : Int) : (z * z) % 2 = z % 2 := by
  rw [Int.mul_emod]
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem reconstruct_form (t d : Int) (Q : Form2)
    (hd : formDisc Q = t * t - 4 * d) :
    mTr (formToMat t Q) = t ∧ mDet (formToMat t Q) = d ∧
      matToForm (formToMat t Q) = Q := by
  rcases Q with ⟨a, b, c⟩
  change b * b - 4 * a * c = t * t - 4 * d at hd
  have hdiff : b * b - t * t = 2 * (2 * (a * c - d)) := by nlinarith only [hd]
  have hmod : (b * b) % 2 = (t * t) % 2 := by omega
  rw [square_mod_two, square_mod_two] at hmod
  let x := (t - b) / 2
  let y := (t + b) / 2
  have hx : 2 * x = t - b := by dsimp only [x]; omega
  have hy : 2 * y = t + b := by dsimp only [y]; omega
  change x + y = t ∧ x * y - (-c) * a = d ∧ (a, y - x, -(-c)) = (a, b, c)
  refine ⟨by omega, ?_, ?_⟩
  · have hxy : (2 * x) * (2 * y) = (t - b) * (t + b) := by rw [hx, hy]
    nlinarith only [hd, hxy]
  · rw [show y - x = b by omega, neg_neg]

private theorem form_conj (U A : Mat2) (hU : IsGL2 U) :
    let Q := qAct (mInv U) (matToForm A)
    matToForm (mMul (mMul U A) (mInv U)) =
      (mDet U * Q.1, mDet U * Q.2.1, mDet U * Q.2.2) := by
  rcases hU with h | h <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [matToForm, mMul, mInv, qAct, h] <;> ring

private theorem trace_conj (U A : Mat2) (hU : IsGL2 U) :
    mTr (mMul (mMul U A) (mInv U)) = mTr A := by
  have h : mTr (mMul (mMul U A) (mInv U)) = mDet U * mDet U * mTr A := by
    simp only [mTr, mMul, mInv, mDet]
    ring
  rcases hU with hU | hU <;> rw [h, hU] <;> ring

private theorem det_inv_mat (U : Mat2) : mDet (mInv U) = mDet U * mDet U * mDet U := by
  simp only [mInv, mDet]
  ring

private theorem inv_inv_mat (U : Mat2) (hU : IsGL2 U) : mInv (mInv U) = U := by
  change
    (mDet (mInv U) * (mDet U * U.1), -(mDet (mInv U) * -(mDet U * U.2.1)),
     -(mDet (mInv U) * -(mDet U * U.2.2.1)), mDet (mInv U) * (mDet U * U.2.2.2)) = U
  rw [det_inv_mat]
  rcases hU with hU | hU <;>
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    rw [hU] <;> ring

private theorem inv_sl (U : Mat2) (hU : IsSL2 U) : IsSL2 (mInv U) := by
  change mDet U = 1 at hU
  change mDet (mInv U) = 1
  simp [det_inv_mat, hU]

private theorem mul_assoc_mat (U V W : Mat2) : mMul (mMul U V) W = mMul U (mMul V W) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [mMul] <;> ring

private theorem inv_mul (U V : Mat2) : mInv (mMul U V) = mMul (mInv V) (mInv U) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [mMul, mInv, mDet] <;> ring


private theorem det_conj (U A : Mat2) (hU : IsGL2 U) :
    mDet (mMul (mMul U A) (mInv U)) = mDet A := by
  rcases hU with hU | hU <;> rw [det_mul, det_mul, det_inv_mat, hU] <;> ring

private theorem conj_trans {A B C : Mat2} (hAB : GL2Conj A B) (hBC : GL2Conj B C) :
    GL2Conj A C := by
  obtain ⟨U, hU, rfl⟩ := hAB
  obtain ⟨V, hV, rfl⟩ := hBC
  refine ⟨mMul V U, ?_, ?_⟩
  · rcases hV with hV | hV <;> rcases hU with hU | hU <;>
      norm_num [IsGL2, det_mul, hV, hU]
  · simp only [inv_mul, mul_assoc_mat]

private theorem trace_zero_reduced (A : Mat2) (ht : mTr A = 0) (hd : 0 < mDet A) :
    ∃ C : Mat2, GL2Conj A C ∧ mTr C = 0 ∧ IsReduced (matToForm C) ∧
      formDisc (matToForm C) = -4 * mDet A := by
  have hc : A.2.2.1 ≠ 0 := by
    intro hz
    have hdiag : A.2.2.2 = -A.1 := by
      unfold mTr at ht
      omega
    unfold mDet at hd
    rw [hz, hdiag, mul_zero, sub_zero, mul_neg] at hd
    linarith only [hd, mul_self_nonneg A.1]
  let V : Mat2 := if 0 < A.2.2.1 then (1, 0, 0, 1) else (1, 0, 0, -1)
  let B := mMul (mMul V A) (mInv V)
  have hV : IsGL2 V := by
    dsimp only [V]
    split <;> norm_num [IsGL2, mDet]
  have hBpos : 0 < (matToForm B).1 := by
    by_cases hpos : 0 < A.2.2.1
    · simp [B, V, hpos, matToForm, mMul, mInv, mDet]
    · have hneg : 0 < -A.2.2.1 := by omega
      simpa [B, V, hpos, matToForm, mMul, mInv, mDet] using hneg
  have hBt : mTr B = 0 := (trace_conj V A hV).trans ht
  have hBd : formDisc (matToForm B) = -4 * mDet A := by
    rw [disc_mat, hBt, det_conj V A hV]
    ring
  have hBneg : formDisc (matToForm B) < 0 := by omega
  obtain ⟨U, hU, hred, hdisc⟩ := reduce_form (matToForm B) hBpos hBneg
  let C := mMul (mMul (mInv U) B) (mInv (mInv U))
  have hInv : mDet (mInv U) = 1 := inv_sl U hU
  have hCform : matToForm C = qAct U (matToForm B) := by
    simpa only [C, inv_inv_mat U (Or.inl hU), hInv, one_mul] using
      form_conj (mInv U) B (Or.inl hInv)
  refine ⟨C, conj_trans ⟨V, hV, rfl⟩ ⟨mInv U, Or.inl hInv, rfl⟩,
    (trace_conj (mInv U) B (Or.inl hInv)).trans hBt, ?_, ?_⟩
  · rwa [hCform]
  · rw [hCform, hdisc, hBd]

private theorem reduced_bound (Q : Form2) (h : IsReduced Q) :
    3 * Q.1 * Q.1 ≤ -formDisc Q := by
  obtain ⟨ha, hac, hlo, hhi, _⟩ := h
  have hbb : Q.2.1 * Q.2.1 ≤ Q.1 * Q.1 := by
    nlinarith only [mul_nonneg (show 0 ≤ Q.1 - Q.2.1 by omega)
      (show 0 ≤ Q.1 + Q.2.1 by omega)]
  have hac' := mul_le_mul_of_nonneg_left hac (le_of_lt ha)
  unfold formDisc
  nlinarith only [hbb, hac']

private theorem reduced_four (Q : Form2) (hr : IsReduced Q) (hd : formDisc Q = -4) :
    Q = (1, 0, 1) := by
  rcases Q with ⟨a, b, c⟩
  have hbound := reduced_bound (a, b, c) hr
  rw [hd] at hbound
  change 3 * a * a ≤ -(-4) at hbound
  obtain ⟨ha, _, hlo, hhi, _⟩ := hr
  change 0 < a at ha
  change -a < b at hlo
  change b ≤ a at hhi
  change b * b - 4 * a * c = -4 at hd
  have ha' : a ≤ 1 := by
    by_contra! h
    nlinarith only [hbound, mul_nonneg (show 0 ≤ a - 2 by omega)
      (show 0 ≤ a + 2 by omega)]
  interval_cases a
  interval_cases b <;> norm_num [Prod.mk.injEq] at hd ⊢ <;> omega

private theorem reduced_twenty (Q : Form2) (hr : IsReduced Q) (hd : formDisc Q = -20) :
    Q = (1, 0, 5) ∨ Q = (2, 2, 3) := by
  rcases Q with ⟨a, b, c⟩
  have hbound := reduced_bound (a, b, c) hr
  rw [hd] at hbound
  change 3 * a * a ≤ -(-20) at hbound
  obtain ⟨ha, _, hlo, hhi, _⟩ := hr
  change 0 < a at ha
  change -a < b at hlo
  change b ≤ a at hhi
  change b * b - 4 * a * c = -20 at hd
  have ha' : a ≤ 2 := by
    by_contra! h
    nlinarith only [hbound, mul_nonneg (show 0 ≤ a - 3 by omega)
      (show 0 ≤ a + 3 by omega)]
  interval_cases a <;> interval_cases b <;> norm_num [Prod.mk.injEq] at hd ⊢ <;> omega

private theorem classify_one (A : Mat2) (ht : mTr A = 0) (hd : mDet A = 1) :
    GL2Conj A (0, -1, 1, 0) := by
  obtain ⟨B, hAB, hBt, hBred, hBd⟩ := trace_zero_reduced A ht (by omega)
  norm_num [hd] at hBd
  have hQ := reduced_four (matToForm B) hBred hBd
  have hB : formToMat 0 (matToForm B) = B := by rw [← hBt, reconstruction]
  rw [← hB, hQ] at hAB
  exact hAB

private theorem classify_five (A : Mat2) (ht : mTr A = 0) (hd : mDet A = 5) :
    GL2Conj A (0, -5, 1, 0) ∨ GL2Conj A (-1, -3, 2, 1) := by
  obtain ⟨B, hAB, hBt, hBred, hBd⟩ := trace_zero_reduced A ht (by omega)
  norm_num [hd] at hBd
  have hB : formToMat 0 (matToForm B) = B := by rw [← hBt, reconstruction]
  rw [← hB] at hAB
  rcases reduced_twenty (matToForm B) hBred hBd with hQ | hQ
  · left
    rwa [hQ] at hAB
  · right
    rwa [hQ] at hAB

private theorem distinct_five : ¬ GL2Conj (0, -5, 1, 0) (-1, -3, 2, 1) := by
  rintro ⟨U, hU, hB⟩
  have hcoeff := congrArg Prod.fst (form_conj U (0, -5, 1, 0) hU)
  rw [hB] at hcoeff
  norm_num [matToForm, qAct] at hcoeff
  let x := (mInv U).1
  let y := (mInv U).2.2.1
  change 2 = mDet U * (x * x + 5 * y * y) at hcoeff
  have hpoly : x * x + 5 * y * y = 2 := by
    rcases hU with hU | hU
    · simpa only [hU, one_mul] using hcoeff.symm
    · rw [hU, neg_one_mul] at hcoeff
      nlinarith only [hcoeff, mul_self_nonneg x, mul_self_nonneg y]
  have hy : y = 0 := by
    by_contra h
    have hypos : 0 < y * y := mul_self_pos.mpr h
    have hy1 : 1 ≤ y * y := by omega
    nlinarith only [hpoly, hy1, mul_self_nonneg x]
  simp only [hy, mul_zero, add_zero] at hpoly
  have hxlo : -1 ≤ x := by
    by_contra! h
    nlinarith only [hpoly, mul_nonneg (show 0 ≤ -x - 2 by omega)
      (show 0 ≤ -x + 2 by omega)]
  have hxhi : x ≤ 1 := by
    by_contra! h
    nlinarith only [hpoly, mul_nonneg (show 0 ≤ x - 2 by omega)
      (show 0 ≤ x + 2 by omega)]
  interval_cases x <;> norm_num at hpoly

theorem OMA.solution : type_of% @OMA.S_mo_263970.main := by
  exact ⟨⟨disc_mat, reconstruction, reconstruct_form, form_conj⟩,
    ⟨reduce_form, reduced_bound⟩, classify_one, ⟨classify_five, distinct_five⟩⟩
