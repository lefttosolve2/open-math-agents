import OMAStatements.S_mo_263970

/-!
# Proof of MathOverflow 263970: Computing Conjugacy Classes of Matrices over ℤ

Constructive proof of all four parts of `OMA.S_mo_263970.main`:
1. Latimer–MacDuffee / Gauss bijection and `GL₂(ℤ)`-equivariance.
2. Gauss reduction theorem (by induction on `a.natAbs`) and finiteness bound `3a² ≤ -Δ`.
3. Class number 1 for `f(X) = X² + 1` (`Δ = -4`).
4. Class number 2 for `f(X) = X² + 5` (`Δ = -20`) with explicit non-conjugacy separation.
-/

namespace OMA.P_mo_263970

open OMA.S_mo_263970

private theorem int_lt_or_ge (x y : Int) : x < y ∨ y ≤ x := by omega

private theorem mMul_assoc (A B C : Mat2) : mMul (mMul A B) C = mMul A (mMul B C) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  simp only [mMul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem mDet_mul (U V : Mat2) : mDet (mMul U V) = mDet U * mDet V := by
  rcases U with ⟨a, b, c, d⟩
  rcases V with ⟨e, f, g, h⟩
  simp only [mMul, mDet]
  ring

private theorem isSL2_mul {U V : Mat2} (hU : IsSL2 U) (hV : IsSL2 V) : IsSL2 (mMul U V) := by
  simp only [IsSL2] at hU hV ⊢
  rw [mDet_mul, hU, hV]
  ring

private theorem isGL2_mul {U V : Mat2} (hU : IsGL2 U) (hV : IsGL2 V) : IsGL2 (mMul U V) := by
  simp only [IsGL2, mDet_mul]
  rcases hU with hU | hU <;> rcases hV with hV | hV <;> simp only [hU, hV] <;> omega

private theorem mDet_inv {U : Mat2} (hU : IsGL2 U) : mDet (mInv U) = mDet U := by
  rcases U with ⟨a, b, c, d⟩
  rcases hU with hU | hU
  · simp only [mInv, hU]
    simp only [mDet] at hU ⊢
    calc
      1 * d * (1 * a) - -(1 * b) * -(1 * c) = a * d - b * c := by ring
      _ = 1 := hU
  · simp only [mInv, hU]
    simp only [mDet] at hU ⊢
    calc
      -1 * d * (-1 * a) - -(-1 * b) * -(-1 * c) = a * d - b * c := by ring
      _ = -1 := hU

private theorem isGL2_inv {U : Mat2} (hU : IsGL2 U) : IsGL2 (mInv U) := by
  simp only [IsGL2, mDet_inv hU]
  exact hU

private theorem mInv_inv {U : Mat2} (hU : IsGL2 U) : mInv (mInv U) = U := by
  have hdet : mDet (mInv U) = mDet U := mDet_inv hU
  rw [mInv, hdet]
  rcases U with ⟨a, b, c, d⟩
  rcases hU with hU | hU
  · simp only [mInv, hU]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · simp only [mInv, hU]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem mInv_mul {U V : Mat2} (hU : IsGL2 U) (hV : IsGL2 V) :
    mInv (mMul U V) = mMul (mInv V) (mInv U) := by
  have hdet : mDet (mMul U V) = mDet U * mDet V := mDet_mul U V
  rcases U with ⟨a, b, c, d⟩
  rcases V with ⟨e, f, g, h⟩
  rcases hU with hU | hU <;> rcases hV with hV | hV
  · rw [mInv, hdet, hU, hV]
    simp only [mInv, hU, hV, mMul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · rw [mInv, hdet, hU, hV]
    simp only [mInv, hU, hV, mMul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · rw [mInv, hdet, hU, hV]
    simp only [mInv, hU, hV, mMul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · rw [mInv, hdet, hU, hV]
    simp only [mInv, hU, hV, mMul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem mMul_inv_left {U : Mat2} (hU : IsGL2 U) :
    mMul (mInv U) U = (1, 0, 0, 1) := by
  rcases U with ⟨a, b, c, d⟩
  rcases hU with hU | hU
  · simp only [mInv, hU, mMul]
    simp only [mDet] at hU
    refine Prod.ext ?_ (Prod.ext (by ring) (Prod.ext (by ring) ?_))
    · calc
        1 * d * a + -(1 * b) * c = a * d - b * c := by ring
        _ = 1 := hU
    · calc
        -(1 * c) * b + 1 * a * d = a * d - b * c := by ring
        _ = 1 := hU
  · simp only [mInv, hU, mMul]
    simp only [mDet] at hU
    refine Prod.ext ?_ (Prod.ext (by ring) (Prod.ext (by ring) ?_))
    · calc
        -1 * d * a + -(-1 * b) * c = -(a * d - b * c) := by ring
        _ = 1 := by omega
    · calc
        -(-1 * c) * b + -1 * a * d = -(a * d - b * c) := by ring
        _ = 1 := by omega

private theorem mMul_id_left (A : Mat2) : mMul (1, 0, 0, 1) A = A := by
  rcases A with ⟨p, q, r, s⟩
  simp only [mMul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem mMul_id_right (A : Mat2) : mMul A (1, 0, 0, 1) = A := by
  rcases A with ⟨p, q, r, s⟩
  simp only [mMul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem gl2Conj_trans {A B C : Mat2} (h1 : GL2Conj A B) (h2 : GL2Conj B C) :
    GL2Conj A C := by
  rcases h1 with ⟨U, hU, rfl⟩
  rcases h2 with ⟨V, hV, rfl⟩
  refine ⟨mMul V U, isGL2_mul hV hU, ?_⟩
  rw [mInv_mul hV hU]
  simp only [mMul_assoc]

private theorem gl2Conj_symm {A B : Mat2} (h : GL2Conj A B) : GL2Conj B A := by
  rcases h with ⟨U, hU, rfl⟩
  refine ⟨mInv U, isGL2_inv hU, ?_⟩
  rw [mInv_inv hU]
  calc
    mMul (mMul (mInv U) (mMul (mMul U A) (mInv U))) U
      = mMul (mMul (mInv U) U) (mMul A (mMul (mInv U) U)) := by simp only [mMul_assoc]
    _ = mMul (1, 0, 0, 1) (mMul A (1, 0, 0, 1)) := by rw [mMul_inv_left hU]
    _ = A := by rw [mMul_id_right, mMul_id_left]

private theorem mTr_conj {U A : Mat2} (hU : IsGL2 U) :
    mTr (mMul (mMul U A) (mInv U)) = mTr A := by
  rcases U with ⟨a, b, c, d⟩
  rcases A with ⟨p, q, r, s⟩
  rcases hU with hU | hU
  · simp only [mInv, hU, mMul, mTr]
    simp only [mDet] at hU
    calc
      (a * p + b * r) * (1 * d) + (a * q + b * s) * -(1 * c) +
          ((c * p + d * r) * -(1 * b) + (c * q + d * s) * (1 * a))
        = (p + s) * (a * d - b * c) := by ring
      _ = (p + s) * 1 := by rw [hU]
      _ = p + s := by ring
  · simp only [mInv, hU, mMul, mTr]
    simp only [mDet] at hU
    calc
      (a * p + b * r) * (-1 * d) + (a * q + b * s) * -(-1 * c) +
          ((c * p + d * r) * -(-1 * b) + (c * q + d * s) * (-1 * a))
        = -(p + s) * (a * d - b * c) := by ring
      _ = -(p + s) * (-1) := by rw [hU]
      _ = p + s := by ring

private theorem mDet_conj {U A : Mat2} (hU : IsGL2 U) :
    mDet (mMul (mMul U A) (mInv U)) = mDet A := by
  rw [mDet_mul, mDet_mul, mDet_inv hU]
  rcases hU with hU | hU <;> simp only [hU] <;> ring

private theorem qAct_mul (U V : Mat2) (Q : Form2) :
    qAct V (qAct U Q) = qAct (mMul U V) Q := by
  rcases U with ⟨a, b, c, d⟩
  rcases V with ⟨e, f, g, h⟩
  rcases Q with ⟨q1, q2, q3⟩
  simp only [qAct, mMul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem formDisc_qAct (U : Mat2) (Q : Form2) :
    formDisc (qAct U Q) = mDet U * mDet U * formDisc Q := by
  rcases U with ⟨a, b, c, d⟩
  rcases Q with ⟨q1, q2, q3⟩
  simp only [formDisc, qAct, mDet]
  ring

private theorem formDisc_qAct_sl2 {U : Mat2} (hU : IsSL2 U) (Q : Form2) :
    formDisc (qAct U Q) = formDisc Q := by
  rw [formDisc_qAct, hU]
  ring

private theorem part1_disc (A : Mat2) :
    formDisc (matToForm A) = mTr A * mTr A - 4 * mDet A := by
  rcases A with ⟨p, q, r, s⟩
  simp only [formDisc, matToForm, mTr, mDet]
  ring

private theorem part1_left_inv (A : Mat2) :
    formToMat (mTr A) (matToForm A) = A := by
  rcases A with ⟨p, q, r, s⟩
  simp only [formToMat, mTr, matToForm]
  refine Prod.ext (by dsimp only; omega)
    (Prod.ext (by dsimp only; omega) (Prod.ext rfl (by dsimp only; omega)))

private theorem part1_right_inv (t d : Int) (Q : Form2)
    (h : formDisc Q = t * t - 4 * d) :
    mTr (formToMat t Q) = t ∧ mDet (formToMat t Q) = d ∧ matToForm (formToMat t Q) = Q := by
  rcases Q with ⟨a, b, c⟩
  simp only [formDisc] at h
  have hmod : b % 2 = t % 2 := by
    let kb : Int := b / 2
    let kt : Int := t / 2
    have hbr : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have htr : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hbr with hbr | hbr <;> rcases htr with htr | htr
    · omega
    · have hb0 : b = 2 * kb := by dsimp only [kb]; omega
      have ht1 : t = 2 * kt + 1 := by dsimp only [kt]; omega
      have h1 : b * b = 4 * (kb * kb) := by rw [hb0]; ring
      have h2 : t * t = 4 * (kt * kt + kt) + 1 := by rw [ht1]; ring
      have h3 : 4 * (kb * kb) - 4 * a * c = 4 * (kt * kt + kt) + 1 - 4 * d := by
        rw [← h1, ← h2]; exact h
      have h4 : 4 * (kb * kb - a * c - (kt * kt + kt) + d) = 1 := by
        calc
          4 * (kb * kb - a * c - (kt * kt + kt) + d)
            = (4 * (kb * kb) - 4 * a * c) - (4 * (kt * kt + kt) - 4 * d) := by ring
          _ = (4 * (kt * kt + kt) + 1 - 4 * d) - (4 * (kt * kt + kt) - 4 * d) := by rw [h3]
          _ = 1 := by ring
      omega
    · have hb1 : b = 2 * kb + 1 := by dsimp only [kb]; omega
      have ht0 : t = 2 * kt := by dsimp only [kt]; omega
      have h1 : b * b = 4 * (kb * kb + kb) + 1 := by rw [hb1]; ring
      have h2 : t * t = 4 * (kt * kt) := by rw [ht0]; ring
      have h3 : 4 * (kb * kb + kb) + 1 - 4 * a * c = 4 * (kt * kt) - 4 * d := by
        rw [← h1, ← h2]; exact h
      have h4 : 4 * (kt * kt - d - (kb * kb + kb) + a * c) = 1 := by
        calc
          4 * (kt * kt - d - (kb * kb + kb) + a * c)
            = (4 * (kt * kt) - 4 * d) - (4 * (kb * kb + kb) - 4 * a * c) := by ring
          _ = (4 * (kb * kb + kb) + 1 - 4 * a * c) - (4 * (kb * kb + kb) - 4 * a * c) := by
              rw [← h3]
          _ = 1 := by ring
      omega
    · omega
  have hx : 2 * ((t - b) / 2) = t - b := by omega
  have hy : 2 * ((t + b) / 2) = t + b := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [formToMat, mTr]; omega
  · simp only [formToMat, mDet]
    have h4 : 4 * (((t - b) / 2) * ((t + b) / 2) - -c * a) = 4 * d := by
      calc
        4 * (((t - b) / 2) * ((t + b) / 2) - -c * a)
          = (2 * ((t - b) / 2)) * (2 * ((t + b) / 2)) + 4 * a * c := by ring
        _ = (t - b) * (t + b) + 4 * a * c := by rw [hx, hy]
        _ = t * t - (b * b - 4 * a * c) := by ring
        _ = t * t - (t * t - 4 * d) := by rw [h]
        _ = 4 * d := by ring
    omega
  · simp only [formToMat, matToForm]
    refine Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

private theorem part1_equiv (U A : Mat2) (hU : IsGL2 U) :
    let Q' := qAct (mInv U) (matToForm A)
    matToForm (mMul (mMul U A) (mInv U)) =
      (mDet U * Q'.1, mDet U * Q'.2.1, mDet U * Q'.2.2) := by
  rcases U with ⟨a, b, c, d⟩
  rcases A with ⟨p, q, r, s⟩
  rcases hU with hU | hU
  · simp only [mInv, hU, mMul, matToForm, qAct]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · simp only [mInv, hU, mMul, matToForm, qAct]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases int_lt_or_ge x 0 with hx | hx
  · have h : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have heq : (-x) * (-x) = x * x := by ring
    omega
  · exact Int.mul_nonneg hx hx

private theorem pos_of_mul_pos_right {a c : Int} (ha : 0 < a) (hac : 0 < 4 * a * c) : 0 < c := by
  rcases int_lt_or_ge 0 c with hc | hc
  · exact hc
  · have h1 : 0 ≤ (4 * a) * (-c) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (4 * a) * (-c) = -(4 * a * c) := by ring
    omega

private theorem gauss_reduce_aux :
    ∀ n : Nat, ∀ Q : Form2, Q.1.natAbs ≤ n → 0 < Q.1 → formDisc Q < 0 →
      ∃ U : Mat2, IsSL2 U ∧ IsReduced (qAct U Q) ∧ formDisc (qAct U Q) = formDisc Q
  | 0, Q, hn, ha, _ => by omega
  | n + 1, Q, hn, ha, hΔ => by
    rcases Q with ⟨a, b, c⟩
    dsimp only at hn ha hΔ
    let k : Int := (a - b) / (2 * a)
    let T : Mat2 := (1, k, 0, 1)
    have hT : IsSL2 T := by simp only [T, IsSL2, mDet]; ring
    let Q₁ : Form2 := qAct T (a, b, c)
    have hQ1_eq : Q₁ = (a, 2 * a * k + b, a * k * k + b * k + c) := by
      simp only [Q₁, T, qAct]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hdisc1 : formDisc Q₁ = formDisc (a, b, c) := formDisc_qAct_sl2 hT (a, b, c)
    let b' : Int := 2 * a * k + b
    let c' : Int := a * k * k + b * k + c
    have hb'_bounds : -a < b' ∧ b' ≤ a := by
      have h2a : 0 < 2 * a := by omega
      have hr0 : 0 ≤ (a - b) % (2 * a) := Int.emod_nonneg (a - b) (by omega)
      have hr1 : (a - b) % (2 * a) < 2 * a := Int.emod_lt_of_pos (a - b) h2a
      have hdiv : 2 * a * k + (a - b) % (2 * a) = a - b := Int.mul_ediv_add_emod (a - b) (2 * a)
      have hb'eq : b' = a - (a - b) % (2 * a) := by
        dsimp only [b']
        omega
      omega
    have hc'_pos : 0 < c' := by
      have hdisc' : b' * b' - 4 * a * c' < 0 := by
        have h1 : formDisc Q₁ = b' * b' - 4 * a * c' := by
          rw [hQ1_eq]; rfl
        omega
      have hsq : 0 ≤ b' * b' := int_sq_nonneg b'
      exact pos_of_mul_pos_right ha (by omega)
    rcases int_lt_or_ge c' a with hc_lt | hc_ge
    · let S : Mat2 := (0, -1, 1, 0)
      have hS : IsSL2 S := by simp only [S, IsSL2, mDet]; ring
      let Q₂ : Form2 := qAct S Q₁
      have hQ2_eq : Q₂ = (c', -b', a) := by
        rw [show Q₂ = qAct S Q₁ from rfl, hQ1_eq]
        simp only [S, qAct, b', c']
        refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
      have hdisc2 : formDisc Q₂ = formDisc (a, b, c) := by
        rw [show Q₂ = qAct S Q₁ from rfl, formDisc_qAct_sl2 hS Q₁, hdisc1]
      have hc'_nat : Q₂.1.natAbs ≤ n := by
        rw [hQ2_eq]; dsimp only; omega
      have hQ2_pos : 0 < Q₂.1 := by rw [hQ2_eq]; exact hc'_pos
      have hQ2_Δ : formDisc Q₂ < 0 := by omega
      rcases gauss_reduce_aux n Q₂ hc'_nat hQ2_pos hQ2_Δ with ⟨W, hW, hred, hdiscW⟩
      refine ⟨mMul (mMul T S) W, isSL2_mul (isSL2_mul hT hS) hW, ?_, ?_⟩
      · rw [← qAct_mul, ← qAct_mul]
        exact hred
      · rw [← qAct_mul, ← qAct_mul]
        exact hdiscW.trans hdisc2
    · rcases int_lt_or_ge b' 0 with hb_neg | hb_nonneg
      · rcases int_lt_or_ge a c' with ha_lt | ha_ge
        · refine ⟨T, hT, ?_, hdisc1⟩
          rw [show qAct T (a, b, c) = Q₁ from rfl, hQ1_eq]
          refine ⟨ha, hc_ge, hb'_bounds.1, hb'_bounds.2, ?_⟩
          intro heq
          dsimp only at heq
          omega
        · let S : Mat2 := (0, -1, 1, 0)
          have hS : IsSL2 S := by simp only [S, IsSL2, mDet]; ring
          refine ⟨mMul T S, isSL2_mul hT hS, ?_, ?_⟩
          · rw [← qAct_mul, show qAct T (a, b, c) = Q₁ from rfl, hQ1_eq]
            have hSQ : qAct S (a, b', c') = (c', -b', a) := by
              simp only [S, qAct]
              refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
            rw [hSQ]
            refine ⟨hc'_pos, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
            intro _
            dsimp only
            omega
          · rw [← qAct_mul, formDisc_qAct_sl2 hS, hdisc1]
      · refine ⟨T, hT, ?_, hdisc1⟩
        rw [show qAct T (a, b, c) = Q₁ from rfl, hQ1_eq]
        refine ⟨ha, hc_ge, hb'_bounds.1, hb'_bounds.2, ?_⟩
        intro _
        exact hb_nonneg

private theorem part2_gauss_reduce (Q : Form2) (ha : 0 < Q.1) (hΔ : formDisc Q < 0) :
    ∃ U : Mat2, IsSL2 U ∧ IsReduced (qAct U Q) ∧ formDisc (qAct U Q) = formDisc Q :=
  gauss_reduce_aux Q.1.natAbs Q (Nat.le_refl _) ha hΔ

private theorem part2_bound (Q : Form2) (hR : IsReduced Q) :
    3 * Q.1 * Q.1 ≤ -formDisc Q := by
  rcases Q with ⟨a, b, c⟩
  rcases hR with ⟨ha, hac, hb1, hb2, _⟩
  dsimp only at ha hac hb1 hb2 ⊢
  simp only [formDisc]
  have h1 : 0 ≤ (a - b) * (a + b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ a * (c - a) := Int.mul_nonneg (by omega) (by omega)
  have hid : - (b * b - 4 * a * c) - 3 * a * a = (a - b) * (a + b) + 4 * (a * (c - a)) := by ring
  omega

private theorem reduce_matrix_to_reduced {A : Mat2} {d : Int}
    (htr : mTr A = 0) (hdet : mDet A = d) (hd : 0 < d) :
    ∃ B : Mat2, GL2Conj A B ∧ mTr B = 0 ∧ mDet B = d ∧ IsReduced (matToForm B) := by
  have hQ_disc : formDisc (matToForm A) = -4 * d := by
    rw [part1_disc, htr, hdet]; ring
  have ha_ne : (matToForm A).1 ≠ 0 := by
    intro h0
    have h1 : formDisc (matToForm A) = (matToForm A).2.1 * (matToForm A).2.1 := by
      simp only [formDisc, h0]; ring
    have hsq : 0 ≤ (matToForm A).2.1 * (matToForm A).2.1 := int_sq_nonneg _
    omega
  have step_pos : ∀ M : Mat2, mTr M = 0 → mDet M = d → 0 < (matToForm M).1 →
      ∃ B : Mat2, GL2Conj M B ∧ mTr B = 0 ∧ mDet B = d ∧ IsReduced (matToForm B) := by
    intro M htrM hdetM haM
    have hΔM : formDisc (matToForm M) < 0 := by
      rw [part1_disc, htrM, hdetM]; omega
    rcases part2_gauss_reduce (matToForm M) haM hΔM with ⟨V, hV, hredV, _⟩
    have hVgl : IsGL2 V := Or.inl hV
    let U : Mat2 := mInv V
    have hUgl : IsGL2 U := isGL2_inv hVgl
    have hUdet : mDet U = 1 := by rw [mDet_inv hVgl]; exact hV
    let B : Mat2 := mMul (mMul U M) (mInv U)
    have hformB : matToForm B = qAct V (matToForm M) := by
      have heq := part1_equiv U M hUgl
      dsimp only at heq
      rw [show B = mMul (mMul U M) (mInv U) from rfl, heq, mInv_inv hVgl, hUdet]
      rcases qAct V (matToForm M) with ⟨x, y, z⟩
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    refine ⟨B, ⟨U, hUgl, rfl⟩, ?_, ?_, ?_⟩
    · rw [mTr_conj hUgl, htrM]
    · rw [mDet_conj hUgl, hdetM]
    · rw [hformB]; exact hredV
  rcases int_lt_or_ge 0 (matToForm A).1 with ha_pos | ha_nonpos
  · exact step_pos A htr hdet ha_pos
  · have ha_neg : (matToForm A).1 < 0 := by omega
    let J : Mat2 := (1, 0, 0, -1)
    have hJ : IsGL2 J := Or.inr (by simp only [J, mDet]; ring)
    let A' : Mat2 := mMul (mMul J A) (mInv J)
    have hA'_conj : GL2Conj A A' := ⟨J, hJ, rfl⟩
    have hA'_tr : mTr A' = 0 := by rw [mTr_conj hJ, htr]
    have hA'_det : mDet A' = d := by rw [mDet_conj hJ, hdet]
    have hA'_pos : 0 < (matToForm A').1 := by
      have heq := part1_equiv J A hJ
      dsimp only at heq
      have h1 : (matToForm A').1 = -(matToForm A).1 := by
        rw [show A' = mMul (mMul J A) (mInv J) from rfl, heq]
        simp only [J, mInv, mDet, qAct]
        ring
      omega
    rcases step_pos A' hA'_tr hA'_det hA'_pos with ⟨B, hBconj, hBtr, hBdet, hBred⟩
    exact ⟨B, gl2Conj_trans hA'_conj hBconj, hBtr, hBdet, hBred⟩

private theorem part3_class_num_1 (A : Mat2) (htr : mTr A = 0) (hdet : mDet A = 1) :
    GL2Conj A (0, -1, 1, 0) := by
  rcases reduce_matrix_to_reduced htr hdet (by omega) with ⟨B, hAB, hBtr, hBdet, hBred⟩
  have hdisc : formDisc (matToForm B) = -4 := by
    rw [part1_disc, hBtr, hBdet]; ring
  have hbound : 3 * (matToForm B).1 * (matToForm B).1 ≤ 4 := by
    have h := part2_bound (matToForm B) hBred
    omega
  have hQeq : matToForm B = (1, 0, 1) := by
    rcases hQ : matToForm B with ⟨a, b, c⟩
    rw [hQ] at hBred hdisc hbound
    rcases hBred with ⟨ha, _, hb1, hb2, _⟩
    dsimp only at ha hb1 hb2 hbound
    simp only [formDisc] at hdisc
    have ha1 : a = 1 := by
      rcases int_lt_or_ge a 2 with h | h
      · omega
      · have hsq : 4 ≤ a * a := by
          have : 0 ≤ (a - 2) * (a + 2) := Int.mul_nonneg (by omega) (by omega)
          have hid : a * a - 4 = (a - 2) * (a + 2) := by ring
          omega
        have h3 : 3 * a * a = 3 * (a * a) := by ring
        omega
    subst ha1
    have hb0 : b = 0 := by
      have hbr : b = 0 ∨ b = 1 := by omega
      rcases hbr with rfl | rfl
      · rfl
      · omega
    subst hb0
    have hc1 : c = 1 := by omega
    subst hc1
    rfl
  have hBeq : B = (0, -1, 1, 0) := by
    have hinv := part1_left_inv B
    rw [hBtr, hQeq] at hinv
    simpa [formToMat] using hinv.symm
  rw [← hBeq]
  exact hAB

private theorem part4_class_num_2 (A : Mat2) (htr : mTr A = 0) (hdet : mDet A = 5) :
    GL2Conj A (0, -5, 1, 0) ∨ GL2Conj A (-1, -3, 2, 1) := by
  rcases reduce_matrix_to_reduced htr hdet (by omega) with ⟨B, hAB, hBtr, hBdet, hBred⟩
  have hdisc : formDisc (matToForm B) = -20 := by
    rw [part1_disc, hBtr, hBdet]; ring
  have hbound : 3 * (matToForm B).1 * (matToForm B).1 ≤ 20 := by
    have h := part2_bound (matToForm B) hBred
    omega
  have hQcases : matToForm B = (1, 0, 5) ∨ matToForm B = (2, 2, 3) := by
    rcases hQ : matToForm B with ⟨a, b, c⟩
    rw [hQ] at hBred hdisc hbound
    rcases hBred with ⟨ha, _, hb1, hb2, _⟩
    dsimp only at ha hb1 hb2 hbound
    simp only [formDisc] at hdisc
    have ha12 : a = 1 ∨ a = 2 := by
      rcases int_lt_or_ge a 3 with h | h
      · omega
      · have hsq : 9 ≤ a * a := by
          have : 0 ≤ (a - 3) * (a + 3) := Int.mul_nonneg (by omega) (by omega)
          have hid : a * a - 9 = (a - 3) * (a + 3) := by ring
          omega
        have h3 : 3 * a * a = 3 * (a * a) := by ring
        omega
    rcases ha12 with rfl | rfl
    · have hbr : b = 0 ∨ b = 1 := by omega
      rcases hbr with rfl | rfl
      · left
        have hc5 : c = 5 := by omega
        subst hc5
        rfl
      · omega
    · have hbr : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hbr with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · right
        have hc3 : c = 3 := by omega
        subst hc3
        rfl
  rcases hQcases with hQ1 | hQ2
  · left
    have hBeq : B = (0, -5, 1, 0) := by
      have hinv := part1_left_inv B
      rw [hBtr, hQ1] at hinv
      simpa [formToMat] using hinv.symm
    rw [← hBeq]
    exact hAB
  · right
    have hBeq : B = (-1, -3, 2, 1) := by
      have hinv := part1_left_inv B
      rw [hBtr, hQ2] at hinv
      simpa [formToMat] using hinv.symm
    rw [← hBeq]
    exact hAB

private theorem part4_not_conj : ¬ GL2Conj (0, -5, 1, 0) (-1, -3, 2, 1) := by
  intro h
  rcases gl2Conj_symm h with ⟨V, hV, hconj⟩
  have heq := part1_equiv V (-1, -3, 2, 1) hV
  dsimp only at heq
  rw [hconj] at heq
  rcases hW : mInv V with ⟨α, β, γ, δ⟩
  rw [hW] at heq
  have h1 : (1 : Int) = mDet V * (2 * α * α + 2 * α * γ + 3 * γ * γ) := by
    have hfst := congrArg Prod.fst heq
    simp only [matToForm, qAct] at hfst
    calc
      (1 : Int) = mDet V * (2 * α * α + (1 - -1) * α * γ + - -3 * γ * γ) := hfst
      _ = mDet V * (2 * α * α + 2 * α * γ + 3 * γ * γ) := by ring
  have hval : 2 * α * α + 2 * α * γ + 3 * γ * γ = 1 ∨
      2 * α * α + 2 * α * γ + 3 * γ * γ = -1 := by
    rcases hV with hV | hV <;> rw [hV] at h1 <;> omega
  have hsq1 : 0 ≤ (2 * α + γ) * (2 * α + γ) := int_sq_nonneg (2 * α + γ)
  have hsq2 : 0 ≤ γ * γ := int_sq_nonneg γ
  have hid : (2 * α + γ) * (2 * α + γ) + 5 * (γ * γ) =
      2 * (2 * α * α + 2 * α * γ + 3 * γ * γ) := by ring
  rcases hval with hval | hval
  · have hsum : (2 * α + γ) * (2 * α + γ) + 5 * (γ * γ) = 2 := by omega
    have hγ0 : γ = 0 := by
      rcases int_lt_or_ge γ 0 with hlt | hge
      · have hge1 : 1 ≤ γ * γ := by
          have : 0 ≤ (-γ - 1) * (-γ + 1) := Int.mul_nonneg (by omega) (by omega)
          have h' : γ * γ - 1 = (-γ - 1) * (-γ + 1) := by ring
          omega
        omega
      · rcases int_lt_or_ge 0 γ with hgt | hle
        · have hge1 : 1 ≤ γ * γ := by
            have : 0 ≤ (γ - 1) * (γ + 1) := Int.mul_nonneg (by omega) (by omega)
            have h' : γ * γ - 1 = (γ - 1) * (γ + 1) := by ring
            omega
          omega
        · omega
    subst hγ0
    have h4 : 4 * (α * α) = 2 := by
      have h' : (2 * α + 0) * (2 * α + 0) + 5 * (0 * 0) = 4 * (α * α) := by ring
      omega
    omega
  · omega

end OMA.P_mo_263970

theorem OMA.solution : type_of% @OMA.S_mo_263970.main :=
  ⟨⟨OMA.P_mo_263970.part1_disc, OMA.P_mo_263970.part1_left_inv,
    OMA.P_mo_263970.part1_right_inv, OMA.P_mo_263970.part1_equiv⟩,
   ⟨OMA.P_mo_263970.part2_gauss_reduce, OMA.P_mo_263970.part2_bound⟩,
   OMA.P_mo_263970.part3_class_num_1,
   ⟨OMA.P_mo_263970.part4_class_num_2, OMA.P_mo_263970.part4_not_conj⟩⟩
