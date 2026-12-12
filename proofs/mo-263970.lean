import OMAStatements.S_mo_263970
import Mathlib

/-!
The correspondence identities are polynomial identities once the determinant of `U` is `1` or
`-1`. Gauss reduction is proved by strong induction on the first coefficient: a translation puts
the middle coefficient in `(-a, a]`, and if the last coefficient is smaller than `a` the swap
`(a, b, c) ↦ (c, -b, a)` strictly decreases the first coefficient. For trace zero matrices, the
conjugate by the inverse of a reducing matrix (composed with a reflection when the form is
negative) has a reduced form of discriminant `-4 det`, and the reduced forms of discriminant
`-4` and `-20` are listed by bounding `3 a^2 ≤ -Δ`. The two matrices of determinant `5` are not
conjugate since `2 x^2 + 2 x y + 3 y^2` never takes the value `± 1`, while the form of the first
one takes the value `1`.
-/

open OMA.S_mo_263970 in
theorem OMA.solution : type_of% @OMA.S_mo_263970.main := by
  have hsqGL : ∀ U : Mat2, IsGL2 U → mDet U * mDet U = 1 := by
    intro U hU
    rcases hU with h | h <;> rw [h] <;> norm_num
  have comp : ∀ (U V : Mat2) (Q : Form2), qAct V (qAct U Q) = qAct (mMul U V) Q := by
    rintro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩ ⟨a, b, c⟩
    simp only [qAct, mMul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  have detMul : ∀ U V : Mat2, mDet (mMul U V) = mDet U * mDet V := by
    rintro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    simp only [mDet, mMul]
    ring
  have discAct : ∀ (U : Mat2) (Q : Form2),
      formDisc (qAct U Q) = mDet U * mDet U * formDisc Q := by
    rintro ⟨u1, u2, u3, u4⟩ ⟨a, b, c⟩
    simp only [formDisc, qAct, mDet]
    ring
  have invinv : ∀ M : Mat2, IsGL2 M → mInv (mInv M) = M ∧ mDet (mInv M) = mDet M := by
    rintro ⟨m1, m2, m3, m4⟩ hM
    have h := hsqGL _ hM
    simp only [mDet] at h
    simp only [mInv, mDet, Prod.mk.injEq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · linear_combination ((m1 * m4 - m2 * m3) * (m1 * m4 - m2 * m3) + 1) * m1 * h
    · linear_combination ((m1 * m4 - m2 * m3) * (m1 * m4 - m2 * m3) + 1) * m2 * h
    · linear_combination ((m1 * m4 - m2 * m3) * (m1 * m4 - m2 * m3) + 1) * m3 * h
    · linear_combination ((m1 * m4 - m2 * m3) * (m1 * m4 - m2 * m3) + 1) * m4 * h
    · linear_combination (m1 * m4 - m2 * m3) * h
  have negcase : ∀ (U : Mat2) (r b c : ℤ),
      (-1 * (qAct (mMul (1, 0, 0, -1) U) (r, b, c)).1,
        -1 * (qAct (mMul (1, 0, 0, -1) U) (r, b, c)).2.1,
        -1 * (qAct (mMul (1, 0, 0, -1) U) (r, b, c)).2.2) = qAct U (-r, b, -c) := by
    rintro ⟨u1, u2, u3, u4⟩ r b c
    simp only [qAct, mMul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  have E12 : ∀ A : Mat2, formToMat (mTr A) (matToForm A) = A := by
    rintro ⟨p, q, r, s⟩
    show ((p + s - (s - p)) / 2, -(-q), r, (p + s + (s - p)) / 2) = (p, q, r, s)
    rw [show (p + s - (s - p)) / 2 = p by omega, show (p + s + (s - p)) / 2 = s by omega, neg_neg]
  have E13 : ∀ (t d : Int) (Q : Form2), formDisc Q = t * t - 4 * d →
      mTr (formToMat t Q) = t ∧ mDet (formToMat t Q) = d ∧ matToForm (formToMat t Q) = Q := by
    rintro t d ⟨a, b, c⟩ h
    simp only [formDisc] at h
    obtain ⟨m, hm⟩ : ∃ m, t - b = 2 * m := by
      rcases Int.even_or_odd (t - b) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, by omega⟩
      · exfalso
        have e1 : (t - b) * (t + b) = 4 * (d - a * c) := by linear_combination -h
        rw [hm, show t + b = 2 * m + 1 + 2 * b by omega] at e1
        have e2 : (2 * m + 1) * (2 * m + 1 + 2 * b) = 2 * (2 * m * m + 2 * m + 2 * m * b + b) + 1 := by
          ring
        rw [e2] at e1
        omega
    have ht : t = b + 2 * m := by omega
    subst ht
    have d1 : (b + 2 * m - b) / 2 = m := by omega
    have d2 : (b + 2 * m + b) / 2 = b + m := by omega
    simp only [formToMat, mTr, mDet, matToForm]
    rw [d1, d2]
    refine ⟨by ring, by linarith, ?_⟩
    rw [show b + m - m = b by ring, neg_neg]
  have E14 : ∀ U A : Mat2, IsGL2 U →
      matToForm (mMul (mMul U A) (mInv U)) =
        (mDet U * (qAct (mInv U) (matToForm A)).1, mDet U * (qAct (mInv U) (matToForm A)).2.1,
          mDet U * (qAct (mInv U) (matToForm A)).2.2) := by
    rintro ⟨u1, u2, u3, u4⟩ ⟨p, q, r, s⟩ hU
    unfold IsGL2 at hU
    simp only [matToForm, mMul, mInv, qAct]
    generalize mDet (u1, u2, u3, u4) = e at hU ⊢
    rcases hU with rfl | rfl <;> simp only [Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring
  have trInv : ∀ W A : Mat2, IsGL2 W → mTr (mMul (mMul W A) (mInv W)) = mTr A := by
    rintro ⟨w1, w2, w3, w4⟩ ⟨p, q, r, s⟩ hW
    have h := hsqGL _ hW
    simp only [mDet] at h
    simp only [mTr, mMul, mInv, mDet]
    linear_combination (p + s) * h
  have L1 : ∀ W A : Mat2, IsGL2 W → mTr A = 0 →
      mMul (mMul W A) (mInv W) = formToMat 0
        (mDet W * (qAct (mInv W) (matToForm A)).1, mDet W * (qAct (mInv W) (matToForm A)).2.1,
          mDet W * (qAct (mInv W) (matToForm A)).2.2) := by
    intro W A hW hA
    have h := E12 (mMul (mMul W A) (mInv W))
    rw [trInv W A hW, hA, E14 W A hW] at h
    exact h.symm
  have red : ∀ n : ℕ, ∀ Q : Form2, Q.1.toNat ≤ n → 0 < Q.1 → formDisc Q < 0 →
      ∃ U, IsSL2 U ∧ IsReduced (qAct U Q) := by
    intro n
    induction n with
    | zero =>
      intro Q h1 h2 _
      omega
    | succ n ih =>
      rintro ⟨a, b, c⟩ hn ha hD
      simp only [formDisc] at hD
      change a.toNat ≤ n + 1 at hn
      change 0 < a at ha
      obtain ⟨k, hk⟩ : ∃ k, k = (a - b) / (2 * a) := ⟨_, rfl⟩
      have e1 := Int.mul_ediv_add_emod (a - b) (2 * a)
      have e2 := Int.emod_nonneg (a - b) (show 2 * a ≠ 0 by omega)
      have e3 := Int.emod_lt_of_pos (a - b) (show 0 < 2 * a by omega)
      rw [← hk] at e1
      have hb1 : -a < 2 * a * k + b := by linarith
      have hb2 : 2 * a * k + b ≤ a := by linarith
      have hT : qAct (1, k, 0, 1) (a, b, c) = (a, 2 * a * k + b, a * k * k + b * k + c) := by
        simp only [qAct, Prod.mk.injEq]
        refine ⟨by ring, by ring, by ring⟩
      have hS : ∀ x y z : ℤ, qAct (0, -1, 1, 0) (x, y, z) = (z, -y, x) := by
        intro x y z
        simp only [qAct, Prod.mk.injEq]
        refine ⟨by ring, by ring, by ring⟩
      have hD' : (2 * a * k + b) * (2 * a * k + b) - 4 * a * (a * k * k + b * k + c) < 0 := by
        linarith
      have hc' : 0 < a * k * k + b * k + c := by
        nlinarith [mul_self_nonneg (2 * a * k + b)]
      have hTdet : mDet (1, k, 0, 1) = 1 := by simp [mDet]
      have hSdet : mDet (0, -1, 1, 0) = 1 := by simp [mDet]
      rcases lt_trichotomy a (a * k * k + b * k + c) with hlt | heq | hgt
      · refine ⟨(1, k, 0, 1), hTdet, ?_⟩
        rw [hT]
        show _ ∧ _ ∧ _ ∧ _ ∧ _
        exact ⟨ha, hlt.le, hb1, hb2, fun h => absurd h hlt.ne⟩
      · by_cases hb0 : 0 ≤ 2 * a * k + b
        · refine ⟨(1, k, 0, 1), hTdet, ?_⟩
          rw [hT]
          show _ ∧ _ ∧ _ ∧ _ ∧ _
          exact ⟨ha, heq.le, hb1, hb2, fun _ => hb0⟩
        · refine ⟨mMul (1, k, 0, 1) (0, -1, 1, 0), ?_, ?_⟩
          · show mDet _ = 1
            simp [detMul, hTdet, hSdet]
          · rw [← comp, hT, hS]
            show _ ∧ _ ∧ _ ∧ _ ∧ _
            refine ⟨hc', heq.ge, ?_, ?_, fun _ => ?_⟩
            · show -(a * k * k + b * k + c) < -(2 * a * k + b)
              omega
            · show -(2 * a * k + b) ≤ a * k * k + b * k + c
              omega
            · show 0 ≤ -(2 * a * k + b)
              omega
      · obtain ⟨V, hV, hR⟩ := ih (a * k * k + b * k + c, -(2 * a * k + b), a)
          (by show (a * k * k + b * k + c).toNat ≤ n; omega) hc'
          (by
            show -(2 * a * k + b) * -(2 * a * k + b) - 4 * (a * k * k + b * k + c) * a < 0
            linarith)
        refine ⟨mMul (mMul (1, k, 0, 1) (0, -1, 1, 0)) V, ?_, ?_⟩
        · show mDet _ = 1
          simp [detMul, hTdet, hSdet]
          exact hV
        · rw [← comp, ← comp, hT, hS]
          exact hR
  have L2 : ∀ A : Mat2, mTr A = 0 → 0 < mDet A → ∃ (W : Mat2) (a b c : ℤ), IsGL2 W ∧
      (mDet W * (qAct (mInv W) (matToForm A)).1, mDet W * (qAct (mInv W) (matToForm A)).2.1,
        mDet W * (qAct (mInv W) (matToForm A)).2.2) = (a, b, c) ∧
      (0 < a ∧ a ≤ c ∧ -a < b ∧ b ≤ a ∧ (a = c → 0 ≤ b)) ∧
      b * b - 4 * a * c = -4 * mDet A := by
    rintro ⟨p, q, r, s⟩ hA hd
    have hs : s = -p := by
      simp only [mTr] at hA
      omega
    subst hs
    simp only [mDet] at hd
    rcases lt_trichotomy r 0 with hr | hr | hr
    · obtain ⟨U, hU, hR⟩ := red _ (-r, -p - p, -(-q)) le_rfl (show 0 < -r by omega)
        (by
          show (-p - p) * (-p - p) - 4 * -r * -(-q) < 0
          nlinarith)
      obtain ⟨⟨a, b, c⟩, hQ⟩ : ∃ Q0 : Form2, qAct U (-r, -p - p, -(-q)) = Q0 := ⟨_, rfl⟩
      rw [hQ] at hR
      have hM : mDet (mMul (1, 0, 0, -1) U) = -1 := by
        rw [detMul, show mDet U = 1 from hU]
        simp [mDet]
      have hMG : IsGL2 (mMul (1, 0, 0, -1) U) := Or.inr hM
      refine ⟨mInv (mMul (1, 0, 0, -1) U), a, b, c, Or.inr ((invinv _ hMG).2.trans hM), ?_,
        hR, ?_⟩
      · rw [(invinv _ hMG).1, (invinv _ hMG).2, hM, ← hQ]
        exact negcase U r (-p - p) (-q)
      · have h := discAct U (-r, -p - p, -(-q))
        rw [hQ, show mDet U = 1 from hU] at h
        simp only [formDisc] at h
        simp only [mDet]
        linarith
    · subst hr
      exfalso
      nlinarith [sq_nonneg p]
    · obtain ⟨U, hU, hR⟩ := red _ (r, -p - p, -q) le_rfl hr
        (by
          show (-p - p) * (-p - p) - 4 * r * -q < 0
          nlinarith)
      obtain ⟨⟨a, b, c⟩, hQ⟩ : ∃ Q0 : Form2, qAct U (r, -p - p, -q) = Q0 := ⟨_, rfl⟩
      rw [hQ] at hR
      have hUG : IsGL2 U := Or.inl hU
      refine ⟨mInv U, a, b, c, Or.inl ((invinv U hUG).2.trans hU), ?_, hR, ?_⟩
      · rw [(invinv U hUG).1, (invinv U hUG).2, show mDet U = 1 from hU, one_mul, one_mul,
          one_mul]
        show ((qAct U (r, -p - p, -q)).1, (qAct U (r, -p - p, -q)).2.1,
          (qAct U (r, -p - p, -q)).2.2) = (a, b, c)
        rw [hQ]
      · have h := discAct U (r, -p - p, -q)
        rw [hQ, show mDet U = 1 from hU] at h
        simp only [formDisc] at h
        simp only [mDet]
        linarith
  refine ⟨⟨?_, E12, E13, fun U A hU => E14 U A hU⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨p, q, r, s⟩
    simp only [formDisc, matToForm, mTr, mDet]
    ring
  · intro Q ha hD
    obtain ⟨U, hU, hR⟩ := red _ Q le_rfl ha hD
    refine ⟨U, hU, hR, ?_⟩
    rw [discAct, show mDet U = 1 from hU]
    ring
  · rintro ⟨a, b, c⟩ hR
    obtain ⟨h1, h2, h3, h4, -⟩ : 0 < a ∧ a ≤ c ∧ -a < b ∧ b ≤ a ∧ (a = c → 0 ≤ b) := hR
    show 3 * a * a ≤ -(b * b - 4 * a * c)
    nlinarith [mul_le_mul_of_nonneg_left h2 h1.le,
      mul_nonneg (sub_nonneg.2 h4) (by linarith : (0 : ℤ) ≤ a + b)]
  · intro A hA hd
    obtain ⟨W, a, b, c, hW, hψ, ⟨h1, h2, h3, h4, -⟩, hD⟩ := L2 A hA (by rw [hd]; norm_num)
    rw [hd] at hD
    have ha : a ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 h1.le,
        mul_nonneg (sub_nonneg.2 h4) (by linarith : (0 : ℤ) ≤ a + b)]
    obtain rfl : a = 1 := by omega
    have hb0 : b = 0 := by
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl
      · rfl
      · omega
    subst hb0
    obtain rfl : c = 1 := by omega
    exact ⟨W, hW, by rw [L1 W A hW hA, hψ]; decide⟩
  · intro A hA hd
    obtain ⟨W, a, b, c, hW, hψ, ⟨h1, h2, h3, h4, -⟩, hD⟩ := L2 A hA (by rw [hd]; norm_num)
    rw [hd] at hD
    have ha : a ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 h1.le,
        mul_nonneg (sub_nonneg.2 h4) (by linarith : (0 : ℤ) ≤ a + b)]
    have ha' : a = 1 ∨ a = 2 := by omega
    rcases ha' with rfl | rfl
    · have hb0 : b = 0 := by
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl
        · rfl
        · omega
      subst hb0
      obtain rfl : c = 5 := by omega
      exact Or.inl ⟨W, hW, by rw [L1 W A hW hA, hψ]; decide⟩
    · have hb0 : b = 2 := by
        have : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> first | rfl | omega
      subst hb0
      obtain rfl : c = 3 := by omega
      exact Or.inr ⟨W, hW, by rw [L1 W A hW hA, hψ]; decide⟩
  · rintro ⟨U, hU, hUA⟩
    have h := E14 U (0, -5, 1, 0) hU
    rw [hUA] at h
    obtain ⟨u1, u2, u3, u4⟩ := U
    unfold IsGL2 at hU
    simp only [matToForm, mInv, qAct, Prod.mk.injEq] at h
    obtain ⟨h1, -, -⟩ := h
    generalize mDet (u1, u2, u3, u4) = e at hU h1
    rcases hU with rfl | rfl
    · have e2 : u4 * u4 + 5 * (u3 * u3) = 2 := by linarith
      have e3 : u3 * u3 < 1 := by nlinarith [mul_self_nonneg u4]
      have e4 : -1 < u3 := by nlinarith
      have e5 : u3 < 1 := by nlinarith
      obtain rfl : u3 = 0 := by omega
      have e6 : u4 * u4 < 4 := by nlinarith
      have e7 : -2 < u4 := by nlinarith
      have e8 : u4 < 2 := by nlinarith
      have : u4 = -1 ∨ u4 = 0 ∨ u4 = 1 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    · nlinarith [mul_self_nonneg u4, mul_self_nonneg u3]
