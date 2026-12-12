import OMAStatements.S_mo_258493
import Mathlib
/-- Matrix identities by ring and induction (cox 2 powers in closed form, cox 3 powers keep the shape (3b-c,-b,b,-c) with 0 <= c < b); the Poly functions are coefficient sequences of integer polynomials, and modulo p Frobenius gives F(2-X) = F(X) for F(Q) = Q^p - Q (Q-1)^(p-1). -/
theorem OMA.solution : type_of% @OMA.S_mo_258493.main := by
  open OMA.S_mo_258493 Polynomial in
  focus
    obtain ⟨toP, htoP⟩ : ∃ toP : Polynomial ℤ → Poly, ∀ P k, toP P k = P.coeff k :=
      ⟨fun P k => P.coeff k, fun _ _ => rfl⟩
    have hNS : ∀ n F, natSum n F = ∑ i ∈ Finset.range n, F i := by
      intro n F
      induction n with
      | zero => rfl
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
    have hMul : ∀ P Q, pMul (toP P) (toP Q) = toP (P * Q) := by
      intro P Q; funext n
      simp only [pMul, htoP]
      rw [hNS, coeff_mul]
      exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j) n).symm
    have hConst : ∀ c, pConst c = toP (C c) := by
      intro c; funext k; simp only [pConst, htoP, coeff_C]
    have hVar : pVar = toP X := by
      funext k; simp only [pVar, htoP, coeff_X]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hAdd : ∀ P Q, pAdd (toP P) (toP Q) = toP (P + Q) := by
      intro P Q; funext k; simp only [pAdd, htoP, coeff_add]
    have hSub : ∀ P Q, pSub (toP P) (toP Q) = toP (P - Q) := by
      intro P Q; funext k; simp only [pSub, htoP, coeff_sub]
    have hPow : ∀ P n, pPow (toP P) n = toP (P ^ n) := by
      intro P n
      induction n with
      | zero => show pConst 1 = _; rw [hConst, pow_zero, map_one]
      | succ n ih => show pMul (pPow (toP P) n) (toP P) = _; rw [ih, hMul, pow_succ]
    have hmod : ∀ (q : ℕ) (A B : Polynomial ℤ),
        A.map (Int.castRingHom (ZMod q)) = B.map (Int.castRingHom (ZMod q)) →
        pModEq (q : ℤ) (toP A) (toP B) := by
      intro q A B h k
      rw [htoP, htoP, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congrArg (fun P => Polynomial.coeff P k) h
      simp only [coeff_map, eq_intCast] at this
      push_cast; rw [this, sub_self]
    have hcox3 : ∀ k, 1 ≤ k → ∃ b c : ℤ, 0 ≤ c ∧ c < b ∧ mPow (cox 3) k = (3 * b - c, -b, b, -c) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; exact ⟨3, 1, by norm_num, by norm_num, by
            show mMul mId (cox 3) = _; simp only [mMul, mId, cox, s1, s2, Prod.mk.injEq]; norm_num⟩
        · obtain ⟨b, c, hc, hcb, h⟩ := ih h0
          refine ⟨8 * b - 3 * c, 3 * b - c, by linarith, by linarith, ?_⟩
          show mMul (mPow (cox 3) k) (cox 3) = _
          rw [h]; simp only [mMul, cox, s1, s2, Prod.mk.injEq]
          refine ⟨by ring, by ring, by ring, by ring⟩
    have hcox2 : ∀ k : Nat, mPow (cox 2) k =
        (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        show mMul (mPow (cox 2) k) (cox 2) = _
        rw [ih]; simp only [mMul, cox, s1, s2, Prod.mk.injEq]; push_cast
        refine ⟨by ring, by ring, by ring, by ring⟩
    refine ⟨fun m => ?_, ⟨hcox2, fun k hk => ?_, ?_, fun p hp3 hp2 k => ?_⟩,
      fun p hpr hp2 => ?_, ⟨fun k hk => ?_, ⟨?_, ?_, ?_⟩, ⟨?_, fun k hk1 hk5 => ?_⟩,
      ⟨?_, fun k hk1 hk5 => ?_⟩, ⟨?_, fun k hk1 hk5 => ?_⟩⟩, ?_, ?_, ?_, ?_⟩
    · simp only [mMul, s1, s2, cox, mId, mDet, Prod.mk.injEq]
      refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩, by ring,
        by ring, by ring, ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
        fun v => ?_, fun v => ?_⟩ <;> simp only [cartanForm, actVec] <;> ring
    · rw [hcox2]; intro h
      have := congrArg Prod.fst h
      simp only [mId] at this
      omega
    · norm_num [matModEq, s1, s2, mId]
    · rw [hcox2]
      simp only [matModEq, mId]
      obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
      have hc : IsCoprime (p : ℤ) 2 := ⟨1, -(q : ℤ), by rw [hq]; push_cast; ring⟩
      constructor
      · rintro ⟨h1, -, -, -⟩
        rw [show 1 + 2 * (k : ℤ) - 1 = k * 2 by ring] at h1
        exact Int.natCast_dvd_natCast.1 (hc.dvd_of_dvd_mul_right h1)
      · rintro ⟨c, rfl⟩
        refine ⟨⟨2 * c, by push_cast; ring⟩, ⟨-(2 * c), by push_cast; ring⟩,
          ⟨2 * c, by push_cast; ring⟩, ⟨-(2 * c), by push_cast; ring⟩⟩
    · haveI := Fact.mk (Nat.prime_def.2 hpr)
      have hp3 : 3 ≤ p := by have := hpr.1; omega
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
      have heven : Even n := ⟨n / 2, by omega⟩
      simp only [affineInv, hConst, hVar, hSub, hAdd, hPow, hMul, Nat.add_sub_cancel]
      refine ⟨hmod _ _ _ ?_, ?_, ?_, ?_⟩
      · simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
          Polynomial.map_C, eq_intCast, Int.cast_ofNat, Int.cast_one, map_one]
        simp only [Polynomial.map_ofNat, Polynomial.map_one]
        have hF1 : ((1 + 1 : Polynomial (ZMod (n + 1))) - X) ^ (n + 1) = (1 + 1) - X ^ (n + 1) := by
          rw [sub_pow_char, add_pow_char, one_pow]
        have hF2 : ((X : Polynomial (ZMod (n + 1))) - 1) ^ (n + 1) = X ^ (n + 1) - 1 := by
          rw [sub_pow_char, one_pow]
        rw [show (2 : Polynomial (ZMod (n + 1))) = 1 + 1 by norm_num,
          show (1 + 1 - X - 1 : Polynomial (ZMod (n + 1))) = -(X - 1) by ring, heven.neg_pow]
        linear_combination hF1 + 2 * hF2
      · congr 1
        rw [show (X : Polynomial ℤ) - (X + X - C 1) = -(X - C 1) by ring, heven.neg_pow]
      · intro h
        have := h 1
        rw [htoP] at this
        simp only [pZero, sub_zero] at this
        have e2 : (X * (X - C 1 : Polynomial ℤ) ^ n).coeff 1 = ((X - C 1 : Polynomial ℤ) ^ n).coeff 0 :=
          Polynomial.coeff_X_mul _ 0
        rw [coeff_sub, coeff_X_pow, if_neg (by omega), e2, coeff_zero_eq_eval_zero, eval_pow,
          eval_sub, eval_X, eval_C, zero_sub, zero_sub, heven.neg_pow, one_pow] at this
        have := Int.eq_one_of_dvd_one (by positivity) (dvd_neg.1 this)
        omega
      · intro h
        have := congrFun h 0
        rw [htoP, htoP, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at this
        simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X] at this
        norm_num at this
        have h4 : (4 : ℤ) ≤ 2 ^ (n + 1) := by
          calc (4 : ℤ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    · obtain ⟨b, c, hc, hcb, h⟩ := hcox3 k hk
      rw [h]; intro h'
      have := congrArg (fun A : Mat2 => A.2.2.1) h'
      simp only [mId] at this
      omega
    · unfold matModEq; decide +kernel
    · unfold matModEq; decide +kernel
    · unfold matModEq; decide +kernel
    · unfold matModEq; decide +kernel
    · interval_cases k <;> (unfold matModEq; decide +kernel)
    · unfold matModEq; decide +kernel
    · interval_cases k <;> (unfold matModEq; decide +kernel)
    · unfold matModEq; decide +kernel
    · interval_cases k <;> (unfold matModEq; decide +kernel)
    · simp only [hConst, hVar, hSub, hPow, hMul]
      refine ⟨fun k => ?_, fun k => ?_, fun h => ?_⟩
      · rw [htoP, htoP, ← coeff_sub, show (C 3 - X : Polynomial ℤ) ^ 2 - X ^ 2 =
          C 3 * (C 3 - 2 * X) by ring, coeff_C_mul]
        exact Dvd.intro _ rfl
      · rw [htoP, htoP, ← coeff_sub, show (C 3 * X - C 1 : Polynomial ℤ) ^ 2 - C 1 ^ 2 =
          C 3 * (C 3 * X ^ 2 - 2 * X * C 1) by ring, coeff_C_mul]
        exact Dvd.intro _ rfl
      · have := congrFun h 0
        rw [htoP, htoP, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at this
        norm_num at this
    · intro v; exact ⟨-(v.1 * v.2), by simp only [cartanForm]; ring⟩
    · intro v; exact ⟨v.2, by simp only [actVec, s1]; ring⟩
    · intro v; exact ⟨v.1, by simp only [actVec, s2]; ring⟩
