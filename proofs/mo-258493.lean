import OMAStatements.S_mo_258493
import Mathlib

/-!
Matrix identities are checked entrywise by `ring` (or `decide` for concrete moduli).
The powers of `c(2)` are computed by induction; for `c(3)` the invariant `a ≥ 1`, `7a + 3b ≥ 1`
shows the top-left entry grows. Hand-rolled polynomials are matched coefficientwise with
`Polynomial ℤ`; the mod-`p` invariance follows from the Frobenius identities `(1 ± u)^p = 1 ± u^p`
in `(ZMod p)[X]` with `u = X - 1`.
-/

open OMA.S_mo_258493 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_258493.main := by
  -- representation of hand-rolled polynomials
  have hsum : ∀ (n : ℕ) (f : ℕ → ℤ), natSum n f = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih => rw [natSum, ih, Finset.sum_range_succ]
  have hC : ∀ (c : ℤ) (k : ℕ), pConst c k = (C c).coeff k := by
    intro c k
    simp only [pConst, coeff_C]
  have hX : ∀ k : ℕ, pVar k = (X : ℤ[X]).coeff k := by
    intro k
    unfold pVar
    rw [coeff_X]
    exact if_congr eq_comm rfl rfl
  have hsub : ∀ (f g : Poly) (F G : ℤ[X]), (∀ k, f k = F.coeff k) → (∀ k, g k = G.coeff k) →
      ∀ k, pSub f g k = (F - G).coeff k := by
    intro f g F G hf hg k
    simp only [pSub, coeff_sub, hf, hg]
  have hadd : ∀ (f g : Poly) (F G : ℤ[X]), (∀ k, f k = F.coeff k) → (∀ k, g k = G.coeff k) →
      ∀ k, pAdd f g k = (F + G).coeff k := by
    intro f g F G hf hg k
    simp only [pAdd, coeff_add, hf, hg]
  have hmul : ∀ (f g : Poly) (F G : ℤ[X]), (∀ k, f k = F.coeff k) → (∀ k, g k = G.coeff k) →
      ∀ k, pMul f g k = (F * G).coeff k := by
    intro f g F G hf hg k
    rw [pMul, hsum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hf, hg]
  have hpow : ∀ (f : Poly) (F : ℤ[X]), (∀ k, f k = F.coeff k) →
      ∀ n k, pPow f n k = (F ^ n).coeff k := by
    intro f F hf n
    induction n with
    | zero =>
      intro k
      rw [pPow, hC, pow_zero, C_1]
    | succ n ih =>
      intro k
      rw [pPow, pow_succ]
      exact hmul _ _ _ _ ih hf k
  have hAff : ∀ (p : ℕ) (f g : Poly) (F G : ℤ[X]), (∀ k, f k = F.coeff k) →
      (∀ k, g k = G.coeff k) →
      ∀ k, affineInv p f g k = (F ^ p - F * (F - G) ^ (p - 1)).coeff k := by
    intro p f g F G hf hg
    exact hsub _ _ _ _ (hpow _ _ hf p) (hmul _ _ _ _ hf (hpow _ _ (hsub _ _ _ _ hf hg) _))
  have hdv : ∀ (p : ℤ) (z w : ℤ), z = w → p ∣ w → p ∣ z := fun _ _ _ h hw => h ▸ hw
  have hc3 : cox 3 = (8, -3, 3, -1) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext <;> simp only [mMul, s1, mId] <;> ring
    · ext <;> simp only [mMul, s2, mId] <;> ring
    · simp only [mDet, s1]
      ring
    · simp only [mDet, s2]
      ring
    · simp only [mDet, cox, mMul, s1, s2]
      ring
    · ext <;> simp only [mMul, cox, s1, s2] <;> ring
    · ext <;> simp only [mMul, cox, s1, s2, mId] <;> ring
    · intro v
      simp only [cartanForm, actVec, s1]
      ring
    · intro v
      simp only [cartanForm, actVec, s2]
      ring
  · -- Part 2
    have hpw : ∀ k : ℕ, mPow (cox 2) k =
        (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int)) := by
      intro k
      induction k with
      | zero => decide
      | succ n ih =>
        rw [mPow, ih]
        ext <;> simp only [mMul, cox, s1, s2, Nat.cast_add, Nat.cast_one] <;> ring
    refine ⟨hpw, ?_, ⟨by unfold matModEq; decide, by unfold matModEq; decide⟩, ?_⟩
    · intro k hk h
      rw [hpw] at h
      have := congrArg Prod.fst h
      simp only [mId] at this
      omega
    · intro p hp3 hodd k
      rw [hpw]
      obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
      have key : (p : ℤ) ∣ 2 * (k : ℤ) ↔ p ∣ k := by
        constructor
        · intro h
          have h2 : (p : ℤ) ∣ p * k + k :=
            hdv _ _ _ (by rw [hq]; push_cast; ring) (h.mul_right ((q : ℤ) + 1))
          exact Int.natCast_dvd_natCast.mp ((dvd_add_right (dvd_mul_right _ _)).mp h2)
        · intro h
          exact (Int.natCast_dvd_natCast.mpr h).mul_left 2
      unfold matModEq mId
      constructor
      · rintro ⟨-, -, h, -⟩
        exact key.mp (hdv _ _ _ (by ring) h)
      · intro h
        have h2 := key.mpr h
        exact ⟨hdv _ _ _ (by ring) h2, hdv _ _ _ (by ring) (dvd_neg.mpr h2),
          hdv _ _ _ (by ring) h2, hdv _ _ _ (by ring) (dvd_neg.mpr h2)⟩
  · -- Part 3
    intro p hp hodd
    have hpr : Nat.Prime p := Nat.prime_def.mpr hp
    have : Fact p.Prime := ⟨hpr⟩
    have hp2 := hpr.two_le
    have hev : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
    have hA1 := hAff p _ _ _ _ (hsub _ _ _ _ (hC 2) hX) (hC 1)
    have hA2 := hAff p _ _ _ _ hX (hC 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      rw [hA1, hA2, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero,
        ← eq_intCast (Int.castRingHom (ZMod p)), ← eq_intCast (Int.castRingHom (ZMod p)),
        ← coeff_map, ← coeff_map]
      congr 1
      have gen : ∀ u : (ZMod p)[X],
          (1 - u) ^ p - (1 - u) * (-u) ^ (p - 1) = (1 + u) ^ p - (1 + u) * u ^ (p - 1) := by
        intro u
        have hup : u ^ p = u ^ (p - 1) * u := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        rw [hev.neg_pow, add_pow_char, sub_pow_char, one_pow]
        linear_combination (-2 : (ZMod p)[X]) * hup
      have key := gen (X - 1)
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, Polynomial.map_one, map_ofNat, map_one]
      linear_combination key
    · funext k
      rw [hAff p _ _ _ _ hX (hsub _ _ _ _ (hadd _ _ _ _ hX hX) (hC 1)), hA2]
      have : (X - (X + X - C 1) : ℤ[X]) = -(X - C 1) := by ring
      rw [this, hev.neg_pow]
    · intro h
      have h1 := h 1
      rw [hA2] at h1
      simp only [pZero, sub_zero] at h1
      have hc : (X ^ p - X * (X - C 1) ^ (p - 1) : ℤ[X]).coeff 1 = -1 := by
        rw [coeff_sub, coeff_X_pow, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul,
          coeff_zero_eq_eval_zero]
        simp [hev.neg_one_pow]
        omega
      rw [hc] at h1
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
      have := Nat.le_of_dvd one_pos this
      omega
    · intro h
      have h0 := congrFun h 0
      rw [hA1, hA2, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at h0
      simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X] at h0
      rw [zero_pow (by omega)] at h0
      have h4 : (4 : ℤ) ≤ 2 ^ p := by
        calc (4 : ℤ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp2
      linarith [show (2 : ℤ) ^ p - 2 = 0 by linear_combination h0]
  · -- Part 4
    refine ⟨?_, ⟨by unfold matModEq; decide, by unfold matModEq; decide, by unfold matModEq; decide⟩,
      ⟨by unfold matModEq; decide, ?_⟩, ⟨by unfold matModEq; decide, ?_⟩,
      ⟨by unfold matModEq; decide, ?_⟩⟩
    · have inv : ∀ k : ℕ, 1 ≤ (mPow (cox 3) k).1 ∧ 1 ≤ 7 * (mPow (cox 3) k).1 + 3 * (mPow (cox 3) k).2.1
          ∧ (1 ≤ k → 2 ≤ (mPow (cox 3) k).1) := by
        intro k
        induction k with
        | zero => decide
        | succ n ih =>
          simp only [mPow, hc3, mMul] at ih ⊢
          omega
      intro k hk h
      have := (inv k).2.2 hk
      rw [h] at this
      simp only [mId] at this
      omega
    · intro k hk1 hk5
      interval_cases k <;> unfold matModEq <;> decide
    · intro k hk1 hk5
      interval_cases k <;> unfold matModEq <;> decide
    · intro k hk1 hk5
      interval_cases k <;> unfold matModEq <;> decide
  · -- Part 5
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro k
      rw [hpow _ _ (hsub _ _ _ _ (hC 3) hX), hpow _ _ hX, ← coeff_sub,
        show ((C 3 - X) ^ 2 - X ^ 2 : ℤ[X]) = C 3 * (C 3 - 2 * X) by ring, coeff_C_mul]
      exact dvd_mul_right _ _
    · intro k
      rw [hpow _ _ (hsub _ _ _ _ (hmul _ _ _ _ (hC 3) hX) (hC 1)), hpow _ _ (hC 1), ← coeff_sub,
        show ((C 3 * X - C 1) ^ 2 - C 1 ^ 2 : ℤ[X]) = C 3 * (C 3 * X ^ 2 - 2 * X * C 1) by ring,
        coeff_C_mul]
      exact dvd_mul_right _ _
    · intro h
      have := congrFun h 0
      revert this
      decide
    · intro v
      exact ⟨-(v.1 * v.2), by simp only [cartanForm]; ring⟩
    · intro v
      exact ⟨v.2, by simp only [actVec, s1]; ring⟩
    · intro v
      exact ⟨v.1, by simp only [actVec, s2]; ring⟩
