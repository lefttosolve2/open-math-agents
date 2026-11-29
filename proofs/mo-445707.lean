import OMAStatements.S_mo_445707

namespace Mo445707Proof

open OMA.S_mo_445707

private lemma zchoose_zero (b : ℤ) : zchoose 0 b = if b = 0 then 1 else 0 := by
  unfold zchoose
  split_ifs with h1 h2 h2
  · subst h2; simp
  · have hpos : 0 < b.toNat := by omega
    simp [Nat.choose_eq_zero_of_lt hpos]
  · omega
  · rfl

private lemma zchoose_succ (a : ℕ) (b : ℤ) :
    zchoose (a + 1) b = zchoose a (b - 1) + zchoose a b := by
  unfold zchoose
  by_cases hb : b < 0
  · have h1 : ¬ (0 ≤ b) := by omega
    have h2 : ¬ (0 ≤ b - 1) := by omega
    rw [if_neg h1, if_neg h1, if_neg h2, add_zero]
  · by_cases hb0 : b = 0
    · subst hb0
      simp
    · have h1 : 0 ≤ b := by omega
      have h2 : 0 ≤ b - 1 := by omega
      have hnat : b.toNat = (b - 1).toNat + 1 := by omega
      rw [if_pos h1, if_pos h1, if_pos h2, hnat, Nat.choose_succ_succ]
      push_cast
      ring

private lemma zchoose_add_two (a : ℕ) (b : ℤ) :
    zchoose (a + 2) (b + 1) = zchoose a (b - 1) + 2 * zchoose a b + zchoose a (b + 1) := by
  have h1 := zchoose_succ (a + 1) (b + 1)
  have h2 := zchoose_succ a b
  have h3 := zchoose_succ a (b + 1)
  have hsub : b + 1 - 1 = b := by ring
  rw [hsub] at h1 h3
  linarith

private lemma zchoose_symm (a : ℕ) (b : ℤ) :
    zchoose a b = zchoose a ((a : ℤ) - b) := by
  unfold zchoose
  by_cases h1 : 0 ≤ b
  · by_cases h2 : b ≤ (a : ℤ)
    · have h3 : 0 ≤ (a : ℤ) - b := by omega
      have hnat : ((a : ℤ) - b).toNat = a - b.toNat := by omega
      have hle : b.toNat ≤ a := by omega
      rw [if_pos h1, if_pos h3, hnat, Nat.choose_symm hle]
    · have h3 : ¬ (0 ≤ (a : ℤ) - b) := by omega
      have hlt : a < b.toNat := by omega
      rw [if_pos h1, if_neg h3, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · have h3 : 0 ≤ (a : ℤ) - b := by omega
    have hlt : a < ((a : ℤ) - b).toNat := by omega
    rw [if_neg h1, if_pos h3, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

private def bandEntry (m i j : ℕ) : ℚ :=
  zchoose (2 * m) ((j : ℤ) - i + m) - zchoose (2 * m) ((m : ℤ) - i - j - 1)

private lemma bandEntry_zero (i j : ℕ) :
    bandEntry 0 i j = if i = j then 1 else 0 := by
  unfold bandEntry
  simp only [Nat.mul_zero, CharP.cast_eq_zero, add_zero, zero_sub]
  rw [zchoose_zero, zchoose_zero]
  have hneg : ¬ (-(i : ℤ) - (j : ℤ) - 1 = 0) := by omega
  have heq : ((j : ℤ) - (i : ℤ) = 0) ↔ (i = j) := by omega
  simp [hneg, heq]

private lemma bandEntry_succ_zero (m j : ℕ) :
    bandEntry (m + 1) 0 j = bandEntry m 0 j + bandEntry m 1 j := by
  unfold bandEntry
  have h1 := zchoose_add_two (2 * m) ((j : ℤ) + m)
  have h2 := zchoose_add_two (2 * m) ((m : ℤ) - j - 1)
  have hs1 := zchoose_symm (2 * m) ((j : ℤ) + m + 1)
  have hs2 := zchoose_symm (2 * m) ((m : ℤ) - j)
  have ha : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [ha]
  have he1 : (j : ℤ) - (0 : ℕ) + (m + 1 : ℕ) = (j : ℤ) + m + 1 := by push_cast; ring
  have he2 : ((m + 1 : ℕ) : ℤ) - (0 : ℕ) - j - 1 = (m : ℤ) - j - 1 + 1 := by push_cast; ring
  have he3 : (j : ℤ) - (0 : ℕ) + m = (j : ℤ) + m := by push_cast; ring
  have he4 : (m : ℤ) - (0 : ℕ) - j - 1 = (m : ℤ) - j - 1 := by push_cast; ring
  have he5 : (j : ℤ) - (1 : ℕ) + m = (j : ℤ) + m - 1 := by push_cast; ring
  have he6 : (m : ℤ) - (1 : ℕ) - j - 1 = (m : ℤ) - j - 1 - 1 := by push_cast; ring
  have he7 : ((2 * m : ℕ) : ℤ) - ((j : ℤ) + m + 1) = (m : ℤ) - j - 1 := by push_cast; ring
  have he8 : ((2 * m : ℕ) : ℤ) - ((m : ℤ) - j) = (j : ℤ) + m := by push_cast; ring
  have he9 : (m : ℤ) - j - 1 + 1 = (m : ℤ) - j := by ring
  rw [he1, he2, he3, he4, he5, he6, he9]
  rw [he7] at hs1
  rw [he8] at hs2
  rw [he9] at h2
  linarith

private lemma bandEntry_succ_succ (m k j : ℕ) :
    bandEntry (m + 1) (k + 1) j =
      bandEntry m k j + 2 * bandEntry m (k + 1) j + bandEntry m (k + 2) j := by
  unfold bandEntry
  have ha : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [ha]
  have h1 := zchoose_add_two (2 * m) ((j : ℤ) - (k + 1 : ℕ) + m)
  have h2 := zchoose_add_two (2 * m) ((m : ℤ) - (k + 1 : ℕ) - j - 1)
  have he1 : (j : ℤ) - (k + 1 : ℕ) + (m + 1 : ℕ) = (j : ℤ) - (k + 1 : ℕ) + m + 1 := by
    push_cast; ring
  have he2 : ((m + 1 : ℕ) : ℤ) - (k + 1 : ℕ) - j - 1 = (m : ℤ) - (k + 1 : ℕ) - j - 1 + 1 := by
    push_cast; ring
  have he3 : (j : ℤ) - k + m = (j : ℤ) - (k + 1 : ℕ) + m + 1 := by push_cast; ring
  have he4 : (m : ℤ) - k - j - 1 = (m : ℤ) - (k + 1 : ℕ) - j - 1 + 1 := by push_cast; ring
  have he5 : (j : ℤ) - (k + 2 : ℕ) + m = (j : ℤ) - (k + 1 : ℕ) + m - 1 := by push_cast; ring
  have he6 : (m : ℤ) - (k + 2 : ℕ) - j - 1 = (m : ℤ) - (k + 1 : ℕ) - j - 1 - 1 := by
    push_cast; ring
  rw [he1, he2, he3, he4, he5, he6]
  linarith

private def dSeq (r k : ℕ) : ℚ :=
  ((2 * k + 2 * r + 1 : ℚ) * (2 * k + 2 * r + 2)) /
    ((2 * k + r + 1 : ℚ) * (2 * k + r + 2))

private def lSeq (r k : ℕ) : ℚ :=
  ((2 * k + 2 : ℚ) * (2 * k + 3)) /
    ((2 * k + r + 2 : ℚ) * (2 * k + r + 3))

private lemma dSeq_zero (k : ℕ) : dSeq 0 k = 1 := by
  unfold dSeq
  have hne : ((2 * (k : ℚ) + 0 + 1) * (2 * (k : ℚ) + 0 + 2)) ≠ 0 := by positivity
  simp only [Nat.cast_zero, mul_zero, add_zero]
  field_simp

private lemma lSeq_zero (k : ℕ) : lSeq 0 k = 1 := by
  unfold lSeq
  simp only [Nat.cast_zero, add_zero]
  have hne : ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) ≠ 0 := by positivity
  field_simp

private lemma swap_subdiag (r k : ℕ) :
    dSeq r (k + 1) * lSeq r k = lSeq (r + 1) k * dSeq (r + 1) k := by
  unfold dSeq lSeq
  push_cast
  have h1 : (2 * (k : ℚ) + r + 2) ≠ 0 := by positivity
  have h2 : (2 * (k : ℚ) + r + 3) ≠ 0 := by positivity
  have h3 : (2 * (k : ℚ) + r + 4) ≠ 0 := by positivity
  have h4 : (2 * ((k : ℚ) + 1) + r + 1) ≠ 0 := by positivity
  have h5 : (2 * ((k : ℚ) + 1) + r + 2) ≠ 0 := by positivity
  have h6 : (2 * (k : ℚ) + ((r : ℚ) + 1) + 1) ≠ 0 := by positivity
  have h7 : (2 * (k : ℚ) + ((r : ℚ) + 1) + 2) ≠ 0 := by positivity
  have h8 : (2 * (k : ℚ) + ((r : ℚ) + 1) + 3) ≠ 0 := by positivity
  field_simp
  ring

private lemma swap_diag_zero (r : ℕ) :
    dSeq r 0 + lSeq r 0 = dSeq (r + 1) 0 := by
  unfold dSeq lSeq
  push_cast
  have h1 : ((r : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((r : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((r : ℚ) + 3) ≠ 0 := by positivity
  field_simp
  ring

private lemma swap_diag_succ (r k : ℕ) :
    dSeq r (k + 1) + lSeq r (k + 1) = lSeq (r + 1) k + dSeq (r + 1) (k + 1) := by
  unfold dSeq lSeq
  push_cast
  have h1 : (2 * ((k : ℚ) + 1) + r + 1) ≠ 0 := by positivity
  have h2 : (2 * ((k : ℚ) + 1) + r + 2) ≠ 0 := by positivity
  have h3 : (2 * ((k : ℚ) + 1) + r + 3) ≠ 0 := by positivity
  have h4 : (2 * (k : ℚ) + ((r : ℚ) + 1) + 2) ≠ 0 := by positivity
  have h5 : (2 * (k : ℚ) + ((r : ℚ) + 1) + 3) ≠ 0 := by positivity
  have h6 : (2 * ((k : ℚ) + 1) + ((r : ℚ) + 1) + 1) ≠ 0 := by positivity
  have h7 : (2 * ((k : ℚ) + 1) + ((r : ℚ) + 1) + 2) ≠ 0 := by positivity
  field_simp
  ring

private def lOp (r : ℕ) : Module.End ℚ (ℕ → ℚ) where
  toFun f i := match i with
    | 0 => f 0
    | k + 1 => lSeq r k * f k + f (k + 1)
  map_add' f g := by
    ext i
    cases i with
    | zero => simp
    | succ k => simp; ring
  map_smul' c f := by
    ext i
    cases i with
    | zero => simp
    | succ k => simp; ring

private def uOp (r : ℕ) : Module.End ℚ (ℕ → ℚ) where
  toFun f i := dSeq r i * f i + f (i + 1)
  map_add' f g := by
    ext i
    simp
    ring
  map_smul' c f := by
    ext i
    simp
    ring

private def tOp : Module.End ℚ (ℕ → ℚ) := lOp 0 * uOp 0

private lemma uOp_mul_lOp (r : ℕ) : uOp r * lOp r = lOp (r + 1) * uOp (r + 1) := by
  ext f i
  cases i with
  | zero =>
    change dSeq r 0 * (f 0) + (lSeq r 0 * f 0 + f 1) = dSeq (r + 1) 0 * f 0 + f 1
    have h := swap_diag_zero r
    linear_combination f 0 * h
  | succ k =>
    change dSeq r (k + 1) * (lSeq r k * f k + f (k + 1)) +
        (lSeq r (k + 1) * f (k + 1) + f (k + 2)) =
      lSeq (r + 1) k * (dSeq (r + 1) k * f k + f (k + 1)) +
        (dSeq (r + 1) (k + 1) * f (k + 1) + f (k + 2))
    have h1 := swap_subdiag r k
    have h2 := swap_diag_succ r k
    linear_combination f k * h1 + f (k + 1) * h2

private lemma tOp_apply_zero (f : ℕ → ℚ) : tOp f 0 = f 0 + f 1 := by
  change dSeq 0 0 * f 0 + f 1 = f 0 + f 1
  rw [dSeq_zero]
  ring

private lemma tOp_apply_succ (f : ℕ → ℚ) (k : ℕ) :
    tOp f (k + 1) = f k + 2 * f (k + 1) + f (k + 2) := by
  change lSeq 0 k * (dSeq 0 k * f k + f (k + 1)) + (dSeq 0 (k + 1) * f (k + 1) + f (k + 2)) =
    f k + 2 * f (k + 1) + f (k + 2)
  rw [lSeq_zero, dSeq_zero, dSeq_zero]
  ring

private def basisVec (j : ℕ) : ℕ → ℚ := fun i => if i = j then 1 else 0

private lemma tOp_pow_basisVec (m j i : ℕ) :
    (tOp ^ m) (basisVec j) i = bandEntry m i j := by
  induction m generalizing i with
  | zero =>
    simp [basisVec, bandEntry_zero]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    cases i with
    | zero =>
      rw [tOp_apply_zero, ih 0, ih 1, bandEntry_succ_zero]
    | succ k =>
      rw [tOp_apply_succ, ih k, ih (k + 1), ih (k + 2), bandEntry_succ_succ]

private def lProd : ℕ → Module.End ℚ (ℕ → ℚ)
  | 0 => 1
  | m + 1 => lProd m * lOp m

private def uBlock (a : ℕ) : ℕ → Module.End ℚ (ℕ → ℚ)
  | 0 => 1
  | k + 1 => uOp (a + k) * uBlock a k

private lemma uBlock_mul_lOp (k a : ℕ) :
    uBlock a k * lOp a = lOp (a + k) * uBlock (a + 1) k := by
  induction k with
  | zero =>
    simp [uBlock]
  | succ k ih =>
    simp only [uBlock]
    calc
      (uOp (a + k) * uBlock a k) * lOp a
          = uOp (a + k) * (uBlock a k * lOp a) := by rw [mul_assoc]
      _ = uOp (a + k) * (lOp (a + k) * uBlock (a + 1) k) := by rw [ih]
      _ = (uOp (a + k) * lOp (a + k)) * uBlock (a + 1) k := by rw [← mul_assoc]
      _ = (lOp (a + k + 1) * uOp (a + k + 1)) * uBlock (a + 1) k := by rw [uOp_mul_lOp]
      _ = lOp (a + (k + 1)) * (uOp ((a + 1) + k) * uBlock (a + 1) k) := by
          have h1 : a + k + 1 = a + (k + 1) := by omega
          have h2 : a + k + 1 = (a + 1) + k := by omega
          rw [mul_assoc, h1, ← h1, h2]

private lemma uBlock_one_mul_uOp_zero (m : ℕ) :
    uBlock 1 m * uOp 0 = uBlock 0 (m + 1) := by
  induction m with
  | zero =>
    simp [uBlock]
  | succ m ih =>
    simp only [uBlock]
    calc
      (uOp (1 + m) * uBlock 1 m) * uOp 0
          = uOp (1 + m) * (uBlock 1 m * uOp 0) := by rw [mul_assoc]
      _ = uOp (1 + m) * (uOp (0 + m) * uBlock 0 m) := by rw [ih]; rfl
      _ = uOp (0 + (m + 1)) * (uOp (0 + m) * uBlock 0 m) := by
          have h : 1 + m = 0 + (m + 1) := by omega
          rw [h]

private lemma tOp_pow_eq (m : ℕ) : tOp ^ m = lProd m * uBlock 0 m := by
  induction m with
  | zero =>
    simp [lProd, uBlock]
  | succ m ih =>
    rw [pow_succ, ih]
    change (lProd m * uBlock 0 m) * (lOp 0 * uOp 0) = (lProd m * lOp m) * uBlock 0 (m + 1)
    calc
      (lProd m * uBlock 0 m) * (lOp 0 * uOp 0)
          = lProd m * ((uBlock 0 m * lOp 0) * uOp 0) := by simp [mul_assoc]
      _ = lProd m * ((lOp (0 + m) * uBlock 1 m) * uOp 0) := by rw [uBlock_mul_lOp]
      _ = (lProd m * lOp m) * (uBlock 1 m * uOp 0) := by simp [mul_assoc]
      _ = (lProd m * lOp m) * uBlock 0 (m + 1) := by rw [uBlock_one_mul_uOp_zero]

private lemma lOp_lower_diag (r : ℕ) (f : ℕ → ℚ) (j : ℕ) (hf : ∀ i < j, f i = 0) :
    (∀ i < j, lOp r f i = 0) ∧ lOp r f j = f j := by
  constructor
  · intro i hi
    cases i with
    | zero => exact hf 0 hi
    | succ k =>
      change lSeq r k * f k + f (k + 1) = 0
      rw [hf k (by omega), hf (k + 1) hi]
      ring
  · cases j with
    | zero => rfl
    | succ k =>
      change lSeq r k * f k + f (k + 1) = f (k + 1)
      rw [hf k (by omega)]
      ring

private lemma lProd_lower_diag (m : ℕ) (f : ℕ → ℚ) (j : ℕ) (hf : ∀ i < j, f i = 0) :
    (∀ i < j, lProd m f i = 0) ∧ lProd m f j = f j := by
  induction m generalizing f with
  | zero =>
    exact ⟨hf, rfl⟩
  | succ m ih =>
    simp only [lProd, Module.End.mul_apply]
    have hstep := lOp_lower_diag m f j hf
    have hprev := ih (lOp m f) hstep.1
    exact ⟨hprev.1, by rw [hprev.2, hstep.2]⟩

private lemma uOp_upper_diag (r : ℕ) (f : ℕ → ℚ) (j : ℕ) (hf : ∀ i > j, f i = 0) :
    (∀ i > j, uOp r f i = 0) ∧ uOp r f j = dSeq r j * f j := by
  constructor
  · intro i hi
    change dSeq r i * f i + f (i + 1) = 0
    rw [hf i hi, hf (i + 1) (by omega)]
    ring
  · change dSeq r j * f j + f (j + 1) = dSeq r j * f j
    rw [hf (j + 1) (by omega)]
    ring

private lemma uBlock_upper_diag (k a : ℕ) (f : ℕ → ℚ) (j : ℕ) (hf : ∀ i > j, f i = 0) :
    (∀ i > j, uBlock a k f i = 0) ∧
      uBlock a k f j = (∏ r ∈ Finset.range k, dSeq (a + r) j) * f j := by
  induction k with
  | zero =>
    exact ⟨hf, by simp [uBlock]⟩
  | succ k ih =>
    simp only [uBlock, Module.End.mul_apply]
    have hstep := uOp_upper_diag (a + k) (uBlock a k f) j ih.1
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2, ih.2, Finset.prod_range_succ]
    ring

private def opMat (n : ℕ) (F : Module.End ℚ (ℕ → ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => F (basisVec j.val) i.val

private lemma vec_eq_sum_basisVec (n : ℕ) (g : ℕ → ℚ) (hg : ∀ k ≥ n, g k = 0) :
    g = ∑ k : Fin n, g k.val • basisVec k.val := by
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
  by_cases hx : x < n
  · rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro b _ hb
      have hne : x ≠ b.val := by
        intro h
        exact hb (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hge : x ≥ n := by omega
    rw [hg x hge]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hne : x ≠ b.val := by omega
    simp [hne]

private lemma opMat_mul (n : ℕ) (F G : Module.End ℚ (ℕ → ℚ))
    (hG : ∀ j : Fin n, ∀ k ≥ n, G (basisVec j.val) k = 0) :
    opMat n (F * G) = opMat n F * opMat n G := by
  ext i j
  simp only [opMat, Matrix.of_apply, Matrix.mul_apply, Module.End.mul_apply]
  have hg := vec_eq_sum_basisVec n (G (basisVec j.val)) (hG j)
  conv_lhs => rw [hg]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma band_eq_opMat (n m : ℕ) :
    band n m = opMat n (lProd m) * opMat n (uBlock 0 m) := by
  have hG : ∀ j : Fin n, ∀ k ≥ n, uBlock 0 m (basisVec j.val) k = 0 := by
    intro j k hk
    have hbase : ∀ i > j.val, basisVec j.val i = 0 := by
      intro i hi
      simp [basisVec, Nat.ne_of_gt hi]
    exact (uBlock_upper_diag m 0 (basisVec j.val) j.val hbase).1 k (by omega)
  rw [← opMat_mul n (lProd m) (uBlock 0 m) hG, ← tOp_pow_eq m]
  ext i j
  simp only [band, opMat, Matrix.of_apply, tOp_pow_basisVec, bandEntry]

private lemma det_opMat_lProd (n m : ℕ) : (opMat n (lProd m)).det = 1 := by
  have hlt : (opMat n (lProd m)).IsLowerTriangular := by
    intro i j hij
    have hlt_nat : i.val < j.val := hij
    simp only [opMat, Matrix.of_apply]
    have hbase : ∀ k < j.val, basisVec j.val k = 0 := by
      intro k hk
      simp [basisVec, Nat.ne_of_lt hk]
    exact (lProd_lower_diag m (basisVec j.val) j.val hbase).1 i.val hlt_nat
  rw [Matrix.det_of_isLowerTriangular (opMat n (lProd m)) hlt]
  apply Finset.prod_eq_one
  intro i _
  simp only [opMat, Matrix.of_apply]
  have hbase : ∀ k < i.val, basisVec i.val k = 0 := by
    intro k hk
    simp [basisVec, Nat.ne_of_lt hk]
  rw [(lProd_lower_diag m (basisVec i.val) i.val hbase).2]
  simp [basisVec]

private lemma det_opMat_uBlock (n m : ℕ) :
    (opMat n (uBlock 0 m)).det = ∏ k : Fin n, ∏ r ∈ Finset.range m, dSeq r k.val := by
  have hut : (opMat n (uBlock 0 m)).IsUpperTriangular := by
    intro i j hij
    have hgt_nat : i.val > j.val := hij
    simp only [opMat, Matrix.of_apply]
    have hbase : ∀ k > j.val, basisVec j.val k = 0 := by
      intro k hk
      simp [basisVec, Nat.ne_of_gt hk]
    exact (uBlock_upper_diag m 0 (basisVec j.val) j.val hbase).1 i.val hgt_nat
  rw [Matrix.det_of_isUpperTriangular hut]
  apply Finset.prod_congr rfl
  intro i _
  simp only [opMat, Matrix.of_apply]
  have hbase : ∀ k > i.val, basisVec i.val k = 0 := by
    intro k hk
    simp [basisVec, Nat.ne_of_gt hk]
  rw [(uBlock_upper_diag m 0 (basisVec i.val) i.val hbase).2]
  simp [basisVec]

private lemma prod_shift_two (f : ℕ → ℚ) (r : ℕ) :
    (∏ i ∈ Finset.range r, f (i + 2)) * (f 0 * f 1) =
      (∏ i ∈ Finset.range r, f i) * (f r * f (r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      ((∏ x ∈ Finset.range r, f (x + 2)) * f (r + 2)) * (f 0 * f 1)
          = ((∏ x ∈ Finset.range r, f (x + 2)) * (f 0 * f 1)) * f (r + 2) := by ring
      _ = ((∏ x ∈ Finset.range r, f x) * (f r * f (r + 1))) * f (r + 2) := by rw [ih]
      _ = ((∏ x ∈ Finset.range r, f x) * f r) * (f (r + 1) * f (r + 2)) := by ring

private lemma prod_dSeq_eq (n r : ℕ) :
    ∏ k ∈ Finset.range n, dSeq r k =
      ∏ i ∈ Finset.range r, ((2 * (n : ℚ) + i + r + 1) / (i + r + 1 : ℚ)) := by
  induction n with
  | zero =>
    simp only [Finset.prod_range_zero, Nat.cast_zero, mul_zero, zero_add]
    symm
    apply Finset.prod_eq_one
    intro i _
    have hne : ((i : ℚ) + r + 1) ≠ 0 := by positivity
    exact div_self hne
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    let f : ℕ → ℚ := fun t => 2 * (n : ℚ) + (t : ℚ) + (r : ℚ) + 1
    have hnum_shift :
        ∏ i ∈ Finset.range r, ((2 * ((n + 1 : ℕ) : ℚ) + i + r + 1) / (i + r + 1 : ℚ)) =
          (∏ i ∈ Finset.range r, f (i + 2)) / (∏ i ∈ Finset.range r, ((i : ℚ) + r + 1)) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      dsimp [f]
      push_cast
      ring
    have hcur :
        ∏ i ∈ Finset.range r, ((2 * (n : ℚ) + i + r + 1) / (i + r + 1 : ℚ)) =
          (∏ i ∈ Finset.range r, f i) / (∏ i ∈ Finset.range r, ((i : ℚ) + r + 1)) := by
      rw [← Finset.prod_div_distrib]
    rw [hnum_shift, hcur]
    have hshift := prod_shift_two f r
    have hden_ne : (∏ i ∈ Finset.range r, ((i : ℚ) + r + 1)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      positivity
    have hf01 : f 0 * f 1 = (2 * (n : ℚ) + r + 1) * (2 * (n : ℚ) + r + 2) := by
      dsimp [f]; ring
    have hfr : f r * f (r + 1) = (2 * (n : ℚ) + 2 * r + 1) * (2 * (n : ℚ) + 2 * r + 2) := by
      dsimp [f]; push_cast; ring
    have hf01_ne : (2 * (n : ℚ) + r + 1) * (2 * (n : ℚ) + r + 2) ≠ 0 := by positivity
    unfold dSeq
    rw [hf01, hfr] at hshift
    field_simp
    linarith

private lemma prod_fin_double (n m : ℕ) :
    (∏ k : Fin n, ∏ r ∈ Finset.range m, dSeq r k.val) =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
        ((2 * (n : ℚ) + i.val + j.val + 1) / (i.val + j.val + 1 : ℚ)) := by
  rw [Finset.prod_comm]
  have hinner :
      (∏ r ∈ Finset.range m, ∏ k : Fin n, dSeq r k.val) =
        ∏ r ∈ Finset.range m, ∏ i ∈ Finset.range r,
          ((2 * (n : ℚ) + i + r + 1) / (i + r + 1 : ℚ)) := by
    apply Finset.prod_congr rfl
    intro r _
    rw [Fin.prod_univ_eq_prod_range (fun k => dSeq r k) n]
    exact prod_dSeq_eq n r
  rw [hinner]
  rw [← Fin.prod_univ_eq_prod_range
    (fun r => ∏ i ∈ Finset.range r, ((2 * (n : ℚ) + i + r + 1) / (i + r + 1 : ℚ))) m]
  have h1 :
      (∏ j : Fin m, ∏ i ∈ Finset.range j.val,
          ((2 * (n : ℚ) + i + j.val + 1) / (i + j.val + 1 : ℚ))) =
        ∏ j : Fin m, ∏ i ∈ Finset.Iio j,
          ((2 * (n : ℚ) + i.val + j.val + 1) / (i.val + j.val + 1 : ℚ)) := by
    apply Finset.prod_congr rfl
    intro j _
    refine Finset.prod_bij (fun k hk => ⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Iio, Fin.lt_def]
      exact Finset.mem_range.mp hk
    · intro k1 _ k2 _ h
      exact congrArg Fin.val h
    · intro i hi
      simp only [Finset.mem_Iio, Fin.lt_def] at hi
      exact ⟨i.val, Finset.mem_range.mpr hi, by ext; rfl⟩
    · intro k _
      rfl
  rw [h1]
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
    exact hp
  · intro p1 _ p2 _ h
    cases p1; cases p2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
    exact ⟨⟨q.2, q.1⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr hq⟩), rfl⟩
  · intro p _
    rfl

private theorem main_proof : ∀ n m : ℕ, (band n m).det =
    ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
      ((2 * (n : ℚ) + i.val + j.val + 1) / (i.val + j.val + 1 : ℚ)) := by
  intro n m
  rw [band_eq_opMat, Matrix.det_mul, det_opMat_lProd, det_opMat_uBlock, one_mul, prod_fin_double]

end Mo445707Proof

theorem OMA.solution : type_of% @OMA.S_mo_445707.main :=
  Mo445707Proof.main_proof
