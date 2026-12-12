import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R2

/-
# Small odd conference orders via Goethals–Seidel arrays

The odd cores through 47 outside the Paley range have explicit cyclic
supplementary difference sets. The kernel checks their combined periodic
autocorrelation and the skew condition on the first row. The Goethals–Seidel
array then gives a skew Hadamard matrix, and subtracting its identity gives the
required weighing matrix. The remaining orders separate the Szekeres family
`2 * (p + 1)` for prime powers `p ≡ 5 (mod 8)` from its complement.
See Theorem 9 of https://arxiv.org/abs/2612.12658 for that construction.

The array proof and sign encoding adapt the repository's proof of
`Hadamard.HadamardConjecture.variants.first_cases`, which also supplies the
seeds at 39 and 43. The seeds at 19, 23, 25, 29 and 31 are from Christos
Koukouvinos's catalogue (https://documents.uow.edu.au/~jennie/good.html),
and the seeds at 37 and 47 are from Đoković (https://arxiv.org/abs/0903.5053,
Sections 5.3–5.4).
-/

open Matrix WeighingMatrix

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2_H2_R1

section Array

variable {G : Type*} [AddCommGroup G] [Fintype G]

private def corr (f g : G → ℤ) (s : G) : ℤ := ∑ z, f z * g (z + s)
private def conv (f g : G → ℤ) (s : G) : ℤ := ∑ z, f z * g (s - z)

private theorem corr_add_add (f g : G → ℤ) (u v : G) :
    ∑ z, f (z + u) * g (z + v) = corr f g (v - u) := by
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight]; congr 2; abel

private theorem corr_neg_neg (f g : G → ℤ) (u v : G) :
    ∑ z, f (-z + u) * g (-z + v) = corr f g (v - u) := by
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

private theorem conv_add_neg (f g : G → ℤ) (u v : G) :
    ∑ z, f (z + u) * g (-z + v) = conv f g (u + v) := by
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight]; congr 2; abel

private theorem conv_neg_add (f g : G → ℤ) (u v : G) :
    ∑ z, f (-z + u) * g (z + v) = conv f g (u + v) := by
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight u)) _ _ (fun z => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]; congr 2; abel

private theorem corr_swap (f g : G → ℤ) (s : G) : corr g f s = corr f g (-s) := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun z => ?_)
  simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring

private theorem conv_swap (f g : G → ℤ) (s : G) : conv g f s = conv f g s := by
  unfold conv
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addRight s)) _ _ (fun z => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
  rw [show s - (-z + s) = z by abel, show -z + s = s - z by abel]; ring

private def block (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
  ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
    ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => d (z + x), fun x z => -c (z + x)],
    ![fun x z => -c (-z + -x), fun x z => -d (z + x), fun x z => a (z + -x), fun x z => b (z + x)],
    ![fun x z => -d (-z + -x), fun x z => c (z + x), fun x z => -b (z + x), fun x z => a (z + -x)]]

private def hadamard (a b c d : G → ℤ) : Matrix (Fin 4 × G) (Fin 4 × G) ℤ :=
  fun i j => block a b c d i.1 j.1 i.2 j.2

omit [Fintype G] in
private theorem hadamard_entries {a b c d : G → ℤ}
    (h : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
      (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) :
    ∀ i j, hadamard a b c d i j = 1 ∨ hadamard a b c d i j = -1 := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  obtain ⟨ha, _, _, _⟩ := h (y + -x)
  obtain ⟨_, hb, hc, hd⟩ := h (-y + -x)
  obtain ⟨_, hb', hc', hd'⟩ := h (y + x)
  fin_cases i <;> fin_cases j <;> simp [hadamard, block] <;> omega

variable [DecidableEq G]

private theorem hadamard_gram {a b c d : G → ℤ}
    (h : ∀ s, corr a a s + corr b b s + corr c c s + corr d d s =
      if s = 0 then 4 * (Fintype.card G : ℤ) else 0) :
    hadamard a b c d * (hadamard a b c d).transpose =
      (4 * (Fintype.card G : ℤ)) • 1 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  have swap (f : G → ℤ) : corr f f (y + -1 • x) = corr f f (-1 • y + x) := by
    rw [show y + -1 • x = -(-1 • y + x) by abel]
    exact (corr_swap f f _).symm
  have ht := h (-1 • y + x)
  have hiff : (-1 • y + x = 0) ↔ x = y := by
    rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    hadamard, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;>
    simp only [block, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, neg_mul, mul_neg,
      Finset.sum_neg_distrib, neg_neg, corr_add_add, corr_neg_neg, conv_add_neg, conv_neg_add] <;>
    (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b, corr_swap d b,
      corr_swap d c, conv_swap b a, conv_swap c a, conv_swap d a, conv_swap c b, conv_swap d b,
      conv_swap d c]) <;> abel_nf
  all_goals first
    | (simp only [false_and, if_false, smul_zero]; done)
    | (simp only [swap, true_and]
       by_cases hxy : x = y
       · rw [if_pos (hiff.mpr hxy)] at ht
         simp only [if_pos hxy, smul_eq_mul, mul_one]
         linarith
       · rw [if_neg (fun hz => hxy (hiff.mp hz))] at ht
         simp only [if_neg hxy, smul_zero]
         linarith)

omit [Fintype G] in
private theorem hadamard_transpose_add {a b c d : G → ℤ} (hzero : a 0 = 1)
    (hskew : ∀ s, s ≠ 0 → a (-s) = -a s) :
    (hadamard a b c d).transpose + hadamard a b c d = (2 : ℤ) • 1 := by
  have hcore (x y : G) : a (x + -y) + a (y + -x) = if x = y then 2 else 0 := by
    split_ifs with hxy
    · subst y; simp [hzero]
    · have h := hskew (y + -x) (by simpa [← sub_eq_add_neg, sub_eq_zero] using Ne.symm hxy)
      rw [show -(y + -x) = x + -y by abel] at h
      rw [h, neg_add_cancel]
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, hadamard]
  fin_cases i <;> fin_cases j <;>
    simp [block, show y + x = x + y by abel, show -y + -x = -x + -y by abel, hcore]

private theorem conference_from_array {n : ℕ} (e : Fin (4 * n) ≃ Fin 4 × G)
    (hn : Fintype.card G = n) (a b c d : G → ℤ)
    (hentries : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
      (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1))
    (hcorr : ∀ s, corr a a s + corr b b s + corr c c s + corr d d s =
      if s = 0 then 4 * (Fintype.card G : ℤ) else 0)
    (hzero : a 0 = 1) (hskew : ∀ s, s ≠ 0 → a (-s) = -a s) :
    ∃ W, IsWeighingMatrix (n := 4 * n) (4 * n - 1) W := by
  let M := hadamard a b c d
  let C := M - 1
  have hnpos : 0 < n := hn ▸ Fintype.card_pos
  have hdiag (i : Fin 4 × G) : M i i = 1 := by
    rcases i with ⟨i, x⟩
    fin_cases i <;> simp [M, hadamard, block, hzero]
  have hC : C * C.transpose = ((4 * n - 1 : ℕ) : ℤ) • 1 := by
    have htr : M.transpose + M = (2 : ℤ) • 1 := hadamard_transpose_add hzero hskew
    have hg : M * M.transpose = (4 * (n : ℤ)) • 1 := hn ▸ hadamard_gram hcorr
    have hcast : ((4 * n - 1 : ℕ) : ℤ) = 4 * (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    simp only [C, Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub, hg, mul_one, one_mul]
    rw [show (4 * (n : ℤ)) • (1 : Matrix (Fin 4 × G) _ ℤ) - M.transpose - (M - 1) =
        (4 * (n : ℤ)) • 1 - (M.transpose + M) + 1 by abel, htr, hcast, sub_smul,
      one_smul, two_smul]
    abel
  refine ⟨C.submatrix e e, ⟨?_, ?_⟩⟩
  · intro i j
    by_cases hij : e i = e j
    · simp [C, hij, hdiag]
    · rcases hadamard_entries hentries (e i) (e j) with he | he
      · exact Or.inr (Or.inr (by simpa [C, M, Matrix.one_apply, hij] using he))
      · exact Or.inl (by simpa [C, M, Matrix.one_apply, hij] using he)
  · change C.submatrix e e * C.transpose.submatrix e e = _
    rw [Matrix.submatrix_mul_equiv, hC]
    change ((4 * n - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4 × G) _ ℤ).submatrix e e = _
    rw [Matrix.submatrix_one_equiv]

end Array

/-- Bit `i` records a minus sign in position `i` of the cyclic first row. -/
private def sign (mask i : ℕ) : ℤ := if mask.testBit i then -1 else 1

private theorem sign_cases (mask i : ℕ) : sign mask i = 1 ∨ sign mask i = -1 := by
  unfold sign; split_ifs <;> simp

private def partialCorr (mask n s : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => partialCorr mask n s k + sign mask k * sign mask ((k + s) % n)

private theorem partialCorr_eq (mask n s k : ℕ) :
    partialCorr mask n s k = ∑ i ∈ Finset.range k, sign mask i * sign mask ((i + s) % n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [partialCorr, ih, Finset.sum_range_succ]

private theorem corr_eq (mask n : ℕ) (s : ZMod (n + 1)) :
    corr (fun x => sign mask x.val) (fun x => sign mask x.val) s =
      partialCorr mask (n + 1) s.val (n + 1) := by
  rw [partialCorr_eq, corr]
  rw [← Fin.sum_univ_eq_sum_range (fun i => sign mask i * sign mask ((i + s.val) % (n + 1)))]
  rfl

private def check (a b c d n : ℕ) : ℕ → Bool
  | 0 => sign a 0 == 1
  | s + 1 => (sign a (n - (s + 1)) == -sign a (s + 1)) &&
      (partialCorr a n (s + 1) n + partialCorr b n (s + 1) n +
        partialCorr c n (s + 1) n + partialCorr d n (s + 1) n == 0) && check a b c d n s

private theorem check_spec {a b c d n k : ℕ} (h : check a b c d n k = true) :
    sign a 0 = 1 ∧ ∀ s, 0 < s → s ≤ k → sign a (n - s) = -sign a s ∧
      partialCorr a n s n + partialCorr b n s n +
        partialCorr c n s n + partialCorr d n s n = 0 := by
  induction k with
  | zero => exact ⟨by simpa [check] using h, fun _ _ _ => by omega⟩
  | succ k ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hzero, hprev⟩ := ih h.2
    refine ⟨hzero, fun s hs hk => ?_⟩
    by_cases heq : s = k + 1
    · simpa only [heq] using h.1
    · exact hprev s hs (by omega)

private theorem seed (k a b c d : ℕ) (h : check a b c d (k + 1) k = true) :
    ∃ W, IsWeighingMatrix (n := 4 * (k + 1)) (4 * (k + 1) - 1) W := by
  let e : Fin (4 * (k + 1)) ≃ Fin 4 × ZMod (k + 1) := finProdFinEquiv.symm
  obtain ⟨hzero, hcases⟩ := check_spec h
  have signs (mask : ℕ) (x : ZMod (k + 1)) := sign_cases mask x.val
  refine conference_from_array e (ZMod.card _) (fun x => sign a x.val) (fun x => sign b x.val)
    (fun x => sign c x.val) (fun x => sign d x.val)
    (fun x => ⟨signs a x, signs b x, signs c x, signs d x⟩) ?_ hzero ?_
  · intro s
    by_cases hs : s = 0
    · subst s
      have hdiag (mask : ℕ) : corr (fun x : ZMod (k + 1) => sign mask x.val)
          (fun x => sign mask x.val) 0 = (k + 1 : ℕ) := by
        have hsquare (x : ZMod (k + 1)) : sign mask x.val * sign mask x.val = 1 := by
          rcases signs mask x with h | h <;> simp [h]
        simp [corr, hsquare, ZMod.card]
      simp only [hdiag, if_true, ZMod.card, Nat.cast_add, Nat.cast_one]
      ring
    · rw [if_neg hs, corr_eq, corr_eq, corr_eq, corr_eq]
      exact (hcases s.val (Nat.pos_of_ne_zero ((ZMod.val_ne_zero s).mpr hs))
        (Nat.lt_succ_iff.mp (ZMod.val_lt s))).2
  · intro s hs
    let : NeZero s := ⟨hs⟩
    rw [ZMod.val_neg_of_ne_zero]
    exact (hcases s.val (Nat.pos_of_ne_zero ((ZMod.val_ne_zero s).mpr hs))
      (Nat.lt_succ_iff.mp (ZMod.val_lt s))).1

/-- The Szekeres family beyond the explicit certificates (`p = 2 * q - 1`). -/
def H1 : Prop := ∀ q : ℕ, Odd q → 47 < q → ¬ IsPrimePow (4 * q - 1) →
  q % 4 = 3 → IsPrimePow (2 * q - 1) →
  ∃ W, IsWeighingMatrix (n := 4 * q) (4 * q - 1) W

/-- The larger odd cores outside both the Paley and Szekeres families. -/
def H2 : Prop := ∀ q : ℕ, Odd q → 47 < q → ¬ IsPrimePow (4 * q - 1) →
  ¬ (q % 4 = 3 ∧ IsPrimePow (2 * q - 1)) →
  ∃ W, IsWeighingMatrix (n := 4 * q) (4 * q - 1) W

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2.H2 := by
  intro szekeres remaining q hodd hlo hpow
  by_cases hlarge : 47 < q
  · by_cases hs : q % 4 = 3 ∧ IsPrimePow (2 * q - 1)
    · exact szekeres q hodd hlarge hpow hs.1 hs.2
    · exact remaining q hodd hlarge hpow hs
  · have hp := Nat.odd_iff.mp hodd
    have hcases : q = 15 ∨ q = 17 ∨ q = 19 ∨ q = 21 ∨ q = 23 ∨ q = 25 ∨
        q = 27 ∨ q = 29 ∨ q = 31 ∨ q = 33 ∨ q = 35 ∨ q = 37 ∨ q = 39 ∨
        q = 41 ∨ q = 43 ∨ q = 45 ∨ q = 47 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hpow (Nat.Prime.isPrimePow (show Nat.Prime 59 from by decide +kernel))).elim
    · exact (hpow (Nat.Prime.isPrimePow (show Nat.Prime 67 from by decide +kernel))).elim
    · exact seed 18 134394 134916 386682 435798 (by decide +kernel)
    · exact (hpow (Nat.Prime.isPrimePow (show Nat.Prime 83 from by decide +kernel))).elim
    · exact seed 22 6819816 4046268 2942772 6636198 (by decide +kernel)
    · exact seed 24 17112444 8729220 30963822 27491094 (by decide +kernel)
    · exact (hpow (Nat.Prime.isPrimePow (show Nat.Prime 107 from by decide +kernel))).elim
    · exact seed 28 303404524 236139036 197866740 7678848 (by decide +kernel)
    · exact seed 30 1277344716 1269024210 498175416 1077259266 (by decide +kernel)
    · exact (hpow (Nat.Prime.isPrimePow (show Nat.Prime 131 from by decide +kernel))).elim
    · exact (hpow (Nat.Prime.isPrimePow (show Nat.Prime 139 from by decide +kernel))).elim
    · exact seed 36 78965419628 23117307478 118247785590 17271334921 (by decide +kernel)
    · exact seed 38 499333381584 344751321154 473212019336 468701397222 (by decide +kernel)
    · exact (hpow (Nat.Prime.isPrimePow (show Nat.Prime 163 from by decide +kernel))).elim
    · exact seed 42 5117392458156 5117392458156 3755977809018 1395688473793 (by decide +kernel)
    · exact (hpow (Nat.Prime.isPrimePow (show Nat.Prime 179 from by decide +kernel))).elim
    · exact seed 46 4626135339998 2965501791553 2001868522343 17644927588253 (by decide +kernel)

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2_H2_R1
