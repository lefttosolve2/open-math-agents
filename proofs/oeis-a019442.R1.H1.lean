import OMAReductions.R_oeis_a019442_R1

-- Step oeis-a019442.R1.H1: hypothesis H1 of reduction oeis-a019442.R1
-- Credit: @ehsanmok

/-!
Paley construction of type I. For a prime p with p % 4 = 3 let chi be the quadratic character
of ZMod p. On the index set Option (ZMod p) put S none none = 0, S none (some b) = 1,
S (some a) none = -1 and S (some a) (some b) = chi (a - b). Then S is skew, and
S * S.transpose = p • 1 by the character sums
sum_y chi y = 0 and sum_y chi y * chi (y + c) = -1 for c nonzero. Hence 1 + S is a
Hadamard matrix of order p + 1, which is then reindexed to Fin (p + 1).
-/

open OMA.S_oeis_a019442

lemma paley_shift_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) (hc : c ≠ 0) :
    ∑ y : ZMod p, quadraticChar (ZMod p) y * quadraticChar (ZMod p) (y + c) = -1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have pt : ∀ y : ZMod p, quadraticChar (ZMod p) y * quadraticChar (ZMod p) (y + c)
      = quadraticChar (ZMod p) (1 + c * y⁻¹) - (if y = 0 then 1 else 0) := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · have h : y + c = y * (1 + c * y⁻¹) := by field_simp
      rw [h, map_mul, ← mul_assoc, ← pow_two, quadraticChar_sq_one hy]
      simp [hy]
  simp_rw [pt]
  rw [Finset.sum_sub_distrib]
  have bij : Function.Bijective (fun y : ZMod p => 1 + c * y⁻¹) := by
    apply Finite.injective_iff_bijective.mp
    intro a b h
    simpa [hc] using h
  rw [Function.Bijective.sum_comp bij (fun z => quadraticChar (ZMod p) z),
    quadraticChar_sum_zero hF]
  simp

lemma paley_sq_sum (p : ℕ) [Fact p.Prime] :
    ∑ y : ZMod p, quadraticChar (ZMod p) y * quadraticChar (ZMod p) y = (p : ℤ) - 1 := by
  have pt : ∀ y : ZMod p, quadraticChar (ZMod p) y * quadraticChar (ZMod p) y
      = 1 - (if y = 0 then 1 else 0) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · rw [← pow_two, quadraticChar_sq_one hy]
      simp [hy]
  simp_rw [pt]
  rw [Finset.sum_sub_distrib]
  simp [ZMod.card]

lemma paley_option (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∃ H : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * H.transpose = ((p : ℤ) + 1) • (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ) := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, ZMod.exists_sq_eq_neg_one_iff]
    simp [hp4]
  have anti : ∀ a b : ZMod p,
      quadraticChar (ZMod p) (b - a) = - quadraticChar (ZMod p) (a - b) := by
    intro a b
    rw [show b - a = -1 * (a - b) by ring, map_mul, hneg]
    ring
  have sum0 : ∀ a : ZMod p, ∑ x : ZMod p, quadraticChar (ZMod p) (a - x) = 0 := by
    intro a
    exact (Equiv.sum_comp (Equiv.subLeft a) (fun z => quadraticChar (ZMod p) z)).trans
      (quadraticChar_sum_zero hF)
  have sum2 : ∀ a b : ZMod p, ∑ x : ZMod p,
      quadraticChar (ZMod p) (a - x) * quadraticChar (ZMod p) (b - x)
        = if a = b then (p : ℤ) - 1 else -1 := by
    intro a b
    have e : ∀ x : ZMod p, quadraticChar (ZMod p) (a - x) * quadraticChar (ZMod p) (b - x)
        = (fun y => quadraticChar (ZMod p) y * quadraticChar (ZMod p) (y + (b - a)))
            (Equiv.subLeft a x) := by
      intro x
      simp only [Equiv.subLeft_apply]
      rw [show a - x + (b - a) = b - x by ring]
    simp_rw [e]
    rw [Equiv.sum_comp (Equiv.subLeft a)
      (fun y => quadraticChar (ZMod p) y * quadraticChar (ZMod p) (y + (b - a)))]
    by_cases hab : a = b
    · subst hab
      simp only [sub_self, add_zero, if_true]
      exact paley_sq_sum p
    · rw [if_neg hab]
      exact paley_shift_sum p hp2 (b - a) (sub_ne_zero.mpr (Ne.symm hab))
  obtain ⟨S, h00, h0s, hs0, hss⟩ : ∃ S : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ,
      S none none = 0 ∧ (∀ b, S none (some b) = 1) ∧ (∀ a, S (some a) none = -1) ∧
        ∀ a b, S (some a) (some b) = quadraticChar (ZMod p) (a - b) :=
    ⟨fun i j => match i, j with
      | none, none => 0
      | none, some _ => 1
      | some _, none => -1
      | some a, some b => quadraticChar (ZMod p) (a - b),
      rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have hT : S.transpose = -S := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    rcases i with _ | a <;> rcases j with _ | b
    · simp [h00]
    · simp [h0s, hs0]
    · simp [h0s, hs0]
    · rw [hss, hss]
      exact anti a b
  have hSS : S * S.transpose = (p : ℤ) • (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [Matrix.transpose_apply]
    rcases i with _ | a <;> rcases j with _ | b
    · simp [h00, h0s, ZMod.card]
    · rw [h00, zero_mul, zero_add]
      simp only [h0s, hss, one_mul, sum0]
      simp
    · rw [h00, mul_zero, zero_add]
      simp only [h0s, hss, mul_one, sum0]
      simp
    · simp only [hs0, hss, sum2]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
  refine ⟨1 + S, ?_, ?_⟩
  · intro i j
    rw [Matrix.add_apply]
    rcases i with _ | a <;> rcases j with _ | b
    · simp [h00]
    · simp [h0s]
    · simp [hs0]
    · by_cases hab : a = b
      · subst hab
        simp [hss]
      · rw [hss, Matrix.one_apply_ne (by simpa using hab), zero_add]
        exact quadraticChar_dichotomy (sub_ne_zero.mpr hab)
  · calc (1 + S) * (1 + S).transpose = 1 + S + S.transpose + S * S.transpose := by
          rw [Matrix.transpose_add, Matrix.transpose_one]
          noncomm_ring
      _ = ((p : ℤ) + 1) • (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ) := by
          rw [hSS, hT, add_smul, one_smul]
          abel

theorem paley_fin (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 3) : HasHadamard (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, hH, hHH⟩ := paley_option p (by omega)
  have hc : Fintype.card (Option (ZMod p)) = p + 1 := by
    rw [Fintype.card_option, ZMod.card]
  refine ⟨H.submatrix (Fintype.equivFinOfCardEq hc).symm (Fintype.equivFinOfCardEq hc).symm,
    fun i j => hH _ _, ?_⟩
  have hHH2 : H * H.transpose
      = ((p + 1 : ℕ) : ℤ) • (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ) := by
    rw [hHH]
    push_cast
    rfl
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hHH2]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply]
  simp

theorem OMA.solution : OMA.R_oeis_a019442_R1.H1 := fun p _ hp h8 => paley_fin p hp h8
