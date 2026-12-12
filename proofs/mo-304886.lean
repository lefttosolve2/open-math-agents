import OMAStatements.S_mo_304886
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_304886

namespace OMA.P_mo_304886

variable {M V : Type} [AddCommGroup V] [Module ℝ V]

theorem inner_at_zero (H : HadamardBasepoint M V) (ξ : V) :
    H.inner ξ 0 = 0 := by
  rw [H.inner_symm ξ 0]
  have h := H.inner_add_left 0 0 ξ
  rw [zero_add] at h
  linarith

theorem inner_at_neg (H : HadamardBasepoint M V) (ξ v : V) :
    H.inner (-ξ) v = -H.inner ξ v := by
  simpa only [neg_one_smul, neg_one_mul] using H.inner_smul_left (-1) ξ v

theorem term_le_conj (H : HadamardBasepoint M V) (F : M → ℝ) (y : M) (ξ : V) :
    ((H.inner ξ (H.log y) - F y : ℝ) : EReal) ≤ fenchelConj H F ξ :=
  le_iSup (fun z : M => ((H.inner ξ (H.log z) - F z : ℝ) : EReal)) y

theorem young (H : HadamardBasepoint M V) (F : M → ℝ) (y : M) (ξ : V) :
    (H.inner ξ (H.log y) : EReal) ≤ (F y : EReal) + fenchelConj H F ξ := by
  calc
    (H.inner ξ (H.log y) : EReal) =
        (F y : EReal) + ((H.inner ξ (H.log y) - F y : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
    _ ≤ _ := add_le_add_right (term_le_conj H F y ξ) _

theorem subgradient_iff (H : HadamardBasepoint M V) (F : M → ℝ) (ξ : V) :
    fenchelConj H F ξ = ((-F H.p : ℝ) : EReal) ↔ IsSubgradient H F ξ := by
  constructor
  · intro h y
    have hy := term_le_conj H F y ξ
    rw [h, EReal.coe_le_coe_iff] at hy
    linarith
  · intro h
    apply le_antisymm
    · apply iSup_le
      intro y
      apply EReal.coe_le_coe_iff.mpr
      have hy := h y
      linarith
    · simpa only [H.log_p, inner_at_zero, zero_sub] using term_le_conj H F H.p ξ

theorem biconj_le (H : HadamardBasepoint M V) (F : M → ℝ) (x : M) :
    fenchelBiconj H F x ≤ (F x : EReal) := by
  exact iSup_le fun ξ => EReal.sub_le_of_le_add (young H F x ξ)

theorem neg_conj_le (H : HadamardBasepoint M V) (F : M → ℝ) (x : M) (ξ : V) :
    -fenchelConj H F ξ ≤ ((F x - H.inner ξ (H.log x) : ℝ) : EReal) := by
  have h := EReal.neg_le_neg_iff.mpr (term_le_conj H F x ξ)
  rw [← EReal.coe_neg, neg_sub] at h
  exact h

theorem pos_conj (ξ : ℝ) :
    fenchelConj posRealHadamard halfLogSq ξ = ((ξ ^ 2 / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro y
    apply EReal.coe_le_coe_iff.mpr
    change ξ * Real.log y.val - (Real.log y.val) ^ 2 / 2 ≤ ξ ^ 2 / 2
    nlinarith [sq_nonneg (ξ - Real.log y.val)]
  · refine le_trans ?_ (term_le_conj posRealHadamard halfLogSq
      (posRealHadamard.exp ξ) ξ)
    apply EReal.coe_le_coe_iff.mpr
    change ξ ^ 2 / 2 ≤ ξ * Real.log (Real.exp ξ) - (Real.log (Real.exp ξ)) ^ 2 / 2
    rw [Real.log_exp]
    ring_nf
    rfl

end OMA.P_mo_304886

open OMA.P_mo_304886

theorem OMA.solution : type_of% @OMA.S_mo_304886.main := by
  constructor
  · intro M V _ _ H F G
    refine ⟨young H F, subgradient_iff H F, ?_, ?_, biconj_le H F, ?_, ?_⟩
    · intro h ξ
      apply iSup_le
      intro y
      exact le_trans (EReal.coe_le_coe_iff.mpr (sub_le_sub_left (h y) _))
        (term_le_conj H F y ξ)
    · intro ξ₁ ξ₂ t a₁ a₂ ht ht' h₁ h₂
      apply iSup_le
      intro y
      have hy₁ := EReal.coe_le_coe_iff.mp ((term_le_conj H F y ξ₁).trans h₁)
      have hy₂ := EReal.coe_le_coe_iff.mp ((term_le_conj H F y ξ₂).trans h₂)
      apply EReal.coe_le_coe_iff.mpr
      rw [H.inner_add_left, H.inner_smul_left, H.inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_left hy₁ ht,
        mul_le_mul_of_nonneg_left hy₂ (sub_nonneg.mpr ht')]
    · rintro ⟨ξ, hξ⟩
      apply le_antisymm (biconj_le H F H.p)
      refine le_trans ?_ (le_iSup (fun v : V =>
        (H.inner v (H.log H.p) : EReal) - fenchelConj H F v) ξ)
      rw [H.log_p, inner_at_zero, (subgradient_iff H F ξ).mpr hξ, ← EReal.coe_sub,
        zero_sub, neg_neg]
    · intro x ξ
      calc
        -fenchelConj H F ξ + -fenchelConj H G (-ξ) ≤
            ((F x - H.inner ξ (H.log x) : ℝ) : EReal) +
              ((G x - H.inner (-ξ) (H.log x) : ℝ) : EReal) :=
          add_le_add (neg_conj_le H F x ξ) (neg_conj_le H G x (-ξ))
        _ = _ := by
          rw [inner_at_neg, ← EReal.coe_add]
          congr 1
          ring
  · refine ⟨pos_conj, ?_⟩
    intro x
    apply le_antisymm (biconj_le posRealHadamard halfLogSq x)
    refine le_trans ?_ (le_iSup (fun ξ : ℝ =>
      (posRealHadamard.inner ξ (posRealHadamard.log x) : EReal) -
        fenchelConj posRealHadamard halfLogSq ξ) (posRealHadamard.log x))
    rw [pos_conj, ← EReal.coe_sub]
    apply EReal.coe_le_coe_iff.mpr
    change (Real.log x.val) ^ 2 / 2 ≤
      Real.log x.val * Real.log x.val - (Real.log x.val) ^ 2 / 2
    ring_nf
    rfl
