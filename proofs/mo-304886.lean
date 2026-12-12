import OMAStatements.S_mo_304886
import Mathlib

/-!
Every claim reduces to the two defining properties of the supremum: each term is below
the conjugate (`L`) and the conjugate is below any common bound (`Lsup`).  The real
inequalities behind them are linear, except for the convexity (products with `t` and
`1 - t`) and the explicit example, where `ξ l - l^2/2 ≤ ξ^2/2` follows from `(ξ - l)^2 ≥ 0`
with equality at `l = ξ`.
-/

open OMA.S_mo_304886 in
theorem OMA.solution : type_of% @OMA.S_mo_304886.main := by
  have L : ∀ {M V : Type} [AddCommGroup V] [Module ℝ V] (H : HadamardBasepoint M V)
      (F : M → ℝ) (y : M) (ξ : V),
      ((H.inner ξ (H.log y) - F y : ℝ) : EReal) ≤ fenchelConj H F ξ := by
    intro M V _ _ H F y ξ
    unfold fenchelConj
    exact le_iSup (fun y : M => ((H.inner ξ (H.log y) - F y : ℝ) : EReal)) y
  have Lsup : ∀ {M V : Type} [AddCommGroup V] [Module ℝ V] (H : HadamardBasepoint M V)
      (F : M → ℝ) (ξ : V) (c : EReal),
      (∀ y, ((H.inner ξ (H.log y) - F y : ℝ) : EReal) ≤ c) → fenchelConj H F ξ ≤ c := by
    intro M V _ _ H F ξ c h
    unfold fenchelConj
    exact iSup_le h
  constructor
  · intro M V _ _ H F G
    have hin0 : ∀ ξ : V, H.inner ξ 0 = 0 := by
      intro ξ
      rw [H.inner_symm, ← zero_smul ℝ (0 : V), H.inner_smul_left, zero_mul]
    have hsub : ∀ ξ : V, fenchelConj H F ξ = ((-F H.p : ℝ) : EReal) ↔ IsSubgradient H F ξ := by
      intro ξ
      constructor
      · intro h y
        have h1 := L H F y ξ
        rw [h] at h1
        have h2 := EReal.coe_le_coe_iff.mp h1
        linarith
      · intro h
        apply le_antisymm
        · apply Lsup
          intro y
          have hy : F H.p + H.inner ξ (H.log y) ≤ F y := h y
          exact EReal.coe_le_coe_iff.mpr (by linarith)
        · have h1 := L H F H.p ξ
          have e : H.inner ξ (H.log H.p) - F H.p = -F H.p := by
            rw [H.log_p, hin0, zero_sub]
          rw [e] at h1
          exact h1
    have hbic : ∀ x : M, fenchelBiconj H F x ≤ (F x : EReal) := by
      intro x
      unfold fenchelBiconj
      apply iSup_le
      intro ξ
      have h1 : ((H.inner ξ (H.log x) : ℝ) : EReal) - fenchelConj H F ξ ≤
          ((H.inner ξ (H.log x) : ℝ) : EReal) - ((H.inner ξ (H.log x) - F x : ℝ) : EReal) :=
        EReal.sub_le_sub le_rfl (L H F x ξ)
      have h2 : ((H.inner ξ (H.log x) : ℝ) : EReal) - ((H.inner ξ (H.log x) - F x : ℝ) : EReal) =
          (F x : EReal) := by
        rw [← EReal.coe_sub, sub_sub_cancel]
      rw [h2] at h1
      exact h1
    refine ⟨?_, hsub, ?_, ?_, hbic, ?_, ?_⟩
    · intro y ξ
      have e : ((H.inner ξ (H.log y) : ℝ) : EReal) =
          ((F y + (H.inner ξ (H.log y) - F y) : ℝ) : EReal) := by
        rw [add_sub_cancel]
      rw [e, EReal.coe_add]
      exact add_le_add le_rfl (L H F y ξ)
    · intro hFG ξ
      apply Lsup
      intro y
      have h1 := hFG y
      exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) (L H F y ξ)
    · intro ξ₁ ξ₂ t a₁ a₂ ht0 ht1 h1 h2
      apply Lsup
      intro y
      have b1 := EReal.coe_le_coe_iff.mp ((L H F y ξ₁).trans h1)
      have b2 := EReal.coe_le_coe_iff.mp ((L H F y ξ₂).trans h2)
      have e : H.inner (t • ξ₁ + (1 - t) • ξ₂) (H.log y) =
          t * H.inner ξ₁ (H.log y) + (1 - t) * H.inner ξ₂ (H.log y) := by
        rw [H.inner_add_left, H.inner_smul_left, H.inner_smul_left]
      apply EReal.coe_le_coe_iff.mpr
      rw [e]
      have p1 := mul_le_mul_of_nonneg_left b1 ht0
      have p2 := mul_le_mul_of_nonneg_left b2 (sub_nonneg.mpr ht1)
      nlinarith
    · rintro ⟨ξ, hξ⟩
      apply le_antisymm (hbic H.p)
      show (F H.p : EReal) ≤
        ⨆ ξ : V, (((H.inner ξ (H.log H.p) : ℝ) : EReal) - fenchelConj H F ξ)
      refine le_iSup_of_le ξ ?_
      show (F H.p : EReal) ≤ ((H.inner ξ (H.log H.p) : ℝ) : EReal) - fenchelConj H F ξ
      rw [(hsub ξ).mpr hξ, H.log_p, hin0, ← EReal.coe_sub, zero_sub, neg_neg]
    · intro x ξ
      have hneg : H.inner (-ξ) (H.log x) = -H.inner ξ (H.log x) := by
        rw [← neg_one_smul ℝ ξ, H.inner_smul_left]
        ring
      have h1 := EReal.neg_le_neg_iff.mpr (L H F x ξ)
      have h2 := EReal.neg_le_neg_iff.mpr (L H G x (-ξ))
      refine le_trans (add_le_add h1 h2) ?_
      rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (le_of_eq (by rw [hneg]; ring))
  · have h8 : ∀ ξ : ℝ, fenchelConj posRealHadamard halfLogSq ξ = ((ξ ^ 2 / 2 : ℝ) : EReal) := by
      intro ξ
      apply le_antisymm
      · apply Lsup
        intro y
        apply EReal.coe_le_coe_iff.mpr
        show ξ * Real.log y.1 - (Real.log y.1) ^ 2 / 2 ≤ ξ ^ 2 / 2
        nlinarith [sq_nonneg (ξ - Real.log y.1)]
      · have h := L posRealHadamard halfLogSq ⟨Real.exp ξ, Real.exp_pos ξ⟩ ξ
        have e : posRealHadamard.inner ξ (posRealHadamard.log ⟨Real.exp ξ, Real.exp_pos ξ⟩) -
            halfLogSq ⟨Real.exp ξ, Real.exp_pos ξ⟩ = ξ ^ 2 / 2 := by
          show ξ * Real.log (Real.exp ξ) - (Real.log (Real.exp ξ)) ^ 2 / 2 = ξ ^ 2 / 2
          rw [Real.log_exp]
          ring
        rw [e] at h
        exact h
    refine ⟨h8, ?_⟩
    intro x
    unfold fenchelBiconj
    apply le_antisymm
    · apply iSup_le
      intro ξ
      rw [h8 ξ, ← EReal.coe_sub]
      apply EReal.coe_le_coe_iff.mpr
      show ξ * Real.log x.1 - ξ ^ 2 / 2 ≤ (Real.log x.1) ^ 2 / 2
      nlinarith [sq_nonneg (ξ - Real.log x.1)]
    · refine le_iSup_of_le (Real.log x.1) ?_
      rw [h8, ← EReal.coe_sub]
      apply EReal.coe_le_coe_iff.mpr
      show (Real.log x.1) ^ 2 / 2 ≤ Real.log x.1 * Real.log x.1 - (Real.log x.1) ^ 2 / 2
      exact le_of_eq (by ring)
