import OMAStatements.S_mo_304886

namespace OMA.P_mo_304886

open OMA.S_mo_304886

section GeneralHadamardDuality

variable {M V : Type} [AddCommGroup V] [Module ℝ V]

private lemma inner_zero_right (H : HadamardBasepoint M V) (ξ : V) :
    H.inner ξ 0 = 0 := by
  rw [H.inner_symm, ← zero_smul ℝ (0 : V), H.inner_smul_left, zero_mul]

private lemma inner_neg_left (H : HadamardBasepoint M V) (ξ v : V) :
    H.inner (-ξ) v = -H.inner ξ v := by
  rw [← neg_one_smul ℝ ξ, H.inner_smul_left, neg_one_mul]

private lemma fenchelConj_ge (H : HadamardBasepoint M V) (F : M → ℝ) (y : M) (ξ : V) :
    ((H.inner ξ (H.log y) - F y : ℝ) : EReal) ≤ fenchelConj H F ξ :=
  le_iSup (fun z : M => ((H.inner ξ (H.log z) - F z : ℝ) : EReal)) y

private lemma fenchel_young (H : HadamardBasepoint M V) (F : M → ℝ) (y : M) (ξ : V) :
    ((H.inner ξ (H.log y) : ℝ) : EReal) ≤ (F y : EReal) + fenchelConj H F ξ := by
  have h := fenchelConj_ge H F y ξ
  calc
    ((H.inner ξ (H.log y) : ℝ) : EReal)
        = (F y : EReal) + ((H.inner ξ (H.log y) - F y : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
    _ ≤ (F y : EReal) + fenchelConj H F ξ := add_le_add (le_refl _) h

private lemma fenchelConj_eq_iff_subgrad (H : HadamardBasepoint M V) (F : M → ℝ) (ξ : V) :
    fenchelConj H F ξ = ((-F H.p : ℝ) : EReal) ↔ IsSubgradient H F ξ := by
  have hge : ((-F H.p : ℝ) : EReal) ≤ fenchelConj H F ξ := by
    have hp := fenchelConj_ge H F H.p ξ
    rw [H.log_p, inner_zero_right, zero_sub] at hp
    exact hp
  constructor
  · intro heq y
    have hy : ((H.inner ξ (H.log y) - F y : ℝ) : EReal) ≤ ((-F H.p : ℝ) : EReal) := by
      rw [← heq]
      exact fenchelConj_ge H F y ξ
    have hreal : H.inner ξ (H.log y) - F y ≤ -F H.p := EReal.coe_le_coe_iff.mp hy
    linarith
  · intro hsub
    refine le_antisymm ?_ hge
    refine iSup_le fun y => ?_
    exact EReal.coe_le_coe_iff.mpr (by linarith [hsub y])

private lemma fenchelConj_anti (H : HadamardBasepoint M V) (F G : M → ℝ)
    (hFG : ∀ y : M, F y ≤ G y) (ξ : V) :
    fenchelConj H G ξ ≤ fenchelConj H F ξ := by
  refine iSup_le fun y => ?_
  have hy : ((H.inner ξ (H.log y) - G y : ℝ) : EReal) ≤
      ((H.inner ξ (H.log y) - F y : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith [hFG y])
  exact le_trans hy (fenchelConj_ge H F y ξ)

private lemma fenchelConj_convex (H : HadamardBasepoint M V) (F : M → ℝ)
    (ξ₁ ξ₂ : V) (t a₁ a₂ : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : fenchelConj H F ξ₁ ≤ (a₁ : EReal)) (h2 : fenchelConj H F ξ₂ ≤ (a₂ : EReal)) :
    fenchelConj H F (t • ξ₁ + (1 - t) • ξ₂) ≤ ((t * a₁ + (1 - t) * a₂ : ℝ) : EReal) := by
  refine iSup_le fun y => ?_
  have hy1 : H.inner ξ₁ (H.log y) - F y ≤ a₁ :=
    EReal.coe_le_coe_iff.mp (le_trans (fenchelConj_ge H F y ξ₁) h1)
  have hy2 : H.inner ξ₂ (H.log y) - F y ≤ a₂ :=
    EReal.coe_le_coe_iff.mp (le_trans (fenchelConj_ge H F y ξ₂) h2)
  have hlin :
      H.inner (t • ξ₁ + (1 - t) • ξ₂) (H.log y) - F y =
        t * (H.inner ξ₁ (H.log y) - F y) + (1 - t) * (H.inner ξ₂ (H.log y) - F y) := by
    rw [H.inner_add_left, H.inner_smul_left, H.inner_smul_left]
    ring
  refine EReal.coe_le_coe_iff.mpr ?_
  rw [hlin]
  nlinarith

private lemma fenchelBiconj_le (H : HadamardBasepoint M V) (F : M → ℝ) (x : M) :
    fenchelBiconj H F x ≤ (F x : EReal) := by
  refine iSup_le fun ξ => ?_
  have hneg : -fenchelConj H F ξ ≤ ((F x - H.inner ξ (H.log x) : ℝ) : EReal) := by
    have h1 : -fenchelConj H F ξ ≤ -((H.inner ξ (H.log x) - F x : ℝ) : EReal) :=
      EReal.neg_le_neg_iff.mpr (fenchelConj_ge H F x ξ)
    have h2 : -((H.inner ξ (H.log x) - F x : ℝ) : EReal) =
        ((F x - H.inner ξ (H.log x) : ℝ) : EReal) := by
      rw [← EReal.coe_neg]
      congr 1
      ring
    rwa [h2] at h1
  calc
    ((H.inner ξ (H.log x) : ℝ) : EReal) - fenchelConj H F ξ
        = ((H.inner ξ (H.log x) : ℝ) : EReal) + (-fenchelConj H F ξ) := rfl
    _ ≤ ((H.inner ξ (H.log x) : ℝ) : EReal) + ((F x - H.inner ξ (H.log x) : ℝ) : EReal) :=
          add_le_add (le_refl _) hneg
    _ = (F x : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring

private lemma fenchelBiconj_eq_of_subgrad (H : HadamardBasepoint M V) (F : M → ℝ)
    (hsub : ∃ ξ : V, IsSubgradient H F ξ) :
    fenchelBiconj H F H.p = (F H.p : EReal) := by
  refine le_antisymm (fenchelBiconj_le H F H.p) ?_
  rcases hsub with ⟨ξ, hξ⟩
  have hle : (((H.inner ξ (H.log H.p) : ℝ) : EReal) - fenchelConj H F ξ) ≤ fenchelBiconj H F H.p :=
    le_iSup (fun η : V => (((H.inner η (H.log H.p) : ℝ) : EReal) - fenchelConj H F η)) ξ
  have heq : fenchelConj H F ξ = ((-F H.p : ℝ) : EReal) :=
    (fenchelConj_eq_iff_subgrad H F ξ).mpr hξ
  rw [H.log_p, inner_zero_right, heq] at hle
  have hval : ((0 : ℝ) : EReal) - ((-F H.p : ℝ) : EReal) = (F H.p : EReal) := by
    rw [← EReal.coe_sub]
    congr 1
    ring
  rwa [hval] at hle

private lemma weak_duality (H : HadamardBasepoint M V) (F G : M → ℝ) (x : M) (ξ : V) :
    (-fenchelConj H F ξ) + (-fenchelConj H G (-ξ)) ≤ ((F x + G x : ℝ) : EReal) := by
  have hF : -fenchelConj H F ξ ≤ ((F x - H.inner ξ (H.log x) : ℝ) : EReal) := by
    have h1 : -fenchelConj H F ξ ≤ -((H.inner ξ (H.log x) - F x : ℝ) : EReal) :=
      EReal.neg_le_neg_iff.mpr (fenchelConj_ge H F x ξ)
    have h2 : -((H.inner ξ (H.log x) - F x : ℝ) : EReal) =
        ((F x - H.inner ξ (H.log x) : ℝ) : EReal) := by
      rw [← EReal.coe_neg]
      congr 1
      ring
    rwa [h2] at h1
  have hG : -fenchelConj H G (-ξ) ≤ ((G x + H.inner ξ (H.log x) : ℝ) : EReal) := by
    have h1 : -fenchelConj H G (-ξ) ≤ -((H.inner (-ξ) (H.log x) - G x : ℝ) : EReal) :=
      EReal.neg_le_neg_iff.mpr (fenchelConj_ge H G x (-ξ))
    have h2 : -((H.inner (-ξ) (H.log x) - G x : ℝ) : EReal) =
        ((G x + H.inner ξ (H.log x) : ℝ) : EReal) := by
      rw [inner_neg_left, ← EReal.coe_neg]
      congr 1
      ring
    rwa [h2] at h1
  calc
    (-fenchelConj H F ξ) + (-fenchelConj H G (-ξ))
        ≤ ((F x - H.inner ξ (H.log x) : ℝ) : EReal) +
            ((G x + H.inner ξ (H.log x) : ℝ) : EReal) := add_le_add hF hG
    _ = ((F x + G x : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring

end GeneralHadamardDuality

section PosRealWitness

private lemma posReal_fenchelConj (ξ : ℝ) :
    fenchelConj posRealHadamard halfLogSq ξ = ((ξ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y => ?_
    refine EReal.coe_le_coe_iff.mpr ?_
    change ξ * Real.log y.1 - (Real.log y.1) ^ 2 / 2 ≤ ξ ^ 2 / 2
    nlinarith [sq_nonneg (ξ - Real.log y.1)]
  · let y₀ : {x : ℝ // 0 < x} := ⟨Real.exp ξ, Real.exp_pos ξ⟩
    have hge := fenchelConj_ge posRealHadamard halfLogSq y₀ ξ
    have hval : posRealHadamard.inner ξ (posRealHadamard.log y₀) - halfLogSq y₀ = ξ ^ 2 / 2 := by
      change ξ * Real.log (Real.exp ξ) - (Real.log (Real.exp ξ)) ^ 2 / 2 = ξ ^ 2 / 2
      rw [Real.log_exp]
      ring
    rwa [hval] at hge

private lemma posReal_fenchelBiconj (x : {x : ℝ // 0 < x}) :
    fenchelBiconj posRealHadamard halfLogSq x = (halfLogSq x : EReal) := by
  refine le_antisymm (fenchelBiconj_le posRealHadamard halfLogSq x) ?_
  let ξ₀ : ℝ := Real.log x.1
  have hge :
      (((posRealHadamard.inner ξ₀ (posRealHadamard.log x) : ℝ) : EReal) -
        fenchelConj posRealHadamard halfLogSq ξ₀) ≤
      fenchelBiconj posRealHadamard halfLogSq x :=
    le_iSup (fun ξ : ℝ => (((posRealHadamard.inner ξ (posRealHadamard.log x) : ℝ) : EReal) -
      fenchelConj posRealHadamard halfLogSq ξ)) ξ₀
  rw [posReal_fenchelConj ξ₀] at hge
  have hval :
      (((posRealHadamard.inner ξ₀ (posRealHadamard.log x) : ℝ) : EReal) -
        ((ξ₀ ^ 2 / 2 : ℝ) : EReal)) = (halfLogSq x : EReal) := by
    rw [← EReal.coe_sub]
    congr 1
    change Real.log x.1 * Real.log x.1 - (Real.log x.1) ^ 2 / 2 = (Real.log x.1) ^ 2 / 2
    ring
  rwa [hval] at hge

end PosRealWitness

end OMA.P_mo_304886

theorem OMA.solution : type_of% @OMA.S_mo_304886.main := by
  refine ⟨?_, ?_⟩
  · intro M V _ _ H F G
    exact ⟨OMA.P_mo_304886.fenchel_young H F,
           OMA.P_mo_304886.fenchelConj_eq_iff_subgrad H F,
           OMA.P_mo_304886.fenchelConj_anti H F G,
           OMA.P_mo_304886.fenchelConj_convex H F,
           OMA.P_mo_304886.fenchelBiconj_le H F,
           OMA.P_mo_304886.fenchelBiconj_eq_of_subgrad H F,
           OMA.P_mo_304886.weak_duality H F G⟩
  · exact ⟨OMA.P_mo_304886.posReal_fenchelConj, OMA.P_mo_304886.posReal_fenchelBiconj⟩
