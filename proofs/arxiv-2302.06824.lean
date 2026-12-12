import OMAStatements.S_arxiv_2302_06824

/- Proof idea: the kernel of fromRows U S is the image under P of the kernel of Pᵀ S P.
P is injective since Pᵀ P = 1. Its range lies in ker U and has dimension N - j = dim ker U, so
the two are equal. If x = P y, then U x = 0, and S x = 0 iff (P y)ᵀ S (P y) = 0 (S is PSD)
iff Pᵀ S P y = 0. Rank-nullity then gives rank (fromRows U S) = j + rank (Pᵀ S P). -/

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_06824.main := by
  intro N j n U P S hjn hU hP hUP hS
  set Q := Pᵀ * S * P with hQ
  set A := fromRows U S with hA
  -- P is injective
  have hPinj : Function.Injective P.mulVecLin := by
    intro x y hxy
    have h1 : (Pᵀ * P) *ᵥ x = (Pᵀ * P) *ᵥ y := by
      simp only [← mulVec_mulVec]; simp only [mulVecLin_apply] at hxy; rw [hxy]
    simpa [hP] using h1
  -- rank-nullity
  have rnU := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
  have rnP := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  have rnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have rnQ := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  simp only [Module.finrank_fin_fun] at rnU rnP rnA rnQ
  have hkerP : LinearMap.ker P.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hPinj
  rw [hkerP, finrank_bot] at rnP
  have hUr : Module.finrank ℝ (LinearMap.range U.mulVecLin) = j := hU
  have hjN : j ≤ N := by have := U.rank_le_card_width; simp at this; omega
  -- range P = ker U
  have hle : LinearMap.range P.mulVecLin ≤ LinearMap.ker U.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    simp [mulVec_mulVec, hUP]
  have hrange : LinearMap.range P.mulVecLin = LinearMap.ker U.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  -- ker A = map P (ker Q)
  have hmap : (LinearMap.ker Q.mulVecLin).map P.mulVecLin = LinearMap.ker A.mulVecLin := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, mulVecLin_apply, hA, fromRows_mulVec]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hU0 : U *ᵥ (P *ᵥ y) = 0 := by simp [mulVec_mulVec, hUP]
      have hS0 : S *ᵥ (P *ᵥ y) = 0 := by
        rw [← hS.dotProduct_mulVec_zero_iff]
        have : y ⬝ᵥ (Q *ᵥ y) = 0 := by rw [hy]; simp
        rw [hQ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
        simpa using this
      rw [hU0, hS0]; ext (_ | _) <;> rfl
    · intro hx
      have hU0 : U *ᵥ x = 0 := by
        funext i; have := congrFun hx (Sum.inl i); simpa using this
      have hS0 : S *ᵥ x = 0 := by
        funext i; have := congrFun hx (Sum.inr i); simpa using this
      have : x ∈ LinearMap.range P.mulVecLin := by
        rw [hrange]; simpa using hU0
      obtain ⟨y, rfl⟩ := this
      refine ⟨y, ?_, rfl⟩
      simp only [mulVecLin_apply] at hS0 ⊢
      rw [hQ, ← mulVec_mulVec, ← mulVec_mulVec, hS0, mulVec_zero]
  have hkerEq : Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker Q.mulVecLin) := by
    rw [← hmap]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hPinj _)).symm
  have hAr : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
  have hQr : Q.rank = Module.finrank ℝ (LinearMap.range Q.mulVecLin) := rfl
  rw [hAr, hQr]
  omega
