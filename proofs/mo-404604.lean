import OMAStatements.S_mo_404604

namespace OMA.P_mo_404604

open OMA.S_mo_404604

theorem solution : type_of% @OMA.S_mo_404604.main := by
  intro n m z
  dsimp only
  set X : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin m, (LinearMap.proj i).smulRight (z i.castSucc)
  set Y : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin m, (LinearMap.proj i).smulRight (z i.succ)
  have hX_single : ∀ i : Fin m, X (Pi.single i 1) = z i.castSucc := by
    intro i
    simp only [X, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hY_single : ∀ i : Fin m, Y (Pi.single i 1) = z i.succ := by
    intro i
    simp only [Y, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hAX_eq_Y : ∀ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ i : Fin m, A (z i.castSucc) = z i.succ) → A.comp X = Y := by
    intro A hA
    ext v
    simp only [LinearMap.comp_apply, X, Y, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, map_sum, map_smul, hA]
  constructor
  · constructor
    · rintro ⟨A, hA⟩ v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have h1 : A (X v) = Y v := LinearMap.congr_fun (hAX_eq_Y A hA) v
      rw [← h1, hv, map_zero]
    · intro hker
      let qY : ((Fin m → ℝ) ⧸ LinearMap.ker X) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        Submodule.liftQ (LinearMap.ker X) Y hker
      let f : LinearMap.range X →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        qY.comp X.quotKerEquivRange.symm.toLinearMap
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range X)
      let proj := (LinearMap.range X).projectionOnto W hW
      refine ⟨f.comp proj, fun i => ?_⟩
      rw [← hX_single i, ← hY_single i]
      have hmem : X (Pi.single i 1) ∈ LinearMap.range X := ⟨Pi.single i 1, rfl⟩
      have hp : proj (X (Pi.single i 1)) = ⟨X (Pi.single i 1), hmem⟩ :=
        Submodule.projectionOnto_apply_left hW ⟨X (Pi.single i 1), hmem⟩
      rw [LinearMap.comp_apply, hp]
      change qY (X.quotKerEquivRange.symm (X.quotKerEquivRange (Submodule.Quotient.mk (Pi.single i 1)))) =
        Y (Pi.single i 1)
      rw [LinearEquiv.symm_apply_apply]
      rfl
  · intro A P G hA hXG hPP hcontr
    have hYG : Y.comp G = A.comp P := by
      rw [← hAX_eq_Y A hA, LinearMap.comp_assoc, hXG]
    refine ⟨hYG, fun ε hε => ?_⟩
    constructor
    · intro hall u hu
      have hPu : P u = 0 := LinearMap.mem_ker.mp hu
      have h1 := hall u
      rw [hYG, LinearMap.comp_apply, hPu, map_zero, sub_zero] at h1
      exact h1
    · intro hker u
      have hmem : u - P u ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub]
        have hPPu : P (P u) = P u := LinearMap.congr_fun hPP u
        rw [hPPu, sub_self]
      have hdiff : A u - (Y.comp G) u = A (u - P u) := by
        rw [hYG, LinearMap.comp_apply, map_sub]
      rw [hdiff]
      exact (hker (u - P u) hmem).trans (mul_le_mul_of_nonneg_left (hcontr u) hε)

end OMA.P_mo_404604

theorem OMA.solution : type_of% @OMA.S_mo_404604.main :=
  OMA.P_mo_404604.solution
