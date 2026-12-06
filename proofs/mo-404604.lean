import OMAStatements.S_mo_404604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404604.main := by
  intro n m z X Y
  have hX : ∀ v, X v = ∑ i : Fin m, v i • z i.castSucc := by
    intro v; simp [X, LinearMap.sum_apply]
  have hY : ∀ v, Y v = ∑ i : Fin m, v i • z i.succ := by
    intro v; simp [Y, LinearMap.sum_apply]
  have hYA : ∀ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ i : Fin m, A (z i.castSucc) = z i.succ) → Y = A.comp X := by
    intro A hA
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, hX, hY, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, hA]
  have hXe : ∀ i : Fin m, X (Pi.single i 1) = z i.castSucc := by
    intro i; rw [hX]; simp [Pi.single_apply]
  have hYe : ∀ i : Fin m, Y (Pi.single i 1) = z i.succ := by
    intro i; rw [hY]; simp [Pi.single_apply]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨A, hA⟩ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hYA A hA, LinearMap.comp_apply, hv, map_zero]
  · intro hker
    let Xb := (LinearMap.ker X).liftQ X le_rfl
    let Yb := (LinearMap.ker X).liftQ Y hker
    have hXb : LinearMap.ker Xb = ⊥ := Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
    obtain ⟨L, hL⟩ := Xb.exists_leftInverse_of_injective hXb
    refine ⟨Yb.comp L, fun i => ?_⟩
    have h1 : z i.castSucc = Xb ((LinearMap.ker X).mkQ (Pi.single i 1)) := by
      rw [← hXe i]; rfl
    rw [h1, LinearMap.comp_apply, ← LinearMap.comp_apply L Xb, hL, LinearMap.id_apply,
      ← hYe i]
    rfl
  · intro A P G hA hXG hPP hPn
    have hYG : Y.comp G = A.comp P := by
      rw [hYA A hA, LinearMap.comp_assoc, hXG]
    refine ⟨hYG, fun ε hε => ⟨fun h u hu => ?_, fun h u => ?_⟩⟩
    · have := h u
      rw [hYG, LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero, sub_zero] at this
      exact this
    · rw [hYG, LinearMap.comp_apply, ← map_sub]
      have hk : u - P u ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply P P, hPP, sub_self]
      calc ‖A (u - P u)‖ ≤ ε * ‖u - P u‖ := h _ hk
        _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_left (hPn u) hε
