import OMAStatements.S_mo_173389
import Mathlib

open OMA.S_mo_173389 in
theorem OMA.solution : type_of% @OMA.S_mo_173389.main := by
  intro n d k act keep ι _ _ b L
  have hmul : ∀ g h, L (g * h) = L g ∘ₗ L h := by
    intro g h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    show (act (g * h)) (x : P d) = (act g) ((act h) (x : P d))
    rw [map_mul]
    rfl
  set S : H d k →ₗ[ℂ] H d k := ∑ g, L g with hS
  have hsum : (∑ g, LinearMap.toMatrix b b (L g)) = LinearMap.toMatrix b b S := by
    rw [hS, map_sum]
  rw [hsum, Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix]
  have hW : (⨅ g, LinearMap.ker (L g - LinearMap.id)) = LinearMap.range S := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_iInf] at hx
      have hfix : ∀ g, L g x = x := fun g => by
        have := hx g
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
        exact this
      have hSx : S x = (Fintype.card (G n) : ℂ) • x := by
        rw [hS, LinearMap.sum_apply]
        simp [hfix, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      have hc : (Fintype.card (G n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      refine ⟨(Fintype.card (G n) : ℂ)⁻¹ • x, ?_⟩
      rw [map_smul, hSx, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · rintro x ⟨y, rfl⟩
      rw [Submodule.mem_iInf]
      intro h
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      rw [hS, LinearMap.sum_apply, map_sum]
      simp_rw [← LinearMap.comp_apply, ← hmul]
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)
  rw [hW]
