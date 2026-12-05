import OMAStatements.S_mo_168559
import Mathlib
open OMA.S_mo_168559
namespace OMAAux_S_mo_168559
-- qualify: α
theorem main_aux :
    (∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ OMA.S_mo_168559.α.range) ∧ OMA.S_mo_168559.α.range.index = 0  := by
  let φ : FreeGroup (Fin 2) →* DihedralGroup 0 := FreeGroup.lift fun i => DihedralGroup.sr (if i = 0 then 0 else 1)
  have two : ∀ i : Fin 2, φ (FreeGroup.of i ^ 2) = 1 := by
    intro i
    rw [map_pow, pow_two]
    simp only [φ, FreeGroup.lift_apply_of]
    exact DihedralGroup.sr_mul_self _
  have triv : ∀ x ∈ OMA.S_mo_168559.α.range, φ x = 1 := by
    rintro x ⟨y, rfl⟩
    have : φ.comp OMA.S_mo_168559.α = 1 := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      rw [MonoidHom.comp_apply, MonoidHom.one_apply]
      unfold OMA.S_mo_168559.α
      rw [FreeGroup.lift_apply_of]
      exact two i
    exact DFunLike.congr_fun this y
  have ab1 : φ OMA.S_mo_168559.ab = DihedralGroup.r 1 := by
    unfold OMA.S_mo_168559.ab
    simp only [φ, map_mul, FreeGroup.lift_apply_of, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide),
      DihedralGroup.sr_mul_sr, sub_zero]
  have pw : ∀ n : ℕ, φ (OMA.S_mo_168559.ab ^ n) = DihedralGroup.r (n : ZMod 0) := by
    intro n
    rw [map_pow, ab1, DihedralGroup.r_one_pow]
  have sep : ∀ j k : ℕ, j ≠ k → (OMA.S_mo_168559.ab ^ j)⁻¹ * OMA.S_mo_168559.ab ^ k ∉ OMA.S_mo_168559.α.range := by
    intro j k hjk h
    have := triv _ h
    rw [map_mul, map_inv, inv_mul_eq_one, pw, pw] at this
    have e : (j : ZMod 0) = (k : ZMod 0) := DihedralGroup.r.inj this
    exact hjk (Nat.cast_injective (R := ℤ) e)
  refine ⟨sep, ?_⟩
  have inj : Function.Injective fun n : ℕ => (QuotientGroup.mk (OMA.S_mo_168559.ab ^ n) : FreeGroup (Fin 2) ⧸ OMA.S_mo_168559.α.range) := by
    intro j k h
    by_contra hjk
    exact sep j k hjk (QuotientGroup.eq.mp h)
  have := Infinite.of_injective _ inj
  exact Nat.card_eq_zero_of_infinite
end OMAAux_S_mo_168559

theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by exact @OMAAux_S_mo_168559.main_aux
