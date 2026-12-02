import OMAStatements.S_mo_168559
import Mathlib

namespace OMA.S_mo_168559

private lemma w_main :
    (∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range) ∧ α.range.index = 0 := by
  let φ : FreeGroup (Fin 2) →* DihedralGroup 0 :=
    FreeGroup.lift ![DihedralGroup.sr 0, DihedralGroup.sr 1]
  have hφ_α : ∀ g : FreeGroup (Fin 2), φ (α g) = 1 := by
    have hcomp : φ.comp α = 1 := by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · simp [φ, α, sq]
      · simp [φ, α, sq]
    intro g
    exact DFunLike.congr_fun hcomp g
  have hφ_ab : φ ab = DihedralGroup.r 1 := by
    simp [φ, ab]
  have hcosets : ∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
    intro j k hjk hmem
    obtain ⟨g, hg⟩ := hmem
    have h1 : φ ((ab ^ j)⁻¹ * ab ^ k) = 1 := by
      rw [← hg]
      exact hφ_α g
    rw [map_mul, map_inv, map_pow, map_pow, hφ_ab] at h1
    have hpow : ∀ m : ℕ, (DihedralGroup.r (1 : ZMod 0)) ^ m = DihedralGroup.r (m : ZMod 0) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ, ih, DihedralGroup.r_mul_r]
        push_cast
        rfl
    rw [hpow j, hpow k, DihedralGroup.inv_r, DihedralGroup.r_mul_r] at h1
    have h1' : DihedralGroup.r (-(j : ZMod 0) + (k : ZMod 0)) = DihedralGroup.r 0 := h1
    have heq : -(j : ℤ) + (k : ℤ) = 0 := by
      exact DihedralGroup.r.inj h1'
    omega
  refine ⟨hcosets, ?_⟩
  have hinj : Function.Injective (fun j : ℕ => ((ab ^ j : FreeGroup (Fin 2)) : FreeGroup (Fin 2) ⧸ α.range)) := by
    intro j k heq
    by_contra hjk
    have hmem : (ab ^ j)⁻¹ * ab ^ k ∈ α.range :=
      QuotientGroup.eq.mp heq
    exact hcosets j k hjk hmem
  have hinf : Infinite (FreeGroup (Fin 2) ⧸ α.range) := Infinite.of_injective _ hinj
  rw [Subgroup.index]
  exact Nat.card_eq_zero_of_infinite

end OMA.S_mo_168559

theorem OMA.solution : type_of% @OMA.S_mo_168559.main := OMA.S_mo_168559.w_main
