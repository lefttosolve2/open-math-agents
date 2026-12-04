import OMAStatements.S_mo_331509
import Mathlib

/-!
Abstract argument valid in any real normed space. If `g` is a best approximation, the class of
`f - g` in the quotient by `Y` has norm `‖f - g‖`; a norming functional of the quotient given by
Hahn-Banach, composed with the quotient map, works. Conversely such a functional bounds
`‖f - g‖ = ℓ (f - h) ≤ ‖f - h‖`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331509.main := by
  intro Ω _ μ _ Y _ f g hg
  constructor
  · intro hbest
    set u := f - g with hu
    have hq : ‖(Submodule.Quotient.mk u : _ ⧸ Y)‖ = ‖u‖ := by
      refine le_antisymm (Submodule.Quotient.norm_mk_le Y u) ?_
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨m, hm, hm'⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk u : _ ⧸ Y) hε
      have hmem : u - m ∈ Y := by
        rw [Submodule.Quotient.eq] at hm
        have := Y.neg_mem hm
        simpa using this
      have h1 := hbest (g + (u - m)) (Y.add_mem hg hmem)
      have h2 : f - (g + (u - m)) = m := by rw [hu]; abel
      rw [h2] at h1
      linarith
    obtain ⟨φ, hφ, hφu⟩ := exists_dual_vector'' ℝ (Submodule.Quotient.mk u : _ ⧸ Y)
    have hb : ∀ x, ‖(φ.toLinearMap.comp Y.mkQ) x‖ ≤ 1 * ‖x‖ := by
      intro x
      calc ‖(φ.toLinearMap.comp Y.mkQ) x‖ = ‖φ (Submodule.Quotient.mk x)‖ := rfl
        _ ≤ ‖φ‖ * ‖(Submodule.Quotient.mk x : _ ⧸ Y)‖ := φ.le_opNorm _
        _ ≤ 1 * ‖x‖ := mul_le_mul hφ (Submodule.Quotient.norm_mk_le Y x) (norm_nonneg _)
            zero_le_one
    refine ⟨(φ.toLinearMap.comp Y.mkQ).mkContinuous 1 hb,
      LinearMap.mkContinuous_norm_le _ zero_le_one hb, ?_, ?_⟩
    · intro h hh
      change φ (Submodule.Quotient.mk h) = 0
      rw [(Submodule.Quotient.mk_eq_zero Y).2 hh, map_zero]
    · change φ (Submodule.Quotient.mk u) = ‖u‖
      rw [hφu, hq]
      rfl
  · rintro ⟨ℓ, hℓ, hY, hfg⟩ h hh
    have e : ℓ (f - g) = ℓ (f - h) := by
      have : f - g = (f - h) + (h - g) := by abel
      rw [this, map_add, hY _ (Y.sub_mem hh hg), add_zero]
    calc ‖f - g‖ = ℓ (f - h) := by rw [← hfg, e]
      _ ≤ |ℓ (f - h)| := le_abs_self _
      _ = ‖ℓ (f - h)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖f - h‖ := ℓ.le_opNorm _
      _ ≤ 1 * ‖f - h‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
      _ = ‖f - h‖ := one_mul _
