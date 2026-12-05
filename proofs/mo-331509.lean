import OMAStatements.S_mo_331509
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331509.main := by
  intro Ω _ μ _ Y _ f g hg
  constructor
  · intro hbest
    obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' ℝ (Submodule.Quotient.mk (p := Y) (f - g))
    have hn : ‖f - g‖ ≤ ‖(Submodule.Quotient.mk (p := Y) (f - g))‖ := by
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (p := Y) (f - g)) hε
      have hmem : m - (f - g) ∈ Y := (Submodule.Quotient.eq Y).mp hm
      have h2 := hbest (g - (m - (f - g))) (Y.sub_mem hg hmem)
      have h3 : f - (g - (m - (f - g))) = m := by abel
      rw [h3] at h2
      linarith
    refine ⟨φ.comp Y.mkQL, ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
      rw [one_mul]
      calc ‖φ (Y.mkQL x)‖ ≤ ‖φ‖ * ‖Y.mkQL x‖ := φ.le_opNorm _
        _ ≤ 1 * ‖x‖ := mul_le_mul hφ (Submodule.Quotient.norm_mk_le Y x) (norm_nonneg _) zero_le_one
        _ = ‖x‖ := one_mul _
    · intro h hh
      have h0 : Y.mkQL h = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr hh
      simp [h0]
    · have h4 : (φ.comp Y.mkQL) (f - g) = φ (Submodule.Quotient.mk (p := Y) (f - g)) := rfl
      rw [h4, hφx]
      exact le_antisymm (by simpa using Submodule.Quotient.norm_mk_le Y (f - g)) (by simpa using hn)
  · rintro ⟨ℓ, hℓ, hY, hx⟩ h hh
    have h1 : ℓ (f - h) = ‖f - g‖ := by
      have h5 : f - h = (f - g) + (g - h) := by abel
      rw [h5, map_add, hx, hY _ (Y.sub_mem hg hh), add_zero]
    calc ‖f - g‖ = ℓ (f - h) := h1.symm
      _ ≤ ‖ℓ (f - h)‖ := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖f - h‖ := ℓ.le_opNorm _
      _ ≤ 1 * ‖f - h‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
      _ = ‖f - h‖ := one_mul _
