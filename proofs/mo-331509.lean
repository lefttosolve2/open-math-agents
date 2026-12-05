import OMAStatements.S_mo_331509
open MeasureTheory
open OMA.S_mo_331509
namespace OMAAux_S_mo_331509

theorem main_aux :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ],
      ∀ (Y : Submodule ℝ (Lp ℝ 1 μ)) [FiniteDimensional ℝ Y],
      ∀ (f g : Lp ℝ 1 μ), g ∈ Y →
        ((∀ h ∈ Y, ‖f - g‖ ≤ ‖f - h‖) ↔
          ∃ ℓ : Lp ℝ 1 μ →L[ℝ] ℝ,
            ‖ℓ‖ ≤ 1 ∧ (∀ h ∈ Y, ℓ h = 0) ∧ ℓ (f - g) = ‖f - g‖)  := by
  intro Ω _ μ _ Y _ f g hg
  constructor
  · intro best
    haveI : IsClosed (Y : Set (MeasureTheory.Lp ℝ 1 μ)) := Y.closed_of_finiteDimensional
    have nq : ‖(Y.mkQ (f - g))‖ = ‖f - g‖ := by
      refine le_antisymm (Submodule.Quotient.norm_mk_le Y (f - g)) ?_
      refine le_of_forall_pos_le_add fun ε ε0 => ?_
      obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt (Y.mkQ (f - g)) ε0
      have : m - (f - g) ∈ Y := (Submodule.Quotient.eq Y).mp hm
      have h1 := best (g - (m - (f - g))) (Y.sub_mem hg this)
      have e : f - (g - (m - (f - g))) = m := by abel
      rw [e] at h1
      linarith
    obtain ⟨ℓ, hℓ, val⟩ := exists_dual_vector'' ℝ (Y.mkQ (f - g))
    refine ⟨ℓ.comp (Submodule.mkQL Y), ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul]
      refine (ℓ.le_opNorm _).trans ?_
      have h1 : ‖(Submodule.mkQL Y) z‖ ≤ ‖z‖ := Submodule.Quotient.norm_mk_le Y z
      calc ‖ℓ‖ * ‖(Submodule.mkQL Y) z‖ ≤ 1 * ‖z‖ := mul_le_mul hℓ h1 (norm_nonneg _) zero_le_one
        _ = ‖z‖ := one_mul _
    · intro h hh
      have : (Submodule.mkQL Y) h = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr hh
      rw [ContinuousLinearMap.comp_apply, this, map_zero]
    · show ℓ (Y.mkQ (f - g)) = ‖f - g‖
      rw [val]
      exact nq
  · rintro ⟨ℓ, hℓ, van, val⟩ h hh
    have e : f - g = (f - h) + (h - g) := by abel
    have : ℓ (f - g) = ℓ (f - h) := by
      rw [e, map_add, van _ (Y.sub_mem hh hg), add_zero]
    rw [← val, this]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (ℓ.le_opNorm _).trans ?_
    calc ‖ℓ‖ * ‖f - h‖ ≤ 1 * ‖f - h‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
      _ = ‖f - h‖ := one_mul _
end OMAAux_S_mo_331509

theorem OMA.solution : type_of% @OMA.S_mo_331509.main := by exact @OMAAux_S_mo_331509.main_aux
