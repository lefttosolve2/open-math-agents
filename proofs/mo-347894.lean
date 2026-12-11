import OMAStatements.S_mo_347894
import Mathlib.Tactic

namespace OMA.P_mo_347894

open OMA.S_mo_347894 MeasureTheory ProbabilityTheory

lemma main_proof : type_of% @OMA.S_mo_347894.main := by
  intro E H _ _ _ _ base p _ _ W _ _ _ _ κ _ _
  dsimp only
  set μ : Measure E := base.withDensity p
  have hadm : admissible μ = {0} := by
    ext g
    simp only [admissible, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnn, _, hint0⟩
      have hint : Integrable g μ := (Lp.memLp g).integrable one_le_two
      have hae : g =ᵐ[μ] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint0
      exact (Lp.ext_iff).mpr (hae.trans (Lp.coeFn_zero ℝ 2 μ).symm)
    · rintro rfl
      refine ⟨?_, ⟨0, ?_⟩, ?_⟩
      · filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
        rw [hx]; simp
      · filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
        rw [hx]; simp
      · rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 μ)]
        simp
  refine ⟨hadm, ?_⟩
  intro w
  have : IsEmpty {g : Lp ℝ 2 μ // g ∈ admissible μ \ {0}} := by
    rw [hadm, Set.sdiff_self]
    exact ⟨fun x => x.2⟩
  exact iInf_of_empty _

end OMA.P_mo_347894

theorem OMA.solution : type_of% @OMA.S_mo_347894.main :=
  OMA.P_mo_347894.main_proof
