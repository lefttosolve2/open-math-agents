import OMAStatements.S_mo_395085
import Mathlib

namespace Aux395085

lemma cutoff_one (a z : ℝ) (σ : Equiv.Perm (Fin (0 + 1))) :
    OMA.S_mo_395085.cutoff a z σ 0 1 = ∫ t in a..z, 1 / t := by
  unfold OMA.S_mo_395085.cutoff
  show (∫ t in a..z, (List.ofFn (fun k : Fin (0 + 1) =>
    OMA.S_mo_395085.kernel ((Fin.cons t Fin.elim0 : Fin (0 + 1) → ℝ) (σ k)))).prod 0 1) = _
  apply intervalIntegral.integral_congr
  intro t _
  have hσ : σ 0 = 0 := @Subsingleton.elim (Fin 1) inferInstance (σ 0) 0
  simp [OMA.S_mo_395085.kernel, hσ]

end Aux395085

theorem OMA.solution : type_of% @OMA.S_mo_395085.main := by
  intro z hz0 hz1
  rintro ⟨S, M, hM, _⟩
  have h1 := hM 0 1 0 1
  have h3 : Filter.Tendsto (fun a : ℝ => Real.log (z / a)) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := by
    have h4 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hz0
    have h5 : Filter.Tendsto (fun a : ℝ => z / a) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa [div_eq_mul_inv] using h4
    exact Real.tendsto_log_atTop.comp h5
  have h2 : Filter.Tendsto (fun a => OMA.S_mo_395085.cutoff a z
      (1 : Equiv.Perm (Fin (0 + 1))) 0 1) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    apply h3.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [Aux395085.cutoff_one, integral_one_div_of_pos ha hz0]
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1
