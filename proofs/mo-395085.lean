import OMAStatements.S_mo_395085

open Filter MeasureTheory OMA.S_mo_395085
open scoped Topology

namespace OMA.P_mo_395085

private lemma cutoff_one_zero_one (a z : ℝ) (ha : 0 < a) (hz : 0 < z) :
    cutoff a z (1 : Equiv.Perm (Fin 1)) 0 1 = Real.log z - Real.log a := by
  have hker : ∀ t : ℝ, kernel t 0 1 = 1 / t := fun t => by simp [kernel]
  have h1 : cutoff a z (1 : Equiv.Perm (Fin 1)) 0 1 = ∫ t : ℝ in a..z, 1 / t := by
    simp only [cutoff, simplex, List.ofFn_succ, List.ofFn_zero, List.prod_singleton,
      Equiv.Perm.one_apply, Fin.cons_zero, hker]
  rw [h1, integral_one_div_of_pos ha hz, Real.log_div hz.ne' ha.ne']

private theorem proof_main : ∀ z : ℝ, 0 < z → z < 1 → ¬ ∃ S, HasOrdinarySum z S := by
  rintro z hz _ ⟨S, M, hM, _⟩
  have hlim : Tendsto (fun a => cutoff a z (1 : Equiv.Perm (Fin 1)) 0 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (M 0 1 0 1)) := hM 0 1 0 1
  have heq : (fun a => cutoff a z (1 : Equiv.Perm (Fin 1)) 0 1) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun a => Real.log z - Real.log a) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun a ha =>
      cutoff_one_zero_one a z ha hz
  have hsub : Tendsto (fun a => Real.log z - Real.log a)
      (𝓝[>] (0 : ℝ)) (𝓝 (M 0 1 0 1)) := hlim.congr' heq
  have hlog : Tendsto Real.log (𝓝[>] (0 : ℝ)) (𝓝 (Real.log z - M 0 1 0 1)) := by
    simpa [sub_sub_cancel] using (tendsto_const_nhds (x := Real.log z)).sub hsub
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ hlog

end OMA.P_mo_395085

theorem OMA.solution : type_of% @OMA.S_mo_395085.main :=
  OMA.P_mo_395085.proof_main
