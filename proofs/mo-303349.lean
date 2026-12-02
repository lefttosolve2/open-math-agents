import OMAStatements.S_mo_303349

open OMA.S_mo_303349 Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_303349.main := by
  let f (p : Cusp) := p.val.2 / p.val.1
  let q (z : ℂ) : Cusp := ⟨param z,z,rfl⟩
  have hf (z : ℂ) : f (q z) = z := by
    by_cases hz : z = 0
    · simp [hz, f, q, param]
    · dsimp [f,q,param]
      field_simp
  have hparam : Continuous param := by unfold param; fun_prop
  have hnon (p : Cusp) (hp : p ≠ origin) : p.val.1 ≠ 0 := by
    obtain ⟨z,hz⟩ := p.property
    intro he
    have hh : z^2 = 0 := by simpa [param] using (congrArg Prod.fst hz).trans he
    have hz₀ : z = 0 := by simpa using hh
    apply hp
    apply Subtype.ext
    simpa [param,hz₀,origin] using hz.symm
  refine ⟨f, continuous_iff_continuousAt.mpr ?_, ?_, ?_⟩
  · intro p
    by_cases h : p = origin
    · subst p
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      refine ⟨ε^2, sq_pos_of_pos hε, ?_⟩
      intro p hp
      obtain ⟨z,hz⟩ := p.property
      have he : p = q z := Subtype.ext hz.symm
      subst p
      rw [hf]
      have hnorm : ‖z‖^2 < ε^2 := by
        change dist (param z) (0,0) < ε^2 at hp
        simpa [param, norm_pow] using (lt_of_le_of_lt (le_max_left _ _) hp : dist (z^2) 0 < ε^2)
      change dist z (0/0) < ε
      simp only [zero_div, dist_zero_right]
      nlinarith [norm_nonneg z]
    · exact ((continuous_snd.comp continuous_subtype_val).continuousAt.div
        (continuous_fst.comp continuous_subtype_val).continuousAt (hnon _ h))
  · intro p hp
    refine ⟨{v : ℂ × ℂ | v.1 ≠ 0}, fun v => v.2/v.1, ?_, hnon _ hp, ?_, fun _ _ => rfl⟩
    · exact isOpen_ne_fun continuous_fst continuous_const
    · intro x hx
      simp only [div_eq_mul_inv]
      exact (differentiableWithinAt_snd.mul (differentiableWithinAt_fst.inv hx))
  · rintro ⟨U,F,hU,h₀,hF,hagree⟩
    have hcomp : (fun z => F (param z)) =ᶠ[𝓝 (0:ℂ)] id := by
      have hp₀ : param 0 ∈ U := by simpa [param,origin] using h₀
      filter_upwards [hparam.continuousAt (hU.mem_nhds hp₀)] with z hz
      exact (hagree (q z) hz).trans (hf z)
    have hpder : HasDerivAt param (0 : ℂ × ℂ) 0 := by
      change HasDerivAt (fun z : ℂ => (z^2,z^3)) (0,0) 0
      simpa using ((hasDerivAt_id (0:ℂ)).fun_pow 2).prodMk ((hasDerivAt_id (0:ℂ)).fun_pow 3)
    have hF₀ := (hF _ h₀).differentiableAt (hU.mem_nhds h₀)
    have hFoo : DifferentiableAt ℂ F (param 0) := by simpa [param,origin] using hF₀
    have hzero := hFoo.hasFDerivAt.comp_hasDerivAt 0 hpder
    have hh : HasDerivAt (fun z => F (param z)) 0 0 := by simpa [Function.comp_def] using hzero
    have hind := (hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq hcomp
    exact zero_ne_one (hh.unique hind)
