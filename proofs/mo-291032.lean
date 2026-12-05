import OMAStatements.S_mo_291032

namespace OMA.P_mo_291032

open OMA.S_mo_291032 MeasureTheory Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_291032.main := by
  intro X _ μ H _ _ _ _ _ _ F
  let S : Submodule ℂ (Lp H 2 μ) :=
    { carrier := {f : Lp H 2 μ | ∀ᵐ x ∂μ, F.P x (f x) = f x}
      add_mem' := by
        intro f g hf hg
        have hadd := Lp.coeFn_add f g
        filter_upwards [hf, hg, hadd] with x hfx hgx hfg
        rw [hfg, Pi.add_apply, map_add, hfx, hgx]
      zero_mem' := by
        have hzero := Lp.coeFn_zero H 2 μ
        filter_upwards [hzero] with x hx
        rw [hx, Pi.zero_apply, map_zero]
      smul_mem' := by
        intro c f hf
        have hsmul := Lp.coeFn_smul c f
        filter_upwards [hf, hsmul] with x hfx hcf
        rw [hcf, Pi.smul_apply, map_smul, hfx] }
  refine ⟨S, ?_, fun f => Iff.rfl, fun f g => ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro u f hu hlim
    -- Extract a subsequence converging a.e. to f
    have hinm : TendstoInMeasure μ (fun n => (u n : X → H)) atTop (f : X → H) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
        (fun n => Lp.aestronglyMeasurable (u n)) (Lp.aestronglyMeasurable f)
        (by
          have hnorm : Tendsto (fun n => ‖u n - f‖) atTop (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp hlim
          have heq : ∀ n, eLpNorm ((u n : X → H) - (f : X → H)) 2 μ =
              ENNReal.ofReal ‖u n - f‖ := fun n => by
            have h1 : (u n : X → H) - (f : X → H) =ᵐ[μ] ((u n - f : Lp H 2 μ) : X → H) :=
              (Lp.coeFn_sub (u n) f).symm
            rw [eLpNorm_congr_ae h1, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          simp_rw [heq]
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp hnorm)
    obtain ⟨ns, hns_mono, hae⟩ := hinm.exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, F.P x ((u (ns k) : X → H) x) = (u (ns k) : X → H) x :=
      ae_all_iff.mpr fun k => hu (ns k)
    filter_upwards [hae, hall] with x hxlim hfix
    have hP_lim : Tendsto (fun k => F.P x ((u (ns k) : X → H) x)) atTop (𝓝 (F.P x (f x))) :=
      (F.P x).continuous.continuousAt.tendsto.comp hxlim
    have hP_eq : (fun k => F.P x ((u (ns k) : X → H) x)) = fun k => (u (ns k) : X → H) x :=
      funext hfix
    rw [hP_eq] at hP_lim
    exact tendsto_nhds_unique hP_lim hxlim
  · exact L2.inner_def (f : Lp H 2 μ) (g : Lp H 2 μ)

end OMA.P_mo_291032

theorem OMA.solution : type_of% @OMA.S_mo_291032.main :=
  OMA.P_mo_291032.solution
