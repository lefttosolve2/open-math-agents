import OMAStatements.S_mo_467391

namespace OMA.P_mo_467391

open OMA.S_mo_467391 MeasureTheory Filter Topology

theorem solution :
    let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
    (∀ ξ : ℝ, (∫ x : ℝ, (f x : ℂ) * Complex.exp (-(ξ * x) * Complex.I)) = 0) ∧
    ¬ Continuous f := by
  dsimp only
  constructor
  · intro ξ
    have hae : (fun x : ℝ => ((if x = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) *
        Complex.exp (-(ξ * x) * Complex.I)) =ᵐ[volume] fun _ => (0 : ℂ) := by
      have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      have hx0 : x ≠ 0 := hx
      simp [hx0]
    rw [integral_congr_ae hae, integral_zero]
  · intro hcont
    have h0 := hcont.continuousAt (x := (0 : ℝ))
    have htend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp := h0.tendsto.comp htend
    have hval : (fun n : ℕ => if (1 : ℝ) / ((n : ℝ) + 1) = 0 then (1 : ℝ) else 0) = fun _ => 0 := by
      ext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact if_neg hpos.ne'
    simp only [Function.comp_def, hval, if_true] at hcomp
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hcomp
    norm_num at h01

end OMA.P_mo_467391

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := OMA.P_mo_467391.solution
