import OMAStatements.S_mo_249832

open MeasureTheory Filter

 theorem OMA.solution : type_of% @OMA.S_mo_249832.main := by
  intro Ω _ μ _ X θ M hX hbound hlim
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => |X n ω - θ|) (f := fun _ => (0:ℝ)) (fun _ => M)
    (fun n => by
      have hm := (hX n).sub (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => θ) μ)
      simpa [Real.norm_eq_abs, Pi.sub_apply] using hm.norm)
    (integrable_const M)
    (fun n => (hbound n).mono (fun ω hw => by simpa using hw))
    (hlim.mono (fun ω hw => by
      have hd : Tendsto (fun n => X n ω - θ) atTop (nhds (0:ℝ)) := by simpa using hw.sub_const θ
      have ht := (continuous_abs.tendsto (0:ℝ)).comp hd
      simpa [Function.comp_def] using ht))
  simpa using h