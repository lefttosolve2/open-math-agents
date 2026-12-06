import OMAStatements.S_mo_395137

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u hterm hbound hcont_t hcont_xx hconc hpde
  let f : ℝ → ℝ := fun t => deriv (fun x => deriv (fun y => u t y) x) 0
  let g : ℝ → ℝ := fun t => deriv (fun s => u s 0) t

  have h0mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num

  have hderiv_const : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (fun y : ℝ => u 1 y) x = 0 := by
    intro x hx
    have h_eventually : (fun y : ℝ => u 1 y) =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      have hx_nhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
      filter_upwards [hx_nhds] with y hy
      exact hterm y hy
    calc
      deriv (fun y : ℝ => u 1 y) x = deriv (fun _ : ℝ => (0 : ℝ)) x :=
        h_eventually.deriv_eq
      _ = 0 := by simp

  have hderiv_const_event :
      (fun x : ℝ => deriv (fun y : ℝ => u 1 y) x) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ : ℝ => (0 : ℝ)) := by
    have hx_nhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0mem
    filter_upwards [hx_nhds] with x hx
    exact hderiv_const x hx

  have hf1 : f 1 = 0 := by
    dsimp [f]
    calc
      deriv (fun x : ℝ => deriv (fun y : ℝ => u 1 y) x) 0
          = deriv (fun _ : ℝ => (0 : ℝ)) 0 := hderiv_const_event.deriv_eq
      _ = 0 := by simp

  have hconc0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < - f t := by
    intro t ht
    have hx : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have hc := hconc t ht 0 hx
    simpa [f] using hc

  have hpde0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 2 * g t = Real.log (- f t) := by
    intro t ht
    have hx : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have hp := hpde t ht 0 hx
    simpa [g, f] using hp

  have hf_cont : Continuous f := by
    simpa [f] using hcont_xx
  have hg_cont : Continuous g := by
    simpa [g] using hcont_t

  haveI : NeBot (𝓝[Set.Iio (1 : ℝ)] 1) := by
    infer_instance

  have hf_tendsto : Tendsto f (𝓝[Set.Iio (1 : ℝ)] 1) (𝓝 (f 1)) :=
    (hf_cont.tendsto 1).mono_left nhdsWithin_le_nhds

  have hg_tendsto : Tendsto g (𝓝[Set.Iio (1 : ℝ)] 1) (𝓝 (g 1)) :=
    (hg_cont.tendsto 1).mono_left nhdsWithin_le_nhds

  have ht_pos_event : ∀ᶠ t in 𝓝[Set.Iio (1 : ℝ)] 1, (0 : ℝ) < t := by
    have hU : ∀ᶠ t in 𝓝 (1 : ℝ), (0 : ℝ) < t := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
      exact ht
    exact hU.filter_mono nhdsWithin_le_nhds

  have h_ev : (fun t => - f t) =ᶠ[𝓝[Set.Iio (1 : ℝ)] 1]
      (fun t => Real.exp (2 * g t)) := by
    have hself : Set.Iio (1 : ℝ) ∈ 𝓝[Set.Iio (1 : ℝ)] 1 := self_mem_nhdsWithin
    filter_upwards [hself, ht_pos_event] with t ht_lt ht_pos
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt⟩
    have hlog : Real.log (- f t) = 2 * g t := (hpde0 t ht).symm
    have hpos : 0 < - f t := hconc0 t ht
    calc
      - f t = Real.exp (Real.log (- f t)) := by rw [Real.exp_log hpos]
      _ = Real.exp (2 * g t) := by rw [hlog]

  have hneg_tendsto : Tendsto (fun t => - f t) (𝓝[Set.Iio (1 : ℝ)] 1) (𝓝 0) := by
    have h := hf_tendsto.neg
    simpa [hf1] using h

  have h2g : Tendsto (fun t => (2 : ℝ) * g t)
      (𝓝[Set.Iio (1 : ℝ)] 1) (𝓝 ((2 : ℝ) * g 1)) := by
    have hconst : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[Set.Iio (1 : ℝ)] 1) (𝓝 (2 : ℝ)) :=
      tendsto_const_nhds
    exact hconst.mul hg_tendsto

  have hexp_tendsto : Tendsto (fun t => Real.exp ((2 : ℝ) * g t))
      (𝓝[Set.Iio (1 : ℝ)] 1) (𝓝 (Real.exp ((2 : ℝ) * g 1))) := by
    exact (Real.continuous_exp.tendsto ((2 : ℝ) * g 1)).comp h2g

  have h_rhs_tendsto : Tendsto (fun t => - f t)
      (𝓝[Set.Iio (1 : ℝ)] 1) (𝓝 (Real.exp ((2 : ℝ) * g 1))) := by
    first
      | exact Tendsto.congr' h_ev.symm hexp_tendsto
      | exact Tendsto.congr' hexp_tendsto h_ev.symm

  have hlim : (0 : ℝ) = Real.exp ((2 : ℝ) * g 1) :=
    tendsto_nhds_unique hneg_tendsto h_rhs_tendsto
  have hpos : 0 < Real.exp ((2 : ℝ) * g 1) := Real.exp_pos _
  linarith
