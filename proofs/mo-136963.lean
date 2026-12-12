import OMAStatements.S_mo_136963
open MeasureTheory Set OMA.S_mo_136963

theorem OMA.solution : type_of% @OMA.S_mo_136963.main := by
  intro V _ _ μ _ T C Test u U f A u₀ scalar hu hf meas bound init cont weak
  have ha : MemLp A 2 μ := (hu.norm.const_mul C).mono' meas bound
  let g := f - A
  have hg : MemLp g 2 μ := hf.sub ha
  have ig := hg.integrable (by norm_num)
  refine ⟨g, hg, sub_add_cancel _ _, ?_⟩
  intro t ht
  ext v
  have iv : Integrable (fun s => g s v) μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp ig
  have eq := scalar _ _ (cont v) iv (weak v) t ht
  rw [init] at eq
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.integral_apply
    (ig.restrict (s := Ioc 0 t))]
  exact eq
