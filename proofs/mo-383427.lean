import OMAStatements.S_mo_383427

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  let u : ℝ → ℝ → ℝ := fun s y => Real.exp (-s) * f ((1 + y) * Real.exp (-s) - 1)
  let z : ℝ := (1 + x) * Real.exp (-t) - 1
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    simpa using h1.exp
  have harg_t : HasDerivAt (fun s : ℝ => (1 + x) * Real.exp (-s) - 1)
      ((1 + x) * (-Real.exp (-t))) t :=
    (hexp.const_mul (1 + x)).sub_const 1
  have hft : HasDerivAt (fun s : ℝ => f ((1 + x) * Real.exp (-s) - 1))
      (f' z * ((1 + x) * (-Real.exp (-t)))) t :=
    (hf z).comp t harg_t
  have hut : HasDerivAt (fun s : ℝ => u s x)
      ((-Real.exp (-t)) * f z + Real.exp (-t) * (f' z * ((1 + x) * (-Real.exp (-t))))) t :=
    hexp.mul hft
  have harg_x : HasDerivAt (fun y : ℝ => (1 + y) * Real.exp (-t) - 1) (Real.exp (-t)) x := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    simpa using (h1.mul_const (Real.exp (-t))).sub_const 1
  have hfx : HasDerivAt (fun y : ℝ => f ((1 + y) * Real.exp (-t) - 1))
      (f' z * Real.exp (-t)) x :=
    (hf z).comp x harg_x
  have hux1 : HasDerivAt (fun y : ℝ => u t y) (Real.exp (-t) * (f' z * Real.exp (-t))) x :=
    hfx.const_mul (Real.exp (-t))
  have h1y : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hux : HasDerivAt (fun y : ℝ => (1 + y) * u t y)
      (1 * u t x + (1 + x) * (Real.exp (-t) * (f' z * Real.exp (-t)))) x :=
    h1y.mul hux1
  refine ⟨_, _, hut, hux, ?_⟩
  dsimp only [u, z]
  ring
