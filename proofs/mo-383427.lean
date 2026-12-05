import OMAStatements.S_mo_383427

namespace OMA.P_mo_383427

/-- Verifies the classical characteristic solution `u(s, y) = e^{-s} f((1 + y) e^{-s} - 1)`
of the transport equation `∂ₜ u + ∂ₓ((1 + x) u) = 0` directly via `HasDerivAt` chain
and product rules. -/
theorem solution_main : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  let g : ℝ → ℝ := fun s => (1 + x) * Real.exp (-s) - 1
  let h : ℝ → ℝ := fun y => (1 + y) * Real.exp (-t) - 1
  let z : ℝ := (1 + x) * Real.exp (-t) - 1
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using hneg.exp
  have hg : HasDerivAt g (-(1 + x) * Real.exp (-t)) t :=
    ((hexp.const_mul (1 + x)).sub_const (1 : ℝ)).congr_deriv (by ring)
  have hf_g : HasDerivAt (fun s => f (g s)) (f' z * (-(1 + x) * Real.exp (-t))) t :=
    (hf (g t)).comp t hg
  have hut : HasDerivAt (fun s => Real.exp (-s) * f (g s))
      ((-Real.exp (-t)) * f z + Real.exp (-t) * (f' z * (-(1 + x) * Real.exp (-t)))) t :=
    hexp.mul hf_g
  have h1y : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
    ((hasDerivAt_id x).const_add (1 : ℝ)).congr_deriv (by ring)
  have hh : HasDerivAt h (Real.exp (-t)) x :=
    ((h1y.mul_const (Real.exp (-t))).sub_const (1 : ℝ)).congr_deriv (by ring)
  have hf_h : HasDerivAt (fun y => f (h y)) (f' z * Real.exp (-t)) x :=
    (hf (h x)).comp x hh
  have hux : HasDerivAt (fun y => (1 + y) * (Real.exp (-t) * f (h y)))
      (1 * (Real.exp (-t) * f z) + (1 + x) * (Real.exp (-t) * (f' z * Real.exp (-t)))) x :=
    h1y.mul (hf_h.const_mul (Real.exp (-t)))
  refine ⟨(-Real.exp (-t)) * f z + Real.exp (-t) * (f' z * (-(1 + x) * Real.exp (-t))),
    1 * (Real.exp (-t) * f z) + (1 + x) * (Real.exp (-t) * (f' z * Real.exp (-t))),
    hut, hux, ?_⟩
  ring

end OMA.P_mo_383427

theorem OMA.solution : type_of% @OMA.S_mo_383427.main :=
  OMA.P_mo_383427.solution_main
