import OMAStatements.S_mo_279514

theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_279514.F
    ring
  · unfold OMA.S_mo_279514.F
    constructor <;> intro h <;> linear_combination h
  · have hfn : (fun v : ℂ => OMA.S_mo_279514.F a v y 0) = fun v : ℂ => 2 * v - 3 * y - 1 := by
      ext v; unfold OMA.S_mo_279514.F; ring
    rw [hfn]
    have hd : HasDerivAt (fun v : ℂ => 2 * v - 3 * y - 1) 2 x := by
      have h1 : HasDerivAt (fun v : ℂ => (2 : ℂ) * v) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℂ)
      have h2 := (h1.sub_const (3 * y)).sub_const (1 : ℂ)
      exact h2
    exact hd.deriv
