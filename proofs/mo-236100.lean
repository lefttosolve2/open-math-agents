import OMAStatements.S_mo_236100

open OMA.S_mo_236100
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236100.main) := by
  intro h
  have hρ : ContDiffOn ℝ ∞ (fun _ : ℝ => (2 : ℝ)) (Set.Ioi 0) :=
    contDiffOn_const
  have hpos : ∀ s > 0, 0 < (fun _ : ℝ => (2 : ℝ)) s := by
    intro s _
    norm_num
  have hderiv : ∀ s > 0, HasDerivAt (fun t : ℝ => t + 1)
      ((fun _ : ℝ => (2 : ℝ)) s / 2) s := by
    intro s _
    simpa using (hasDerivAt_id s).add_const (1 : ℝ)
  obtain ⟨e⟩ := h (fun _ : ℝ => (2 : ℝ)) (fun s : ℝ => s + 1) hρ hpos hderiv
  have : Nontrivial invAlg := nontrivial_of_ne 0 1 fun h =>
    zero_ne_one (congrArg (fun f : invAlg => f.1 1) h)
  let q := e.symm (Classical.arbitrary (PrimeSpectrum invAlg))
  refine Quotient.inductionOn q (fun z => ?_)
  have hz : (z.val : ℂ) ≠ 0 := z.val.ne_zero
  have hnorm : 0 < Complex.normSq (z.val : ℂ) := Complex.normSq_pos.mpr hz
  have hzero : Complex.normSq (z.val : ℂ) + 1 = 0 := z.property
  linarith
