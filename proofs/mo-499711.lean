import OMAStatements.S_mo_499711

-- Problem: mo-499711 (statement written in this run, statements/mo-499711.lean)
-- Credit: @julianibarz

open MeasureTheory Set
open scoped RealInnerProductSpace Gradient

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499711.main) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 0)
  have hz (x : E) : x = 0 := PiLp.ext fun i => Fin.elim0 i
  have huniv : (univ : Set E) = {0} := by
    ext x
    simp [hz x]
  have hcompact : IsCompact (univ : Set E) := by
    rw [huniv]
    exact isCompact_singleton
  have hbounded : Bornology.IsBounded (univ : Set E) := hcompact.isBounded
  have htest : OMA.S_mo_499711.Test (univ : Set E) (fun _ => 1) :=
    ⟨contDiff_const, hcompact.of_isClosed_subset isClosed_closure (subset_univ _), subset_univ _⟩
  obtain ⟨u, G, _, hw, _⟩ :=
    h E volume univ isOpen_univ hbounded (fun _ => 1) (memLp_top_const 1)
  have heq := hw (fun _ => 1) htest
  have hpos : 0 < (volume : Measure E) univ :=
    isOpen_univ.measure_pos volume univ_nonempty
  have hfin : (volume : Measure E) univ < ⊤ := hcompact.measure_lt_top
  have hr : 0 < (volume : Measure E).real univ := ENNReal.toReal_pos hpos.ne' hfin.ne
  simp [gradient_fun_const] at heq
  exact hr.ne' heq.symm
