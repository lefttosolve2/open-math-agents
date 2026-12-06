import OMAStatements.S_mo_45115

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_45115.main := by
  intro k hk d hd
  refine ⟨fun q _ ε _ μ => MeasureTheory.measure_mono Set.inter_subset_right, ?_⟩
  let i0 : Fin k := ⟨0, hk⟩
  let p : MvPolynomial (Fin k × Fin 2) ℝ := X (i0, 0) ^ 2 + X (i0, 1) ^ 2 - 1
  have key : ∀ ε : ℝ, 0 < ε →
      Metric.thickening ε {x : OMA.S_mo_45115.Ambient k | MvPolynomial.eval (fun j => x j) p = 0}
        ∩ OMA.S_mo_45115.torus k = OMA.S_mo_45115.torus k := by
    intro ε hε
    apply Set.inter_eq_right.mpr
    intro x hx
    apply Metric.self_subset_thickening hε
    have := hx i0
    simp only [Set.mem_setOf_eq, p, map_sub, map_add, map_pow, eval_X, map_one]
    linarith
  refine ⟨p, ?_, ?_, fun ε hε => ⟨key ε hε, fun μ => by rw [key ε hε]⟩⟩
  · intro h
    have := congrArg (MvPolynomial.eval (fun _ => (0:ℝ))) h
    simp [p] at this
  · have h1 : p.totalDegree ≤ 2 := by
      refine (totalDegree_sub _ _).trans ?_
      refine max_le ?_ (by simp)
      refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
        exact (totalDegree_pow _ _).trans (by simp)
    omega
