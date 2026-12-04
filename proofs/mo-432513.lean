import OMAStatements.S_mo_432513

open MeasureTheory ProbabilityTheory
namespace D7Survival

theorem whole : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hind hmeas hlaw times b
  classical
  let A : Set (ℕ → ℝ) := {x | ∀ t ∈ times, b t < x t}
  have hA : MeasurableSet A := by
    have he : A = ⋂ t ∈ times, {x : ℕ → ℝ | b t < x t} := by
      ext x
      simp [A]
    rw [he]
    exact times.measurableSet_biInter (fun t _ =>
      measurableSet_lt measurable_const (measurable_pi_apply t))
  have hevent : {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (M + 1) => X i ω t))} = ⋂ i : Fin (M + 1), X i ⁻¹' A := by
    ext ω
    constructor
    · intro h
      apply Set.mem_iInter.mpr
      intro i
      change ∀ t ∈ times, b t < X i ω t
      intro t ht
      exact ((Finset.lt_inf'_iff Finset.univ_nonempty).mp (h t ht)) i (Finset.mem_univ i)
    · intro h t ht
      apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      intro i _
      have hi := Set.mem_iInter.mp h i
      exact hi t ht
  have hi (i : Fin (M + 1)) : μ (X i ⁻¹' A) = μ (X 0 ⁻¹' A) := by
    rw [← Measure.map_apply (hmeas i) hA, hlaw i, Measure.map_apply (hmeas 0) hA]
  have h := hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => A)
    (fun _ _ => hA)
  simp_rw [hi] at h
  rw [hevent]
  simpa [A] using h

end D7Survival

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := D7Survival.whole
