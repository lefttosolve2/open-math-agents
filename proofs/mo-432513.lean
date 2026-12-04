import OMAStatements.S_mo_432513
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hind hX hlaw times b
  have hS : MeasurableSet {x : ℕ → ℝ | ∀ t ∈ times, b t < x t} := by
    have h : {x : ℕ → ℝ | ∀ t ∈ times, b t < x t}
        = ⋂ t ∈ times, (fun x : ℕ → ℝ => x t) ⁻¹' Set.Ioi (b t) := by
      ext x
      simp
    rw [h]
    exact Finset.measurableSet_biInter _
      (fun t _ => measurable_pi_apply t measurableSet_Ioi)
  have hset : {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (M + 1) => X i ω t))}
      = ⋂ i : Fin (M + 1), X i ⁻¹' {x : ℕ → ℝ | ∀ t ∈ times, b t < x t} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Finset.lt_inf'_iff,
      Finset.mem_univ, true_implies]
    constructor
    · intro h i t ht
      exact h t ht i
    · intro h t ht i
      exact h i t ht
  have hfac : ∀ i : Fin (M + 1),
      μ (X i ⁻¹' {x : ℕ → ℝ | ∀ t ∈ times, b t < x t})
        = μ (X 0 ⁻¹' {x : ℕ → ℝ | ∀ t ∈ times, b t < x t}) := by
    intro i
    rw [← MeasureTheory.Measure.map_apply (hX i) hS,
      ← MeasureTheory.Measure.map_apply (hX 0) hS, hlaw i]
  rw [hset, hind.meas_iInter (fun i => ⟨_, hS, rfl⟩)]
  rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl
