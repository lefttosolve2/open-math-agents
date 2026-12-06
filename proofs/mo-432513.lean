import OMAStatements.S_mo_432513
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hind hX hid times b
  set S : Set (ℕ → ℝ) := {f | ∀ t ∈ times, b t < f t} with hSdef
  have hS : MeasurableSet S := by
    have e : S = ⋂ t ∈ times, (fun f : ℕ → ℝ => f t) ⁻¹' Set.Ioi (b t) := by
      ext f; simp [S]
    rw [e]
    exact Finset.measurableSet_biInter _ (fun t _ => measurableSet_Ioi.preimage (measurable_pi_apply t))
  have hev : {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (M + 1) => X i ω t))} = ⋂ i ∈ (Finset.univ : Finset (Fin (M + 1))), X i ⁻¹' S := by
    ext ω
    simp only [Set.mem_setOf_eq, Finset.lt_inf'_iff, Finset.mem_univ, true_implies, Set.mem_iInter,
      Set.mem_preimage, S]
    exact ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩
  have h0 : {ω | ∀ t ∈ times, b t < X 0 ω t} = X 0 ⁻¹' S := rfl
  rw [hev, h0, hind.measure_inter_preimage_eq_mul _ (fun i _ => hS)]
  have hc : ∀ i, μ (X i ⁻¹' S) = μ (X 0 ⁻¹' S) := by
    intro i
    rw [← Measure.map_apply (hX i) hS, ← Measure.map_apply (hX 0) hS, hid i]
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
