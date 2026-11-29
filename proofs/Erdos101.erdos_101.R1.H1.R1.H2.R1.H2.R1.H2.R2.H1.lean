import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2

/-!
Pigeonhole. Split `W` into the pairs whose second coordinates agree and the rest; the two parts
have `|W| ≥ m₁ + m₂` elements together, so the first has at least `m₁` or the second at least `m₂`,
and a subset of the right size is taken from it.
-/

open EuclideanGeometry MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro m₁ m₂ W hW
  have hAB := Finset.card_filter_add_card_filter_not (s := W)
    (fun v : ℝ² × ℝ² => (v.1 1 : ℝ) = v.2 1)
  by_cases h : m₁ ≤ (W.filter (fun v : ℝ² × ℝ² => (v.1 1 : ℝ) = v.2 1)).card
  · left
    obtain ⟨W', hW', hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨W', hW'.trans (Finset.filter_subset _ _), hc,
      fun v hv => (Finset.mem_filter.mp (hW' hv)).2⟩
  · right
    have h2 : m₂ ≤ (W.filter (fun v : ℝ² × ℝ² => ¬ (v.1 1 : ℝ) = v.2 1)).card := by omega
    obtain ⟨W', hW', hc⟩ := Finset.exists_subset_card_eq h2
    exact ⟨W', hW'.trans (Finset.filter_subset _ _), hc,
      fun v hv => (Finset.mem_filter.mp (hW' hv)).2⟩
