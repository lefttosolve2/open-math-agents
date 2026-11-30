import OMAStatements.S_wp_covering_problem_of_rado

namespace RadoSolutionHelpers

open OMA.S_wp_covering_problem_of_rado

/-- The empty subfamily shows that area zero is always guaranteed. -/
lemma zero_guaranteed : GuaranteedArea 0 := by
  intro family _
  refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
  · simp
  · exact ENNReal.toReal_nonneg

/-- The closed unit square, as a one-element family, has union area one. -/
lemma unionArea_unit : unionArea {(⟨(0, 0), 1, one_pos⟩ : Square)} = 1 := by
  have hvol : MeasureTheory.volume ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc]
    simp
  have hU : (⋃ square ∈ ({(⟨(0, 0), 1, one_pos⟩ : Square)} : Finset Square), square.points)
      = (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1) := by
    rw [Finset.set_biUnion_singleton]
    show Set.prod (Set.Icc (0 : ℝ) (0 + 1)) (Set.Icc (0 : ℝ) (0 + 1))
      = Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
    rw [zero_add]
  unfold unionArea
  rw [hU, hvol]
  simp

/-- Every family has a pairwise disjoint subfamily of largest union area: the candidates form a
finite nonempty set (the empty subfamily is one of them). -/
lemma exists_best (family : Finset Square) :
    ∃ best : Finset Square, best ⊆ family ∧
      (best : Set Square).Pairwise (fun first second => Disjoint first.points second.points) ∧
      ∀ selected : Finset Square, selected ⊆ family →
        (selected : Set Square).Pairwise (fun first second => Disjoint first.points second.points) →
        unionArea selected ≤ unionArea best := by
  classical
  obtain ⟨best, hbest, hmax⟩ := Finset.exists_max_image
    (family.powerset.filter (fun s : Finset Square =>
      (s : Set Square).Pairwise (fun first second => Disjoint first.points second.points)))
    unionArea ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hbest
  refine ⟨best, hbest.1, hbest.2, fun selected hsub hpw => hmax selected ?_⟩
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hsub, hpw⟩

/-- A guaranteed area is at most the best disjoint area of any family of union area one. -/
lemma le_best {c : ℝ} (hc : GuaranteedArea c) (family : Finset Square)
    (hfam : unionArea family = 1) (best : Finset Square)
    (hbest : ∀ selected : Finset Square, selected ⊆ family →
      (selected : Set Square).Pairwise (fun first second => Disjoint first.points second.points) →
      unionArea selected ≤ unionArea best) :
    c ≤ unionArea best := by
  obtain ⟨selected, hsub, hpw, hle⟩ := hc family hfam
  exact hle.trans (hbest selected hsub hpw)

lemma bddAbove_guaranteed : BddAbove {c : ℝ | GuaranteedArea c} := by
  obtain ⟨best, -, -, hbest⟩ := exists_best {(⟨(0, 0), 1, one_pos⟩ : Square)}
  exact ⟨unionArea best, fun c hc => le_best hc _ unionArea_unit best hbest⟩

lemma sSup_guaranteed : GuaranteedArea (sSup {c : ℝ | GuaranteedArea c}) := by
  intro family hfam
  obtain ⟨best, hsub, hpw, hbest⟩ := exists_best family
  exact ⟨best, hsub, hpw,
    csSup_le ⟨0, zero_guaranteed⟩ (fun c hc => le_best hc family hfam best hbest)⟩

lemma isGreatest_guaranteed :
    IsGreatest {c : ℝ | GuaranteedArea c} (sSup {c : ℝ | GuaranteedArea c}) :=
  ⟨sSup_guaranteed, fun _ hc => le_csSup bddAbove_guaranteed hc⟩

end RadoSolutionHelpers

theorem OMA.solution : type_of% @OMA.S_wp_covering_problem_of_rado.main := by
  exact ⟨_, RadoSolutionHelpers.isGreatest_guaranteed⟩
