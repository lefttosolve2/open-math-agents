import OMAStatements.S_mo_196447

-- Problem: openness of the union of images of local bisections (MathOverflow 196447)
-- Proof: the set is all of ℝ². For a point (a, b), the translation x ↦ x + (b - a) on all of ℝ
-- is a smooth bisection meeting itself, and its graph passes through (a, b).

namespace OMA.P196447

open OMA.S_mo_196447

/-- The translation by `c`, as a bisection defined on all of ℝ. -/
def tr (c : ℝ) : Bisection :=
  ⟨(Equiv.addRight c).toPartialEquiv,
    by simp, by simp,
    by
      show ContDiffOn ℝ _ (fun x : ℝ => x + c) _
      exact (contDiff_id.add contDiff_const).contDiffOn,
    by
      show ContDiffOn ℝ _ (fun x : ℝ => x - c) _
      exact (contDiff_id.sub contDiff_const).contDiffOn⟩

end OMA.P196447

open OMA.P196447 in
theorem OMA.solution : type_of% @OMA.S_mo_196447.main := by
  convert isOpen_univ
  ext p
  simp only [Set.mem_univ, iff_true]
  refine ⟨tr (p.2 - p.1), tr (p.2 - p.1), Relation.TransGen.single ⟨0, by simp [tr], rfl⟩,
    p.1, by simp [tr], ?_⟩
  ext
  · rfl
  · show p.1 + (p.2 - p.1) = p.2
    ring
