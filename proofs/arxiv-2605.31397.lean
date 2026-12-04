import OMAStatements.S_arxiv_2605_31397
import Mathlib

open OMA.S_arxiv_2605_31397 in
lemma oma2605_key (c d v s t : ℝ) :
    timedRotation v (surface c d (s, t)) = surface c (-d) (-s, -(t + v)) := by
  simp only [timedRotation, surface, Prod.mk.injEq, Real.cosh_add, Real.sinh_add, Real.cosh_neg,
    Real.sinh_neg, neg_add_rev]
  refine ⟨by ring, by ring, by ring⟩

open OMA.S_arxiv_2605_31397 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_31397.main := by
  intro c d v
  ext p
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨⟨s, t⟩, rfl⟩, rfl⟩
    exact ⟨(-s, -(t + v)), (oma2605_key c d v s t).symm⟩
  · rintro ⟨⟨s, t⟩, rfl⟩
    refine ⟨surface c d (-s, -t - v), ⟨_, rfl⟩, ?_⟩
    rw [oma2605_key]
    congr 1
    ext <;> simp only [neg_neg] <;> ring
