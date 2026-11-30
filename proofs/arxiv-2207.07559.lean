import OMAStatements.S_arxiv_2207_07559
import Mathlib

open OMA.S_arxiv_2207_07559 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_07559.main := by
  intro V N _ _ _ _ s hs x y z w
  unfold symmetrization gaussCurvature extrinsic
  have h1 : inner ℝ (s y z) (s x w) = inner ℝ (s x w) (s z y) := by
    rw [real_inner_comm, hs y z]
  have h2 : inner ℝ (s z x) (s y w) = inner ℝ (s x z) (s w y) := by
    rw [hs z x, hs y w]
  have h3 : inner ℝ (s x y) (s w z) = inner ℝ (s x y) (s z w) := by
    rw [hs w z]
  rw [h1, h2, h3]
  ring
