import OMAStatements.S_arxiv_2611_28196
import Mathlib

/-!
arXiv 2611.28196, Lemma 2.1: matrix normalization identity.
Since H K = 1, (A H) K (B H) = A (H K) B H = A B H, and likewise with A and B
swapped; subtract.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28196.main := by
  intro n A B H K h
  have e : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, X * H * K * (Y * H) = X * Y * H := by
    intro X Y
    rw [Matrix.mul_assoc X H K, h, Matrix.mul_one, ← Matrix.mul_assoc]
  rw [e A B, e B A, Matrix.sub_mul]
