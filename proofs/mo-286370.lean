import OMAStatements.S_mo_286370
import Mathlib

open OMA.S_mo_286370

theorem OMA.solution : type_of% @OMA.S_mo_286370.main := by
  intro p h1 h2
  have hp : 0 < p := by linarith
  have ha : 0 < 2 * p - 1 := by linarith
  have hb : 0 < 1 - p := by linarith
  have e1 : P p 2 2 - P p 4 1 = 8 * p ^ 4 * (1 - p) ^ 4 * (2 * p - 1) := by
    simp [P, W]; ring
  have e2 : P p 3 2 - P p 6 1 =
      96 * p ^ 6 * (2 - p) * (1 - p) ^ 6 * (p + 1) * (2 * p - 1) := by
    simp [P, W]; ring
  have e3 : P p 2 3 - P p 6 1 =
      54 * p ^ 6 * (1 - p) ^ 6 * (3 - 2 * p) * (2 * p - 1) * (2 * p + 1) := by
    simp [P, W]; ring
  have e4 : P p 3 2 - P p 2 3 = 30 * p ^ 6 * (1 - p) ^ 6 * (2 * p - 1) ^ 3 := by
    simp [P, W]; ring
  have e5 : P p 4 2 - P p 2 4 =
      840 * p ^ 8 * (1 - p) ^ 8 * (2 * p - 1) ^ 3 * (1 + 2 * p - 2 * p ^ 2) := by
    simp [P, W]; ring
  have q1 : P p 4 1 = P p 1 4 := by simp [P, W]
  have q2 : P p 6 1 = P p 1 6 := by simp [P, W]
  have c2 : 0 < 2 - p := by linarith
  have c3 : 0 < 3 - 2 * p := by linarith
  have c4 : 0 < 1 + 2 * p - 2 * p ^ 2 := by nlinarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨q1, q2⟩, ⟨?_, ?_⟩⟩
  · have : 0 < 8 * p ^ 4 * (1 - p) ^ 4 * (2 * p - 1) := by positivity
    linarith
  · have : 0 < 96 * p ^ 6 * (2 - p) * (1 - p) ^ 6 * (p + 1) * (2 * p - 1) := by positivity
    linarith
  · have : 0 < 54 * p ^ 6 * (1 - p) ^ 6 * (3 - 2 * p) * (2 * p - 1) * (2 * p + 1) := by positivity
    linarith
  · have : 0 < 30 * p ^ 6 * (1 - p) ^ 6 * (2 * p - 1) ^ 3 := by positivity
    linarith
  · have : 0 < 840 * p ^ 8 * (1 - p) ^ 8 * (2 * p - 1) ^ 3 * (1 + 2 * p - 2 * p ^ 2) := by
      positivity
    linarith
