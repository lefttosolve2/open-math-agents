import OMAStatements.S_mo_218699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  have hQ : Q.mulVec (fun _ => (1 : ℝ)) = (1 / 2 : ℝ) • (fun _ => (1 : ℝ)) := by
    ext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have h1 : Q ^ (n + 1) = Q ^ n * Q := pow_succ Q n
      rw [h1, ← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_smul, ih, smul_smul]
      congr 1
      ring
  · intro k
    ring
