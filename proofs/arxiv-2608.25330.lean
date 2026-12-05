import OMAStatements.S_arxiv_2608_25330
import Mathlib

open Matrix OMA.S_arxiv_2608_25330

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25330.main := by
  intro d _ β x₁ x hg
  set g := parabolicHeight x₁ x with hgdef
  have hM : fromBlocks (of fun (_ : Unit) (_ : Unit) => β - 1)
      (of fun (_ : Unit) (j : Fin d) => -(β - 1) * x j)
      (of fun (i : Fin d) (_ : Unit) => -(β - 1) * x i)
      (of fun i j => (β - 1) * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j) =
      fromBlocks 1 0 (of fun (i : Fin d) (_ : Unit) => -x i) 1 *
        fromBlocks (of fun (_ : Unit) (_ : Unit) => β - 1) 0 0 (-g • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        fromBlocks 1 (of fun (_ : Unit) (j : Fin d) => -x j) 0 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    congr 1 <;> ext i j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> ring
  have hdet : (fromBlocks (of fun (_ : Unit) (_ : Unit) => β - 1)
      (of fun (_ : Unit) (j : Fin d) => -(β - 1) * x j)
      (of fun (i : Fin d) (_ : Unit) => -(β - 1) * x i)
      (of fun i j => (β - 1) * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j)).det =
      (β - 1) * (-g) ^ d := by
    rw [hM, det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁,
      det_fromBlocks_zero₂₁, det_one, det_one, det_smul, det_one, det_unique]
    simp
  unfold hessianEntries
  rw [det_smul, hdet]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  have e : ((d : ℝ) + 1) * β - ((d : ℝ) + 1) - 1 = (β - 2) * ((d + 1 : ℕ) : ℝ) + (d : ℝ) := by
    push_cast
    ring
  rw [e, Real.rpow_add hg, Real.rpow_mul_natCast hg.le, Real.rpow_natCast, neg_pow]
  ring
