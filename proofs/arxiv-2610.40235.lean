import OMAStatements.S_arxiv_2610_40235
import Mathlib

open OMA.S_arxiv_2610_40235

lemma OMA.P2610b.inv (p : ℕ) (i j : ℤ) : monomial p i j * monomial p (-i) (-j) = 1 := by
  simp only [monomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, mul_one]
  congr 1
  ext <;> simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40235.main := by
  intro p _ _
  have hx : monomial p 1 0 * monomial p (-1) 0 = 1 := by
    have := OMA.P2610b.inv p 1 0
    simpa using this
  have hy : monomial p 0 1 * monomial p 0 (-1) = 1 := by
    have := OMA.P2610b.inv p 0 1
    simpa using this
  unfold chiral chiralAdjugate
  dsimp only
  have h4 : (4 • (1 : Matrix (Fin 2) (Fin 2) (Laurent p))) =
      !![(4 : Laurent p), 0; 0, 4] := by
    rw [Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h4]
  constructor <;>
  · rw [Matrix.mul_fin_two]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp <;>
      first
      | ring1
      | linear_combination
          (monomial p 0 1 * monomial p 0 (-1) + monomial p 0 1 + monomial p 0 (-1) + 1) * hx +
          (monomial p (-1) 0 + monomial p 1 0 + 2) * hy
