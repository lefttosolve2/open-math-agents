import OMAStatements.S_arxiv_2610_40235
import Mathlib

/-!
The second matrix is the adjugate of the first, so both products are diagonal with the determinant
on the diagonal (the off-diagonal entries vanish by `ring`). Using x * xInv = 1 and y * yInv = 1,
the determinant expands to 4, which `linear_combination` checks.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40235.main := by
  intro p _ _
  have hx : OMA.S_arxiv_2610_40235.monomial p 1 0 * OMA.S_arxiv_2610_40235.monomial p (-1) 0 = 1 := by
    unfold OMA.S_arxiv_2610_40235.monomial
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, mul_one]
    simp
    rfl
  have hy : OMA.S_arxiv_2610_40235.monomial p 0 1 * OMA.S_arxiv_2610_40235.monomial p 0 (-1) = 1 := by
    unfold OMA.S_arxiv_2610_40235.monomial
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, mul_one]
    simp
    rfl
  have hM : ∀ a b c d a' b' c' d' : OMA.S_arxiv_2610_40235.Laurent p,
      a = a' → b = b' → c = c' → d = d' → !![a, b; c, d] = !![a', b'; c', d'] := by
    rintro a b c d _ _ _ _ rfl rfl rfl rfl
    rfl
  have h4 : (4 • (1 : Matrix (Fin 2) (Fin 2) (OMA.S_arxiv_2610_40235.Laurent p))) = !![4, 0; 0, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  unfold OMA.S_arxiv_2610_40235.chiral OMA.S_arxiv_2610_40235.chiralAdjugate
  dsimp only
  rw [h4, Matrix.mul_fin_two, Matrix.mul_fin_two]
  generalize OMA.S_arxiv_2610_40235.monomial p 1 0 = x at hx ⊢
  generalize OMA.S_arxiv_2610_40235.monomial p (-1) 0 = xi at hx ⊢
  generalize OMA.S_arxiv_2610_40235.monomial p 0 1 = y at hy ⊢
  generalize OMA.S_arxiv_2610_40235.monomial p 0 (-1) = yi at hy ⊢
  constructor
  · refine hM _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · linear_combination (y * yi + y + yi + 1) * hx + (x + xi + 2) * hy
    · ring
    · ring
    · linear_combination (y * yi + y + yi + 1) * hx + (x + xi + 2) * hy
  · refine hM _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · linear_combination (y * yi + y + yi + 1) * hx + (x + xi + 2) * hy
    · ring
    · ring
    · linear_combination (y * yi + y + yi + 1) * hx + (x + xi + 2) * hy
