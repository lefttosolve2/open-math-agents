import OMAStatements.S_arxiv_2609_27761
import Mathlib

/-!
The set of square matrices `X` admitting a partner `X'` with `T * X = X' * T` contains the
identity, `A` and `B`, and is closed under sums, differences, real scalar multiples, products
and (for matrices with unit determinant on both sides) inverses. The step is built from
`A` and `B` by these operations, so it is intertwined by `T`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T hA hB h1 h1' h2 h2'
  have hone : T * (1 : Matrix (Fin n) (Fin n) ℂ) = (1 : Matrix (Fin m) (Fin m) ℂ) * T := by
    rw [Matrix.mul_one, Matrix.one_mul]
  have hadd : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ} {X' Y' : Matrix (Fin m) (Fin m) ℂ},
      T * X = X' * T → T * Y = Y' * T → T * (X + Y) = (X' + Y') * T := by
    intro X Y X' Y' hX hY
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  have hsub : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ} {X' Y' : Matrix (Fin m) (Fin m) ℂ},
      T * X = X' * T → T * Y = Y' * T → T * (X - Y) = (X' - Y') * T := by
    intro X Y X' Y' hX hY
    rw [Matrix.mul_sub, Matrix.sub_mul, hX, hY]
  have hsmul : ∀ {c : ℝ} {X : Matrix (Fin n) (Fin n) ℂ} {X' : Matrix (Fin m) (Fin m) ℂ},
      T * X = X' * T → T * (c • X) = (c • X') * T := by
    intro c X X' hX
    rw [Matrix.mul_smul, Matrix.smul_mul, hX]
  have hmul : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ} {X' Y' : Matrix (Fin m) (Fin m) ℂ},
      T * X = X' * T → T * Y = Y' * T → T * (X * Y) = (X' * Y') * T := by
    intro X Y X' Y' hX hY
    rw [← Matrix.mul_assoc T X Y, hX, Matrix.mul_assoc X' T Y, hY, Matrix.mul_assoc X' Y' T]
  have hinv : ∀ {X : Matrix (Fin n) (Fin n) ℂ} {X' : Matrix (Fin m) (Fin m) ℂ},
      T * X = X' * T → IsUnit X.det → IsUnit X'.det → T * X⁻¹ = X'⁻¹ * T := by
    intro X X' hX hd hd'
    calc T * X⁻¹ = X'⁻¹ * X' * T * X⁻¹ := by
          rw [Matrix.nonsing_inv_mul X' hd', Matrix.one_mul]
      _ = X'⁻¹ * (T * X) * X⁻¹ := by
          rw [hX]
          simp only [Matrix.mul_assoc]
      _ = X'⁻¹ * T * (X * X⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X'⁻¹ * T := by rw [Matrix.mul_nonsing_inv X hd, Matrix.mul_one]
  have hAB : T * (A + B) = (A' + B') * T := hadd hA hB
  have hmL : T * OMA.S_arxiv_2609_27761.midpointLeft h A B =
      OMA.S_arxiv_2609_27761.midpointLeft h A' B' * T := by
    unfold OMA.S_arxiv_2609_27761.midpointLeft
    exact hadd (hsub hone (hsmul hB)) (hsmul (hmul hB hAB))
  have hmR : T * OMA.S_arxiv_2609_27761.midpointRight h A B =
      OMA.S_arxiv_2609_27761.midpointRight h A' B' * T := by
    unfold OMA.S_arxiv_2609_27761.midpointRight
    exact hadd (hadd hone (hsmul hA)) (hsmul (hmul hA hAB))
  have hfin : T * OMA.S_arxiv_2609_27761.finalLeft h A B =
      OMA.S_arxiv_2609_27761.finalLeft h A' B' * T := by
    unfold OMA.S_arxiv_2609_27761.finalLeft
    exact hadd (hsub hone (hsmul hB)) (hsmul (hmul hB hAB))
  have hmid : T * OMA.S_arxiv_2609_27761.midpoint h A B =
      OMA.S_arxiv_2609_27761.midpoint h A' B' * T := by
    unfold OMA.S_arxiv_2609_27761.midpoint
    exact hmul (hinv hmL h1 h1') hmR
  unfold OMA.S_arxiv_2609_27761.step
  exact hmul (hinv hfin h2 h2')
    (hadd (hadd (hadd hone (hsmul hA)) (hsmul (hmul hA hAB)))
      (hsmul (hmul (hmul (hsub hA hB) hAB) hmid)))
