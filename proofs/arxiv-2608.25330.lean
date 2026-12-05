import OMAStatements.S_arxiv_2608_25330

open Matrix OMA.S_arxiv_2608_25330

namespace OMA.S_arxiv_2608_25330

lemma detUnscaledHessian {d : ℕ} (a g : ℝ) (x : Fin d → ℝ) :
    (fromBlocks (of fun (_ _ : Unit) => a)
      (of fun _ j => -a * x j)
      (of fun i _ => -a * x i)
      (of fun i j => a * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j)).det =
      a * (-g) ^ d := by
  let A : Matrix Unit Unit ℝ := of fun _ _ => a
  let C : Matrix (Fin d) Unit ℝ := of fun i _ => -x i
  let D : Matrix (Fin d) (Fin d) ℝ := (-g) • 1
  let L : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ := fromBlocks 1 0 C 1
  have hL : L.det = 1 := by
    simp [L]
  have hFactor :
      fromBlocks A (of fun _ j => -a * x j) (of fun i _ => -a * x i)
        (of fun i j => a * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j) =
      L * fromBlocks A 0 0 D * Lᵀ := by
    dsimp only [L]
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, transpose_one, transpose_zero]
    rw [fromBlocks_inj]
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      ext i j <;> simp [A, C, D, Matrix.mul_apply, smul_eq_mul] <;> ring
  change (fromBlocks A _ _ _).det = _
  rw [hFactor, det_mul, det_mul, det_transpose, hL, one_mul, mul_one,
    det_fromBlocks_zero₁₂]
  simp only [A, D, det_unique, of_apply, det_smul, det_one, mul_one, Fintype.card_fin]

end OMA.S_arxiv_2608_25330

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25330.main := by
  intro d _hd β x₁ x hg
  let g := parabolicHeight x₁ x
  change 0 < g at hg
  change (hessianEntries β g x).det =
    (-1 : ℝ)^d * (β - 1) * β^(d + 1) *
      g ^ (((d : ℝ) + 1) * β - ((d : ℝ) + 1) - 1)
  have hExponent : (β - 2) * (↑(d + 1) : ℝ) + (d : ℝ) =
      ((d : ℝ) + 1) * β - ((d : ℝ) + 1) - 1 := by
    push_cast
    ring
  rw [hessianEntries, det_smul, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    Nat.add_comm 1 d, detUnscaledHessian, mul_pow, neg_eq_neg_one_mul g, mul_pow,
    ← Real.rpow_mul_natCast hg.le, ← hExponent, Real.rpow_add_natCast hg.ne']
  ring
