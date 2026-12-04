import OMAStatements.S_arxiv_2608_25330

namespace OMA.X_arxiv_2608_25330
open Matrix
lemma blockDet {d : ℕ} (a g : ℝ) (x : Fin d → ℝ) :
    (fromBlocks (of fun _ _ : Unit => a) (of fun (_ : Unit) j => -a * x j)
      (of fun i (_ : Unit) => -a * x i)
      (of fun i j => a * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j)).det =
      a * (-g)^d := by
  let A : Matrix Unit Unit ℝ := of fun _ _ => a
  let B : Matrix Unit (Fin d) ℝ := of fun _ j => -a * x j
  let X : Matrix (Fin d) Unit ℝ := of fun i _ => -x i
  let D : Matrix (Fin d) (Fin d) ℝ := (-g) • 1
  have hC : X * A = of (fun i (_ : Unit) => -a*x i) := by
    ext i j
    simp [X,A,Matrix.mul_apply,mul_comm]
  have hD : X * B + D = of (fun i j => a*x i*x j - g*(1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
    ext i j
    simp [X,B,D,Matrix.mul_apply]
    ring
  have eqn := fromBlocks_multiply (1 : Matrix Unit Unit ℝ) (0 : Matrix Unit (Fin d) ℝ)
    X (1 : Matrix (Fin d) (Fin d) ℝ) A B (0 : Matrix (Fin d) Unit ℝ) D
  simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_zero, hC,hD] at eqn
  change (fromBlocks A B _ _).det = _
  rw [← eqn, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one,
    det_unique, show A default default = a by rfl, show D = (-g) • (1 : Matrix (Fin d) (Fin d) ℝ) by rfl, det_smul]
  simp

end OMA.X_arxiv_2608_25330

open OMA.S_arxiv_2608_25330 OMA.X_arxiv_2608_25330 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25330.main := by
  intro d _ β x₁ x hg
  let g := parabolicHeight x₁ x
  change (hessianEntries β g x).det = _
  unfold hessianEntries
  rw [det_smul, blockDet]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, mul_pow]
  have he : (g ^ (β-2))^(1+d) * g^d = g^(((d:ℝ)+1)*β-((d:ℝ)+1)-1) := by
    rw [← Real.rpow_natCast (g^(β-2)) (1+d), ← Real.rpow_mul hg.le,
      ← Real.rpow_natCast g d, ← Real.rpow_add hg]
    congr 1
    push_cast
    ring
  rw [show -g = (-1 : ℝ)*g by ring, mul_pow]
  change _ = (-1:ℝ)^d * (β-1) * β^(d+1) * g^_
  rw [Nat.add_comm d 1, ← he]
  ring
