import OMAStatements.S_arxiv_2011_13987
import Mathlib

namespace OMA.P2011

/-- A real square matrix whose square is a negative scalar matrix has even size:
the determinant of the square is a square, hence nonnegative, while the determinant
of the scalar matrix `(-c) • 1` is `(-c) ^ d`, negative for odd `d`. -/
theorem even_of_mul_self_eq_neg_smul_one (d : ℕ) (c : ℝ) (hc : 0 < c)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (h : A * A = (-c) • (1 : Matrix (Fin d) (Fin d) ℝ)) : Even d := by
  by_contra hne
  have hodd : Odd d := Nat.not_even_iff_odd.mp hne
  have hdet : A.det * A.det = (-c) ^ d := by
    have h2 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h2
    exact h2
  have hneg : (-c) ^ d < 0 := Odd.pow_neg hodd (by linarith)
  nlinarith [mul_self_nonneg A.det]

end OMA.P2011

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987.main := by
  intro d₁ d₂ hd J hJ
  have hμ : (fun _ : Fin d₂ => (1 : ℝ)) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨0, hd⟩
    simp at h1
  have h := hJ _ hμ
  have hc : (0 : ℝ) < ∑ _i : Fin d₂, (1 : ℝ) ^ 2 := by
    simp
    exact hd
  exact OMA.P2011.even_of_mul_self_eq_neg_smul_one d₁ _ hc _ h
