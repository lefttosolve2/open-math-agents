import OMAStatements.S_arxiv_2011_13987
import Mathlib

/-!
Apply the hypothesis to the first coordinate vector `μ`, whose squares sum to `1`: `J μ * J μ = -1`.
Taking determinants gives `(det (J μ)) ^ 2 = (-1) ^ d₁`. A real square is non-negative, so `d₁` is even.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987.main := by
  intro d₁ d₂ hd J hJ
  have hμ : (Pi.single ⟨0, hd⟩ 1 : Fin d₂ → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hd⟩
    simp at h0
  have hs : ∑ i, (Pi.single ⟨0, hd⟩ 1 : Fin d₂ → ℝ) i ^ 2 = 1 := by
    simp [Pi.single_apply]
  have h := hJ _ hμ
  rw [hs] at h
  have hdet := congrArg Matrix.det h
  simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hdet
  nlinarith [mul_self_nonneg (J (Pi.single ⟨0, hd⟩ 1)).det]
