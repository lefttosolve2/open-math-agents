import OMAStatements.S_arxiv_2506_03692

namespace OMA.P_arxiv_2506_03692

open OMA.S_arxiv_2506_03692
open Matrix

theorem solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ ⟨x₀, hx₀⟩
  dsimp only
  set Tm : Matrix ι ι ℝ := (T : Matrix ι ι ℝ)
  set Ti : Matrix ι ι ℝ := (↑T⁻¹ : Matrix ι ι ℝ)
  have hTTi : Tm * Ti = 1 := Units.mul_inv T
  have hTiT : Ti * Tm = 1 := Units.inv_mul T
  have hTTiT : Tiᵀ * Tmᵀ = 1 := by rw [← Matrix.transpose_mul, hTTi, Matrix.transpose_one]
  have hTmTTiT : Tmᵀ * Tiᵀ = 1 := by rw [← Matrix.transpose_mul, hTiT, Matrix.transpose_one]
  set d := Ti *ᵥ b₁
  set e := Ti *ᵥ b₀
  let y : (ι → ℝ) → (ι → ℝ) := fun x => Tmᵀ *ᵥ x + d
  set c := d ⬝ᵥ d - c₁
  set b := diagonal a *ᵥ d - e
  set k := d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀
  have hbij : Function.Bijective y := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun z => Tiᵀ *ᵥ (z - d), ?_, ?_⟩
    · intro x
      dsimp [y]
      rw [add_sub_cancel_right, Matrix.mulVec_mulVec, hTTiT, Matrix.one_mulVec]
    · intro z
      dsimp [y]
      rw [Matrix.mulVec_mulVec, hTmTTiT, Matrix.one_mulVec, sub_add_cancel]
  have heq1 : ∀ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c := by
    intro x
    have h1 : x ⬝ᵥ (A₁ *ᵥ x) = (Tmᵀ *ᵥ x) ⬝ᵥ (Tmᵀ *ᵥ x) := by
      rw [hA₁, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : b₁ ⬝ᵥ x = d ⬝ᵥ (Tmᵀ *ᵥ x) := by
      dsimp [d]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hTTi,
        Matrix.one_mulVec]
    have h3 : y x ⬝ᵥ y x = (Tmᵀ *ᵥ x) ⬝ᵥ (Tmᵀ *ᵥ x) + 2 * (d ⬝ᵥ (Tmᵀ *ᵥ x)) + d ⬝ᵥ d := by
      dsimp [y]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (Tmᵀ *ᵥ x) d]
      ring
    rw [h1, h2, h3]
    dsimp [c]
    ring
  have hc0 : 0 ≤ c := by
    have h := heq1 x₀
    rw [hx₀] at h
    have hnn : 0 ≤ y x₀ ⬝ᵥ y x₀ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  refine ⟨hbij, hc0, fun x => ⟨heq1 x, ?_⟩⟩
  have h1 : x ⬝ᵥ (A₀ *ᵥ x) = (Tmᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ (Tmᵀ *ᵥ x)) := by
    rw [hA₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : b₀ ⬝ᵥ x = e ⬝ᵥ (Tmᵀ *ᵥ x) := by
    dsimp [e]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hTTi,
      Matrix.one_mulVec]
  have hsymm : ∀ u v : ι → ℝ, u ⬝ᵥ (diagonal a *ᵥ v) = v ⬝ᵥ (diagonal a *ᵥ u) := by
    intro u v
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  set u := Tmᵀ *ᵥ x
  have h3 : y x ⬝ᵥ (diagonal a *ᵥ y x) =
      u ⬝ᵥ (diagonal a *ᵥ u) + 2 * (d ⬝ᵥ (diagonal a *ᵥ u)) + d ⬝ᵥ (diagonal a *ᵥ d) := by
    change (u + d) ⬝ᵥ (diagonal a *ᵥ (u + d)) = _
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm u d]
    ring
  have h4 : b ⬝ᵥ y x =
      d ⬝ᵥ (diagonal a *ᵥ u) - e ⬝ᵥ u + d ⬝ᵥ (diagonal a *ᵥ d) - e ⬝ᵥ d := by
    change (diagonal a *ᵥ d - e) ⬝ᵥ (u + d) = _
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (diagonal a *ᵥ d) u,
      hsymm u d, dotProduct_comm (diagonal a *ᵥ d) d]
    ring
  rw [h1, h2, h3, h4]
  dsimp [k]
  ring

end OMA.P_arxiv_2506_03692

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main :=
  OMA.P_arxiv_2506_03692.solution
