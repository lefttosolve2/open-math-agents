import OMAStatements.S_arxiv_2506_03692
import Mathlib

namespace Ax250603692

open Matrix

theorem tr_dot {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (v x : ι → ℝ) :
    (M *ᵥ v) ⬝ᵥ x = v ⬝ᵥ (Mᵀ *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem diag_symm {ι : Type} [Fintype ι] [DecidableEq ι] (a v w : ι → ℝ) :
    v ⬝ᵥ (diagonal a *ᵥ w) = (diagonal a *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem main' (ι : Type) [Fintype ι] [DecidableEq ι]
    (T : (Matrix ι ι ℝ)ˣ) (a b₀ b₁ : ι → ℝ) (c₀ c₁ : ℝ)
    (A₀ A₁ : Matrix ι ι ℝ)
    (hA₀ : A₀ = (T : Matrix ι ι ℝ) * diagonal a * (T : Matrix ι ι ℝ)ᵀ)
    (hA₁ : A₁ = (T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ)
    (hx : ∃ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0) :
    let d := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁
    let e := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀
    let y := fun x => (T : Matrix ι ι ℝ)ᵀ *ᵥ x + d
    let c := d ⬝ᵥ d - c₁
    let b := diagonal a *ᵥ d - e
    let k := d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀
    Function.Bijective y ∧ 0 ≤ c ∧
      ∀ x,
        x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c ∧
        x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
          y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k := by
  intro d e y c b k
  have hTT : (T : Matrix ι ι ℝ) * (↑T⁻¹ : Matrix ι ι ℝ) = 1 := T.mul_inv
  have hTT' : (↑T⁻¹ : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ) = 1 := T.inv_mul
  have hTd : ∀ v : ι → ℝ, (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, hTT, Matrix.one_mulVec]
  have hb1 : ∀ x : ι → ℝ, b₁ ⬝ᵥ x = d ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
    intro x
    rw [← tr_dot, hTd]
  have hb0 : ∀ x : ι → ℝ, b₀ ⬝ᵥ x = e ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
    intro x
    rw [← tr_dot, hTd]
  have hq1 : ∀ x : ι → ℝ, x ⬝ᵥ (A₁ *ᵥ x)
      = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
    intro x
    rw [hA₁, ← Matrix.mulVec_mulVec, dotProduct_comm x _, tr_dot]
  have hq0 : ∀ x : ι → ℝ, x ⬝ᵥ (A₀ *ᵥ x)
      = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)) := by
    intro x
    rw [hA₀, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm x _, tr_dot,
      dotProduct_comm]
  have id1 : ∀ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c := by
    intro x
    show _ = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁)
    rw [hq1, hb1]
    obtain ⟨u, hu⟩ : ∃ u, u = (T : Matrix ι ι ℝ)ᵀ *ᵥ x := ⟨_, rfl⟩
    rw [← hu]
    have e1 : (u + d) ⬝ᵥ (u + d) = u ⬝ᵥ u + 2 * (d ⬝ᵥ u) + d ⬝ᵥ d := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm u d]
      ring
    rw [e1]
    ring
  have id2 : ∀ x, x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
      y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k := by
    intro x
    show _ = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d))
      - 2 * ((diagonal a *ᵥ d - e) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d))
      + (d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀)
    rw [hq0, hb0]
    obtain ⟨u, hu⟩ : ∃ u, u = (T : Matrix ι ι ℝ)ᵀ *ᵥ x := ⟨_, rfl⟩
    rw [← hu]
    have s1 : d ⬝ᵥ (diagonal a *ᵥ u) = (diagonal a *ᵥ d) ⬝ᵥ u := diag_symm a d u
    have s2 : u ⬝ᵥ (diagonal a *ᵥ d) = (diagonal a *ᵥ d) ⬝ᵥ u := dotProduct_comm _ _
    have s3 : d ⬝ᵥ (diagonal a *ᵥ d) = (diagonal a *ᵥ d) ⬝ᵥ d := dotProduct_comm _ _
    have e1 : (u + d) ⬝ᵥ (diagonal a *ᵥ (u + d)) = u ⬝ᵥ (diagonal a *ᵥ u)
        + u ⬝ᵥ (diagonal a *ᵥ d) + d ⬝ᵥ (diagonal a *ᵥ u) + d ⬝ᵥ (diagonal a *ᵥ d) := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      ring
    have e2 : (diagonal a *ᵥ d - e) ⬝ᵥ (u + d) = (diagonal a *ᵥ d) ⬝ᵥ u
        + (diagonal a *ᵥ d) ⬝ᵥ d - e ⬝ᵥ u - e ⬝ᵥ d := by
      rw [sub_dotProduct, dotProduct_add, dotProduct_add]
      ring
    rw [e1, e2, s1, s2, s3]
    ring
  have hbij : Function.Bijective y := by
    have h1 : (↑T⁻¹ : Matrix ι ι ℝ)ᵀ * (T : Matrix ι ι ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hTT, Matrix.transpose_one]
    have h2 : (T : Matrix ι ι ℝ)ᵀ * (↑T⁻¹ : Matrix ι ι ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hTT', Matrix.transpose_one]
    constructor
    · intro x x' hxx
      have h : (T : Matrix ι ι ℝ)ᵀ *ᵥ x + d = (T : Matrix ι ι ℝ)ᵀ *ᵥ x' + d := hxx
      have h3 : (T : Matrix ι ι ℝ)ᵀ *ᵥ x = (T : Matrix ι ι ℝ)ᵀ *ᵥ x' := add_right_cancel h
      have h4 : (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)
          = (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x') := by rw [h3]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec,
        Matrix.one_mulVec] at h4
      exact h4
    · intro z
      refine ⟨(↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (z - d), ?_⟩
      show (T : Matrix ι ι ℝ)ᵀ *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (z - d)) + d = z
      rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, sub_add_cancel]
  have hc : 0 ≤ c := by
    obtain ⟨x, hx⟩ := hx
    have h := id1 x
    rw [hx] at h
    have hnn : 0 ≤ y x ⬝ᵥ y x := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith
  exact ⟨hbij, hc, fun x => ⟨id1 x, id2 x⟩⟩

end Ax250603692

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := fun ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hx => Ax250603692.main' ι T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hx
