import OMAStatements.S_arxiv_2506_03692
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hex
  let M : Matrix ι ι ℝ := T
  let Mi : Matrix ι ι ℝ := ↑T⁻¹
  have hMMi : M * Mi = 1 := T.mul_inv
  have hMiM : Mi * M = 1 := T.inv_mul
  have hMtMit : Mᵀ * Miᵀ = 1 := by
    rw [← transpose_mul, hMiM, transpose_one]
  have hMitMt : Miᵀ * Mᵀ = 1 := by
    rw [← transpose_mul, hMMi, transpose_one]
  let d : ι → ℝ := Mi *ᵥ b₁
  let e : ι → ℝ := Mi *ᵥ b₀
  let y : (ι → ℝ) → (ι → ℝ) := fun x => Mᵀ *ᵥ x + d
  let c : ℝ := d ⬝ᵥ d - c₁
  let b : ι → ℝ := diagonal a *ᵥ d - e
  let k : ℝ := d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀
  have hMd : M *ᵥ d = b₁ := by
    simp only [d, mulVec_mulVec, hMMi, one_mulVec]
  have hMe : M *ᵥ e = b₀ := by
    simp only [e, mulVec_mulVec, hMMi, one_mulVec]
  have hbij : Function.Bijective y := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun z => Miᵀ *ᵥ (z - d), ?_, ?_⟩
    · intro x
      simp only [y, add_sub_cancel_right, mulVec_mulVec, hMitMt, one_mulVec]
    · intro z
      simp only [y, mulVec_mulVec, hMtMit, one_mulVec, sub_add_cancel]
  have hvm : ∀ v : ι → ℝ, v ᵥ* M = Mᵀ *ᵥ v := fun v => by
    ext i
    simp [vecMul, mulVec, dotProduct, mul_comm]
  have hquad1 : ∀ x : ι → ℝ,
      x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c := by
    intro x
    set u : ι → ℝ := Mᵀ *ᵥ x
    have h1 : x ⬝ᵥ (A₁ *ᵥ x) = u ⬝ᵥ u := by
      rw [hA₁, ← mulVec_mulVec, dotProduct_mulVec, hvm]
    have h2 : b₁ ⬝ᵥ x = d ⬝ᵥ u := by
      rw [← hMd, dotProduct_comm, dotProduct_mulVec, hvm, dotProduct_comm]
    have hyx : y x = u + d := rfl
    rw [h1, h2, hyx, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm d u]
    dsimp only [c]
    ring
  have hquad0 : ∀ x : ι → ℝ,
      x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
        y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k := by
    intro x
    set u : ι → ℝ := Mᵀ *ᵥ x
    have h1 : x ⬝ᵥ (A₀ *ᵥ x) = u ⬝ᵥ (diagonal a *ᵥ u) := by
      rw [hA₀, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, hvm, mulVec_mulVec]
    have h2 : b₀ ⬝ᵥ x = e ⬝ᵥ u := by
      rw [← hMe, dotProduct_comm, dotProduct_mulVec, hvm, dotProduct_comm]
    have hsym : u ⬝ᵥ (diagonal a *ᵥ d) = d ⬝ᵥ (diagonal a *ᵥ u) := by
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsym2 : (diagonal a *ᵥ d) ⬝ᵥ u = d ⬝ᵥ (diagonal a *ᵥ u) := by
      rw [dotProduct_comm, hsym]
    have hsym3 : (diagonal a *ᵥ d) ⬝ᵥ d = d ⬝ᵥ (diagonal a *ᵥ d) := dotProduct_comm _ _
    have hyx : y x = u + d := rfl
    rw [h1, h2, hyx]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct, b, k,
      hsym, hsym2, hsym3]
    ring
  have hc0 : 0 ≤ c := by
    obtain ⟨x₀, hx₀⟩ := hex
    have h := hquad1 x₀
    rw [hx₀] at h
    have hc_eq : c = y x₀ ⬝ᵥ y x₀ := by linarith
    rw [hc_eq]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (y x₀ i)
  exact ⟨hbij, hc0, fun x => ⟨hquad1 x, hquad0 x⟩⟩
