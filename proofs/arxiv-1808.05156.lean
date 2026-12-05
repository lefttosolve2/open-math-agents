import OMAStatements.S_arxiv_1808_05156
import Mathlib

/-!
The basis matrices have determinant a product of nonzero factors, hence are invertible.
By induction on t, the decoded vector r_t = basis_t *ᵥ stored_t satisfies
r_t 0 = mix (ψ t) b.1 b.2 and r_t 1 = b.2: the update gives r_{t+1} = transition *ᵥ r_t + v,
and the components match the basic iteration by `ring`. The four claims follow.
-/

open OMA.S_arxiv_1808_05156 in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05156.main := by
  intro n ψ ϕ φ k d s hψ hϕ t j
  have hdet : ∀ t, (basis ψ ϕ t).det ≠ 0 := by
    intro t
    induction t with
    | zero => simp [basis]
    | succ t ih =>
      rw [basis, Matrix.det_mul]
      refine mul_ne_zero ?_ ih
      rw [transition, Matrix.det_fin_two_of]
      have e : (1 - ϕ t * (1 - ψ (t + 1))) * ϕ t - ϕ t * (1 - ψ (t + 1)) * (1 - ϕ t)
          = ψ (t + 1) * ϕ t := by ring
      rw [e]
      exact mul_ne_zero (hψ _) (hϕ _)
  have key : ∀ t, (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 0
        = mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2 ∧
      (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 1 = (basic n ψ ϕ φ k d s j t).2 := by
    intro t
    induction t with
    | zero =>
      rw [show basis ψ ϕ 0 = 1 from rfl, Matrix.one_mulVec]
      exact ⟨by show s j = ψ 0 * s j + (1 - ψ 0) * s j; ring, rfl⟩
    | succ t ih =>
      obtain ⟨h0, h1⟩ := ih
      have hu : IsUnit (basis ψ ϕ (t + 1)).det := isUnit_iff_ne_zero.mpr (hdet _)
      have hr : basis ψ ϕ (t + 1) *ᵥ stored n ψ ϕ φ k d s j (t + 1)
          = basis ψ ϕ (t + 1) *ᵥ stored n ψ ϕ φ k d s j t
            + ![(1 - ψ (t + 1) * (1 - n * φ t)) * (if j = k t then d t else 0),
                if j = k t then d t else 0] := by
        rw [show stored n ψ ϕ φ k d s j (t + 1) = stored n ψ ϕ φ k d s j t
            + (basis ψ ϕ (t + 1))⁻¹ *ᵥ
              ![(1 - ψ (t + 1) * (1 - n * φ t)) * (if j = k t then d t else 0),
                if j = k t then d t else 0] from rfl]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
          Matrix.one_mulVec]
      have hr2 : basis ψ ϕ (t + 1) *ᵥ stored n ψ ϕ φ k d s j t
          = transition (ψ (t + 1)) (ϕ t) *ᵥ (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) := by
        rw [Matrix.mulVec_mulVec]
        rfl
      rw [hr2] at hr
      rw [hr, show basic n ψ ϕ φ k d s j (t + 1) =
        (mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2
            + n * φ t * (if j = k t then d t else 0),
          mix (ϕ t) (basic n ψ ϕ φ k d s j t).2
            (mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2)
            + (if j = k t then d t else 0)) from rfl]
      generalize basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t = R at h0 h1 ⊢
      generalize basic n ψ ϕ φ k d s j t = b at h0 h1 ⊢
      generalize (if j = k t then d t else 0) = Δ
      simp only [transition, Matrix.mulVec, vec2_dotProduct, Pi.add_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, mix]
      constructor <;> ring
  intro b y r
  obtain ⟨h0, h1⟩ := key t
  have h0' : r 0 = y := h0
  have h1' : r 1 = b.2 := h1
  refine ⟨?_, h0', h1', by rw [h0', h1']⟩
  rw [h0', h1']
  show (ψ t * b.1 + (1 - ψ t) * b.2 - (1 - ψ t) * b.2) / ψ t = b.1
  rw [div_eq_iff (hψ t)]
  ring
