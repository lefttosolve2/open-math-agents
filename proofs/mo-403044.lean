import OMAStatements.S_mo_403044
import Mathlib

/-!
# Proof of `OMA.S_mo_403044.main`

For `V = {(v₁, v₂, v₃) ∈ ℝ³ | v₁ + v₂ + v₃ = 0}`:
1. Every `v ∈ V` is uniquely written as `(a, b, -a - b)`.
2. If `(v₃, v₁, v₂) = l • (v₁, v₂, v₃)` with `v ∈ V`, then `l^3 v₁ = v₁`, so either
   `l = 1` (forcing `v₁ = v₂ = v₃ = 0`) or `v₁ = v₂ = v₃ = 0`, yielding `v = 0`.
-/

namespace OMA.P_mo_403044

private lemma solution_aux : type_of% @OMA.S_mo_403044.main := by
  intro V
  constructor
  · rintro ⟨v₁, v₂, v₃⟩ hv
    dsimp [V] at hv
    refine ⟨(v₁, v₂), ?_, ?_⟩
    · ext <;> dsimp <;> linarith
    · rintro ⟨a, b⟩ hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
      ext <;> dsimp at h1 h2 ⊢ <;> linarith
  · rintro ⟨v₁, v₂, v₃⟩ hv hvne l hl
    dsimp [V] at hv
    have h1 : v₃ = l * v₁ := congrArg Prod.fst hl
    have h2 : v₁ = l * v₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hl
    have h3 : v₂ = l * v₃ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hl
    have hcube : (l - 1) * (l ^ 2 + l + 1) * v₁ = 0 := by
      calc
        (l - 1) * (l ^ 2 + l + 1) * v₁ = l ^ 3 * v₁ - v₁ := by ring
        _ = l * (l * (l * v₁)) - v₁ := by ring
        _ = l * (l * v₃) - v₁ := by rw [← h1]
        _ = l * v₂ - v₁ := by rw [← h3]
        _ = 0 := by linarith
    have hquad : 0 < l ^ 2 + l + 1 := by
      nlinarith [sq_nonneg (l + 1 / 2)]
    rcases mul_eq_zero.mp hcube with hl1 | hv1
    · rcases mul_eq_zero.mp hl1 with hl_eq | hl_q
      · have hl' : l = 1 := sub_eq_zero.mp hl_eq
        rw [hl', one_mul] at h1 h2 h3
        apply hvne
        ext <;> dsimp <;> linarith
      · linarith
    · apply hvne
      have hv3 : v₃ = 0 := by rw [h1, hv1, mul_zero]
      have hv2 : v₂ = 0 := by rw [h3, hv3, mul_zero]
      ext <;> dsimp <;> linarith

end OMA.P_mo_403044

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := OMA.P_mo_403044.solution_aux
