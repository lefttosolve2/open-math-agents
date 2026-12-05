import OMAReductions.R_mo_514678_R1
import Mathlib

/-! Sign realization: even and odd indices form independent chains, so signs are chosen
by a two-step recursion. -/

namespace OMASol514678

open Classical in
/-- The sign sequence, defined by a two-step recursion. -/
noncomputable def eps (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (i+2) => if IsSquare (b (i+1)^2 - 4*b i*b (i+2)) then eps b i else -eps b i

lemma eps_cases (b : ℕ → ℤ) : ∀ i, eps b i = 1 ∨ eps b i = -1
  | 0 => Or.inl (by simp [eps])
  | 1 => Or.inl (by simp [eps])
  | (i+2) => by
    have h := eps_cases b i
    unfold eps
    split_ifs
    · exact h
    · rcases h with h | h <;> simp [h]

end OMASol514678

open OMASol514678 in
theorem OMA.solution : OMA.R_mo_514678_R1.H2 := by
  intro n b hb
  refine ⟨fun i => eps b i * b i, ?_, ?_⟩
  · intro i
    rcases eps_cases b i with h | h <;> simp [h]
  · intro i hi
    have h2 : eps b (i+2) = if IsSquare (b (i+1)^2 - 4*b i*b (i+2)) then eps b i else -eps b i := by
      rw [eps]
    have e1 : (eps b (i+1) * b (i+1))^2 = b (i+1)^2 := by
      rcases eps_cases b (i+1) with h | h <;> simp [h]
    have e0 : eps b i * eps b i = 1 := by
      rcases eps_cases b i with h | h <;> simp [h]
    show IsSquare ((eps b (i+1) * b (i+1))^2 - 4*(eps b i * b i)*(eps b (i+2) * b (i+2)))
    rw [e1]
    by_cases hs : IsSquare (b (i+1)^2 - 4*b i*b (i+2))
    · rw [h2, if_pos hs]
      have : 4*(eps b i * b i)*(eps b i * b (i+2)) = 4*b i*b (i+2) := by
        linear_combination 4 * b i * b (i+2) * e0
      rw [this]; exact hs
    · rw [h2, if_neg hs]
      have : b (i+1)^2 - 4*(eps b i * b i)*(-eps b i * b (i+2)) = b (i+1)^2 + 4*b i*b (i+2) := by
        linear_combination 4 * b i * b (i+2) * e0
      rw [this]; exact (hb i hi).resolve_left hs
