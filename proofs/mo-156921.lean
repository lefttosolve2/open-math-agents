import OMAStatements.S_mo_156921
import Mathlib.Tactic

-- Problem: private randomness extractor (MathOverflow 156921)
-- Credit: @yhay81
-- If f 0 ≠ f 1, independence of f(Y) and X at z = f 0, f 1 gives independence of X and Y.
-- So f is constant, and Z = f(Y) is constant.

open OMA.S_mo_156921 Finset

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f hp h1 hdep hind
  have hf : f 0 = f 1 := by
    by_contra hne
    obtain ⟨a, b, hab⟩ := hdep
    have e0 : univ.filter (fun b : Fin 2 => f b = f 0) = {0} := by
      ext b; fin_cases b <;> simp [Ne.symm hne]
    have e1 : univ.filter (fun b : Fin 2 => f b = f 1) = {1} := by
      ext b; fin_cases b <;> simp [hne]
    have h0 := hind a (f 0)
    have h1' := hind a (f 1)
    rw [e0, sum_singleton, sum_singleton] at h0
    rw [e1, sum_singleton, sum_singleton] at h1'
    fin_cases b
    · exact hab h0
    · exact hab h1'
  have hsum : ∑ b, pY p b = 1 := by
    rw [← h1]; simp only [pY]; rw [Finset.sum_comm]
  intro b z
  by_cases hz : f 0 = z
  · have e : univ.filter (fun b : Fin 2 => f b = z) = univ := by
      ext b; fin_cases b <;> simp [hz, ← hf]
    have hb : f b = z := by fin_cases b <;> simp [hz, ← hf]
    rw [e, hsum, if_pos hb, mul_one]
  · have e : univ.filter (fun b : Fin 2 => f b = z) = ∅ := by
      ext b; fin_cases b <;> simp [hz, ← hf]
    have hb : ¬ f b = z := by fin_cases b <;> simp [hz, ← hf]
    rw [e, sum_empty, if_neg hb, mul_zero]
