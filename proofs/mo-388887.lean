import OMAStatements.S_mo_388887
import Mathlib

open OMA.S_mo_388887

lemma zero_of (f : F →+ F) (h : Realized f) : f = 0 := by
  obtain ⟨B, _, i, q, hi, hq, hker, hf⟩ := h
  have h4 : ∀ b : B, (4 : ℕ) • b = 0 := by
    intro b
    have h2 : (2 : ℕ) • b ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      generalize q b = c
      fin_cases c <;> decide
    rw [hker] at h2
    obtain ⟨x, hx⟩ := h2
    have : (4 : ℕ) • b = (2 : ℕ) • ((2 : ℕ) • b) := by rw [← mul_nsmul]
    rw [this, ← hx, ← map_nsmul]
    have hx2 : (2 : ℕ) • x = 0 := by fin_cases x <;> decide
    rw [hx2, map_zero]
  ext y
  obtain ⟨b, rfl⟩ := hq y
  have := hf b
  rw [h4 b, ← map_zero i] at this
  exact hi this

theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  refine ⟨zero_of, fun h => ?_⟩
  have := zero_of _ h
  have h1 := congrArg (fun g : F →+ F => g 1) this
  simp at h1
