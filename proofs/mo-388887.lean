import OMAStatements.S_mo_388887
import Mathlib

/-! In any such extension `4 • b = 0`: `q (2 • b) = 2 • q b = 0` in `ℤ/2`, so `2 • b = i c` by
exactness and `4 • b = i (2 • c) = i 0 = 0`. Hence `i (f (q b)) = 0`, so `f (q b) = 0` since `i`
is injective, and `f = 0` because `q` is surjective. The identity is not zero, so it is not
realized. -/

open OMA.S_mo_388887

private theorem part1 : ∀ f : F →+ F, Realized f → f = 0 := by
  rintro f ⟨B, _, i, q, hi, hq, hker, hf⟩
  have h4 : ∀ b : B, (4 : ℕ) • b = 0 := by
    intro b
    have h2 : q ((2 : ℕ) • b) = 0 := by
      rw [map_nsmul]
      generalize q b = x
      fin_cases x <;> decide
    have hmem : (2 : ℕ) • b ∈ i.range := by
      rw [← hker]
      exact h2
    obtain ⟨c, hc⟩ := hmem
    have : (4 : ℕ) • b = (2 : ℕ) • ((2 : ℕ) • b) := by rw [← mul_nsmul']
    rw [this, ← hc, ← map_nsmul]
    have hc2 : (2 : ℕ) • c = 0 := by
      generalize c = y
      fin_cases y <;> decide
    rw [hc2, map_zero]
  ext x
  obtain ⟨b, rfl⟩ := hq x
  have := hf b
  rw [h4 b, ← map_zero i] at this
  simpa using hi this

theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  refine ⟨part1, fun h => ?_⟩
  have := part1 _ h
  have h1 := congrArg (fun g : F →+ F => g 1) this
  simp at h1
