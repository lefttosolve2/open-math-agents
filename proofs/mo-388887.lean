import OMAStatements.S_mo_388887
import Mathlib

open OMA.S_mo_388887 in
-- Any extension of Z/2 by Z/2 is killed by 4, so i (f (q b)) = 0 and f = 0.
theorem OMA.realized_zero (f : F →+ F) (h : Realized f) : f = 0 := by
  obtain ⟨B, _, i, q, hi, hq, hker, h4⟩ := h
  have two : ∀ x : F, (2 : ℕ) • x = 0 := by decide
  have key : ∀ b : B, (4 : ℕ) • b = 0 := by
    intro b
    have hmem : (2 : ℕ) • b ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul]; exact two _
    rw [hker] at hmem
    obtain ⟨x, hx⟩ := hmem
    have : (4 : ℕ) • b = (2 : ℕ) • ((2 : ℕ) • b) := by rw [← mul_nsmul]
    rw [this, ← hx, ← map_nsmul, two, map_zero]
  ext y
  obtain ⟨b, rfl⟩ := hq y
  have := h4 b
  rw [key b, ← map_zero i] at this
  simpa using hi this

open OMA.S_mo_388887 in
theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  refine ⟨OMA.realized_zero, fun h => ?_⟩
  have := OMA.realized_zero _ h
  have h1 := DFunLike.congr_fun this 1
  revert h1
  decide
