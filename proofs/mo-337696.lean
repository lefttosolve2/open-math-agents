import OMAStatements.S_mo_337696
import Mathlib

namespace W276

def primeB (n : ℕ) : Bool := (List.range n).all (fun d => d < 2 || n % d != 0)

theorem primeB_spec (n : ℕ) (h2 : 2 ≤ n) (h : primeB n = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hm hdvd => ?_⟩
  simp only [primeB, List.all_eq_true, List.mem_range] at h
  have := h m hm
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · interval_cases m
    · simp at hdvd; omega
    · rfl
  · simp [show ¬ m < 2 by omega, Nat.mod_eq_zero_of_dvd hdvd] at this

set_option maxRecDepth 100000 in
theorem key : ∀ n < 501, 2 ≤ n → (primeB n = true ∨
    (∑ k ∈ Finset.Icc 1 (n - 1), k ^ (OMA.S_mo_337696.σ n - 2)) % n ≠ n - 1) := by
  decide +kernel
end W276

theorem OMA.solution : type_of% @OMA.S_mo_337696.main := by
  intro n hn h
  rw [Finset.mem_Icc] at hn
  rcases W276.key n (by omega) hn.1 with hp | hp
  · exact W276.primeB_spec n hn.1 hp
  · exact absurd h hp

