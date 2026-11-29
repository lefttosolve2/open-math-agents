import OMAStatements.S_mo_431641
import Mathlib

/-!
* Every solution of `A(n+1,k+1) = A(n,k+1) + A(n+1,k) + A(n,k)` is the sum of its boundary values
  over the walks: induct along the recursion defining `walks`, since extending a walk does not
  change its starting point.
* The triple `(A(0,0), A(1,0), A(0,1))` does not determine `A(2,1) = A(0,0) + 2A(1,0) + A(0,1)
  + A(2,0)`. The boundary value `A(2,0)` is free, so the two solutions with `A(2,0) = 0` and
  `A(2,0) = 1` (and the same initial triple) differ at `(2,1)`.
-/

namespace OMA.P431641

open OMA.S_mo_431641

theorem value_eq (A : ℕ → ℕ → ℤ) (hA : solves A) : ∀ n k, A n k = value A n k
  | 0, k => by simp [value, walks]
  | n + 1, 0 => by simp [value, walks]
  | n + 1, k + 1 => by
    have h1 := value_eq A hA n (k + 1)
    have h2 := value_eq A hA (n + 1) k
    have h3 := value_eq A hA n k
    rw [hA n k, h1, h2, h3]
    unfold value
    rw [walks]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, extend]
termination_by n k => n + k

/-- The solution with boundary `A(0,0) = a`, `A(0,1) = c`, `A(1,0) = b`, `A(2,0) = t` and zero
elsewhere on the axes. -/
def sol (a b c t : ℤ) : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then a else if k = 1 then c else 0
  | n + 1, 0 => if n = 0 then b else if n = 1 then t else 0
  | n + 1, k + 1 => sol a b c t n (k + 1) + sol a b c t (n + 1) k + sol a b c t n k

lemma sol_solves (a b c t : ℤ) : solves (sol a b c t) := by
  intro n k
  rw [sol]

lemma sol_21 (a b c t : ℤ) : sol a b c t 2 1 = a + 2 * b + c + t := by
  simp [sol]
  ring

end OMA.P431641

open OMA.P431641 in
theorem OMA.solution : type_of% @OMA.S_mo_431641.main := by
  refine ⟨fun A hA n k => value_eq A hA n k, fun a b c => ?_⟩
  refine ⟨sol a b c 0, sol a b c 1, sol_solves _ _ _ _, sol_solves _ _ _ _, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_431641.initial, sol]
  · simp [OMA.S_mo_431641.initial, sol]
  · rw [sol_21, sol_21]
    omega
