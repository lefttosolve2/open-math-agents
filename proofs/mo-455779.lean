import OMAStatements.S_mo_455779
import Mathlib

open OMA.S_mo_455779

theorem OMA.solution : type_of% @OMA.S_mo_455779.main := by
  have h (d) (hd : d < 83) : IsFib d ↔ ∃ k < 12, Nat.fib k = d :=
    ⟨fun ⟨k, hk⟩ => ⟨k, by_contra fun h => by
      have := Nat.fib_mono (not_lt.1 h); rw [show Nat.fib 12 = 144 by rfl] at this; omega, hk⟩,
     fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
  refine ⟨rfl, fun i j hij hj => ?_, fun j h1 hj x a b => ?_⟩ <;> have := (by decide : ∀ j < 17, L[j]! < 83) j hj
  · rw [h _ (by omega)]
    exact (by decide : ∀ j < 17, ∀ i < j, ¬∃ k < 12, Nat.fib k = L[j]! - L[i]!) j hj i hij
  · obtain ⟨i, hi, hf⟩ := ((by decide : ∀ j < 17, ∀ x < 83, ¬(1 ≤ j ∧ L[j - 1]! < x ∧ x < L[j]!) ∨
      ∃ i < j, ∃ k < 12, Nat.fib k = x - L[i]!) j hj x (by omega)).resolve_left (· ⟨h1, a, b⟩)
    exact ⟨i, hi, (h _ (by omega)).2 hf⟩
