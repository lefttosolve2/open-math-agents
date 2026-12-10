import OMAStatements.S_mo_362193
import Mathlib

namespace P362193

theorem b27 (p : ℕ) (hp : p < 500) :
    (∃ x y : ℕ, p = x ^ 2 + 27 * y ^ 2) ↔ ∃ x < 23, ∃ y < 5, p = x ^ 2 + 27 * y ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x, ?_, y, ?_, h⟩
    · by_contra hx; push Not at hx; nlinarith
    · by_contra hy; push Not at hy; nlinarith
  · rintro ⟨x, _, y, _, h⟩; exact ⟨x, y, h⟩

theorem b64 (p : ℕ) (hp : p < 500) :
    (∃ x y : ℕ, p = x ^ 2 + 64 * y ^ 2) ↔ ∃ x < 23, ∃ y < 3, p = x ^ 2 + 64 * y ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x, ?_, y, ?_, h⟩
    · by_contra hx; push Not at hx; nlinarith
    · by_contra hy; push Not at hy; nlinarith
  · rintro ⟨x, _, y, _, h⟩; exact ⟨x, y, h⟩

theorem c27 : ∀ p < 500, p.Prime → p % 3 = 1 →
    (2 ^ ((p - 1) / 3) % p = 1 ↔ ∃ x < 23, ∃ y < 5, p = x ^ 2 + 27 * y ^ 2) := by
  decide +kernel

theorem c64 : ∀ p < 500, p.Prime → p % 4 = 1 →
    (2 ^ ((p - 1) / 4) % p = 1 ↔ ∃ x < 23, ∃ y < 3, p = x ^ 2 + 64 * y ^ 2) := by
  decide +kernel

end P362193

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  refine ⟨fun p hp hpr h => ?_, fun p hp hpr h => ?_⟩
  · rw [P362193.b27 p hp]; exact P362193.c27 p hp hpr h
  · rw [P362193.b64 p hp]; exact P362193.c64 p hp hpr h
