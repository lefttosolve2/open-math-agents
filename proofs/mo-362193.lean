import OMAStatements.S_mo_362193
import Mathlib

-- The coefficient bound forces y < 5, and the remaining square determines x.
private theorem boundedRepresentation (p c : ℕ) (hp : p < 500) (hc : 27 ≤ c) :
    (∃ x y : ℕ, p = x ^ 2 + c * y ^ 2) ↔
      ∃ y : Fin 5, (p - c * (y : ℕ) ^ 2).sqrt ^ 2 + c * (y : ℕ) ^ 2 = p := by
  constructor
  · rintro ⟨x, y, h⟩
    have hy : y < 5 := by
      by_contra! hy
      have hy2 : 25 ≤ y ^ 2 := by nlinarith
      have hcy : 27 * 25 ≤ c * y ^ 2 := Nat.mul_le_mul hc hy2
      omega
    refine ⟨⟨y, hy⟩, ?_⟩
    change (p - c * y ^ 2).sqrt ^ 2 + c * y ^ 2 = p
    rw [h, Nat.add_sub_cancel, Nat.sqrt_eq']
  · rintro ⟨y, h⟩
    exact ⟨_, y, h.symm⟩

set_option maxRecDepth 4096 in
private theorem checked₃ : ∀ p : Fin 500, (p : ℕ).Prime → (p : ℕ) % 3 = 1 →
    (2 ^ (((p : ℕ) - 1) / 3) % (p : ℕ) = 1 ↔
      ∃ y : Fin 5, ((p : ℕ) - 27 * (y : ℕ) ^ 2).sqrt ^ 2 + 27 * (y : ℕ) ^ 2 = p) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checked₄ : ∀ p : Fin 500, (p : ℕ).Prime → (p : ℕ) % 4 = 1 →
    (2 ^ (((p : ℕ) - 1) / 4) % (p : ℕ) = 1 ↔
      ∃ y : Fin 5, ((p : ℕ) - 64 * (y : ℕ) ^ 2).sqrt ^ 2 + 64 * (y : ℕ) ^ 2 = p) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  constructor
  · intro p hp hprime hmod
    exact (checked₃ ⟨p, hp⟩ hprime hmod).trans (boundedRepresentation p 27 hp (by decide)).symm
  · intro p hp hprime hmod
    exact (checked₄ ⟨p, hp⟩ hprime hmod).trans (boundedRepresentation p 64 hp (by decide)).symm
