import OMAStatements.S_mo_179424
import Mathlib

/-!
# Proof of MO 179424: No-three-collinear lattice set `(x, x^2 mod p)`

For prime `p`:
1. `x ↦ (x, x^2 % p)` is injective on `Finset.range p`, so `(points p).card = p`.
2. Every element `(x, x^2 % p)` satisfies `x < p` and `x^2 % p < p`.
3. In `ZMod p`, the collinearity determinant of `(x₁, x₁^2)`, `(x₂, x₂^2)`, `(x₃, x₃^2)` factors as
   `(x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)` (since `x₁ * (x₂^2 - x₃^2) + ... = -(x₁ - x₂)(x₂ - x₃)(x₃ - x₁)`),
   which is nonzero in the field `ZMod p` for distinct `x₁, x₂, x₃ < p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [OMA.S_mo_179424.points]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x _ y _ hxy
    exact (Prod.ext_iff.mp hxy).1
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact ⟨Finset.mem_range.mp hx, Nat.mod_lt _ hp.pos⟩
  · intro a ha b hb c hc hab hbc hca hdet
    rcases Finset.mem_image.mp ha with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨x₂, hx₂, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨x₃, hx₃, rfl⟩
    have hx12 : x₁ ≠ x₂ := fun h => hab (by subst h; rfl)
    have hx23 : x₂ ≠ x₃ := fun h => hbc (by subst h; rfl)
    have hx31 : x₃ ≠ x₁ := fun h => hca (by subst h; rfl)
    have hz12 : (x₁ : ZMod p) ≠ x₂ := by
      intro h
      have h1 : x₁ % p = x₂ % p := (ZMod.natCast_eq_natCast_iff' x₁ x₂ p).mp h
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hx₁),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hx₂)] at h1
      exact hx12 h1
    have hz23 : (x₂ : ZMod p) ≠ x₃ := by
      intro h
      have h1 : x₂ % p = x₃ % p := (ZMod.natCast_eq_natCast_iff' x₂ x₃ p).mp h
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hx₂),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hx₃)] at h1
      exact hx23 h1
    have hz31 : (x₃ : ZMod p) ≠ x₁ := by
      intro h
      have h1 : x₃ % p = x₁ % p := (ZMod.natCast_eq_natCast_iff' x₃ x₁ p).mp h
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hx₃),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hx₁)] at h1
      exact hx31 h1
    have hcast_det :
        (((x₁ : ℤ) * (((x₂ ^ 2 % p : ℕ) : ℤ) - ((x₃ ^ 2 % p : ℕ) : ℤ)) +
          (x₂ : ℤ) * (((x₃ ^ 2 % p : ℕ) : ℤ) - ((x₁ ^ 2 % p : ℕ) : ℤ)) +
          (x₃ : ℤ) * (((x₁ ^ 2 % p : ℕ) : ℤ) - ((x₂ ^ 2 % p : ℕ) : ℤ)) : ℤ) : ZMod p) = 0 := by
      rw [hdet, Int.cast_zero]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_mod,
      Nat.cast_pow] at hcast_det
    have hfac :
        ((x₁ : ZMod p) - x₂) * ((x₂ : ZMod p) - x₃) * ((x₃ : ZMod p) - x₁) = 0 := by
      linear_combination hcast_det
    rcases mul_eq_zero.mp hfac with h123 | h31
    · rcases mul_eq_zero.mp h123 with h12 | h23
      · exact hz12 (sub_eq_zero.mp h12)
      · exact hz23 (sub_eq_zero.mp h23)
    · exact hz31 (sub_eq_zero.mp h31)
