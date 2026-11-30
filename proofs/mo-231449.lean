import OMAStatements.S_mo_231449
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorial.Basic

-- Problem: the left-multiplication sign character of Sₙ is trivial for n ≥ 4 (MathOverflow 231449)
-- Proof: g ↦ sign (x ↦ g x) is a homomorphism Sₙ → {±1}, so it is trivial or equal to sign.
-- For τ = (0 1), x ↦ τ x is a fixed-point-free involution of a set of n! elements, so its sign is
-- (-1)^(n!/2) = 1 when 4 ∣ n!. Hence it is not sign, so it is trivial. For n = 2, 3 the same
-- formula gives (-1)^1 and (-1)^3.

namespace OMA.P231449

open Equiv

/-- Left multiplication as a homomorphism. -/
def L (α : Type) [DecidableEq α] [Fintype α] : Perm α →* Perm (Perm α) where
  toFun g := Equiv.mulLeft g
  map_one' := by ext x i; simp
  map_mul' a b := by ext x i; simp

theorem sign_mulLeft_swap {α : Type} [DecidableEq α] [Fintype α] (a b : α) (hab : a ≠ b) :
    Perm.sign (Equiv.mulLeft (swap a b)) = (-1) ^ ((Fintype.card α).factorial / 2) := by
  have h2 : (Equiv.mulLeft (swap a b)) ^ 2 = 1 := by
    ext x i
    simp [sq, ← mul_assoc]
  rw [Perm.sign_of_pow_two_eq_one h2]
  have hfix : Fintype.card (Function.fixedPoints (Equiv.mulLeft (swap a b))) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨x, hx⟩
    have hx' : swap a b * x = x := hx
    have : swap a b = 1 := by simpa using hx'
    have h := congrArg (fun σ : Perm α => σ a) this
    simp only [swap_apply_left, Perm.one_apply] at h
    exact hab h.symm
  rw [hfix, Nat.sub_zero, Fintype.card_perm]

end OMA.P231449

open Equiv OMA.P231449 in
theorem OMA.solution : type_of% @OMA.S_mo_231449.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn g
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h01 : (0 : Fin (m + 4)) ≠ 1 := by
      rw [Ne, Fin.ext_iff]
      simp
    let φ : Perm (Fin (m + 4)) →* ℤˣ := Perm.sign.comp (L (Fin (m + 4)))
    have hτ : φ (swap 0 1) = 1 := by
      show Perm.sign (Equiv.mulLeft (swap (0 : Fin (m + 4)) 1)) = 1
      rw [sign_mulLeft_swap _ _ h01, Fintype.card_fin]
      have h4 : 4 ∣ (m + 4).factorial := by
        have := Nat.factorial_dvd_factorial (show 4 ≤ m + 4 by omega)
        exact (show 4 ∣ (4 : ℕ).factorial by decide).trans this
      obtain ⟨k, hk⟩ := h4
      rw [hk, show 4 * k / 2 = 2 * k by omega, pow_mul]
      simp
    have hφ : ∀ x, φ x = 1 := by
      by_contra hne
      push Not at hne
      obtain ⟨x, hx⟩ := hne
      have hx' : φ x = -1 := (Int.units_eq_one_or (φ x)).resolve_left hx
      have hsurj : Function.Surjective φ := by
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one φ⟩
        · exact ⟨x, hx'⟩
      have hs := Perm.eq_sign_of_surjective_hom hsurj
      have := congrArg (fun f => f (swap (0 : Fin (m + 4)) 1)) hs
      rw [hτ, Perm.sign_swap h01] at this
      exact absurd this (by decide)
    exact hφ g
  · rw [sign_mulLeft_swap _ _ (by decide), Fintype.card_fin]
    decide
  · rw [sign_mulLeft_swap _ _ (by decide), Fintype.card_fin]
    decide
