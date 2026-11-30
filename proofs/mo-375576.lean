import OMAStatements.S_mo_375576
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

-- Problem: Homology H_*(T, V) (MathOverflow 375576)
-- Credit: @yhay81
-- (a) a = u^2 b - b for b = (u^2 - 1)⁻¹ a. (b) A field element x ∉ {0, 1, -1} exists among four
-- distinct ones; lift it to u ∈ A: u and u^2 - 1 have nonzero residues, so they are units.
-- (c) Every unit u of ℤ/3 or ℤ/2 has u^2 = 1, so all generators vanish.

namespace OMA.P375576

open OMA.S_mo_375576

theorem partA (A : Type) [CommRing A] (h : ∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) : N A = ⊤ := by
  obtain ⟨u, v, hv⟩ := h
  rw [eq_top_iff]
  intro a _
  apply AddSubgroup.subset_closure
  refine ⟨u, (↑v⁻¹ : A) * a, ?_⟩
  have : (u : A) ^ 2 * (↑v⁻¹ * a) - ↑v⁻¹ * a = ((u : A) ^ 2 - 1) * ↑v⁻¹ * a := by ring
  rw [this, ← hv, Units.mul_inv, one_mul]

theorem three (k : Type) [Field k] (a b c d : k) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ∃ x : k, x ≠ 0 ∧ x ^ 2 ≠ 1 := by
  by_contra hc
  push Not at hc
  have key : ∀ x : k, x = 0 ∨ x = 1 ∨ x = -1 := by
    intro x
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have := hc x hx
      rw [pow_two] at this
      exact mul_self_eq_one_iff.1 this
  rcases key a with ha | ha | ha <;> rcases key b with hb | hb | hb <;>
    rcases key c with hc' | hc' | hc' <;> rcases key d with hd | hd | hd <;>
    simp_all

theorem sol :
    (∀ (A : Type) [CommRing A], (∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) → N A = ⊤) ∧
    (∀ (A : Type) [CommRing A] [IsLocalRing A],
      (∃ a b c d : IsLocalRing.ResidueField A,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) → N A = ⊤) ∧
    N (ZMod 3) = ⊥ ∧ N (ZMod 2) = ⊥ := by
  refine ⟨partA, ?_, ?_, ?_⟩
  · intro A _ _ ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨x, hx0, hx1⟩ := three _ a b c d h1 h2 h3 h4 h5 h6
    obtain ⟨u0, rfl⟩ := IsLocalRing.residue_surjective x
    have hu : IsUnit u0 := (IsLocalRing.residue_ne_zero_iff_isUnit u0).1 hx0
    apply partA
    refine ⟨hu.unit, ?_⟩
    rw [IsUnit.unit_spec]
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
    rw [map_sub, map_pow, map_one]
    exact sub_ne_zero.2 hx1
  · rw [eq_bot_iff, N, AddSubgroup.closure_le]
    rintro x ⟨u, a, rfl⟩
    have : (u : ZMod 3) ^ 2 = 1 := by revert u; decide
    rw [this, one_mul, sub_self]
    exact AddSubgroup.zero_mem _
  · rw [eq_bot_iff, N, AddSubgroup.closure_le]
    rintro x ⟨u, a, rfl⟩
    have : (u : ZMod 2) ^ 2 = 1 := by revert u; decide
    rw [this, one_mul, sub_self]
    exact AddSubgroup.zero_mem _

end OMA.P375576

theorem OMA.solution : type_of% @OMA.S_mo_375576.main := OMA.P375576.sol
