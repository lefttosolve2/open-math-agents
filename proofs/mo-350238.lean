import OMAStatements.S_mo_350238
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

-- Problem: the dihedral group of the n-gon is inside A_n iff n ≡ 1 mod 4 (MathOverflow 350238)
-- Credit: @yhay81
-- The rotation x ↦ x + 1 is finRotate n, of sign (-1)^(n-1). For odd n the reflection x ↦ -x is
-- an involution with the single fixed point 0, so it is a product of (n-1)/2 transpositions.

namespace OMA.P350238

theorem sign_rot (k : ℕ) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod (k + 1))) = (-1) ^ k := by
  have h := sign_finRotate (k + 1)
  have e : (Equiv.addRight (1 : ZMod (k + 1)) : Equiv.Perm (Fin (k + 1))) = finRotate (k + 1) := by
    ext i
    rw [finRotate_succ_apply]
    rfl
  rw [Nat.add_sub_cancel] at h
  rw [← h, ← e]
  congr 1 <;> exact Subsingleton.elim _ _

theorem sign_neg (j : ℕ) (hj : 1 ≤ j) :
    Equiv.Perm.sign (Equiv.neg (ZMod (2 * j + 1))) = (-1) ^ j := by
  set σ := Equiv.neg (ZMod (2 * j + 1))
  have hz : ((2 * j + 1 : ℕ) : ZMod (2 * j + 1)) = 0 := ZMod.natCast_self _
  push_cast at hz
  have hsq : σ ^ 2 = 1 := by
    ext x; simp [σ, sq]
  have hne : σ ≠ 1 := by
    intro h
    have h1 := congrArg (fun f => f (1 : ZMod (2 * j + 1))) h
    simp only [σ, Equiv.neg_apply, Equiv.Perm.one_apply] at h1
    have h2 : ((2 : ℕ) : ZMod (2 * j + 1)) = 0 := by
      push_cast; linear_combination -h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hord : orderOf σ = 2 := orderOf_eq_prime hsq hne
  obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order (σ := σ) (by rw [hord]; exact Nat.prime_two)
  have hct : σ.cycleType = Multiset.replicate σ.cycleType.card 2 := by
    rw [hm, hord, Multiset.card_replicate]
  rw [Equiv.Perm.sign_of_cycleType_eq_replicate two_pos hct]
  have hfix : Fintype.card (Function.fixedPoints σ) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by show -(0 : ZMod (2 * j + 1)) = 0; simp⟩, ?_⟩
    rintro ⟨y, hy⟩
    apply Subtype.ext
    have hy' : -y = y := hy
    show y = 0
    linear_combination y * hz + (j : ZMod (2 * j + 1)) * hy'
  rw [hfix, ZMod.card, if_neg (by decide)]
  congr 1
  omega

end OMA.P350238

open OMA.P350238 in
theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  simp only [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [sign_rot]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow, sign_neg j (by omega)]
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [pow_mul, neg_one_sq, one_pow]
      constructor
      · intro _; omega
      · intro _; exact ⟨rfl, rfl⟩
    · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      constructor
      · rintro ⟨-, h⟩; exact absurd h (by decide)
      · intro h; omega
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    constructor
    · rintro ⟨h, -⟩
      exact absurd h (by decide)
    · intro h; omega
