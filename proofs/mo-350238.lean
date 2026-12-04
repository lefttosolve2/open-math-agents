import OMAStatements.S_mo_350238
import Mathlib

-- Problem: How to (easily) obtain the splitting field for dihedral extensions
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- The shift x -> x + 1 is one cycle of length n, so its sign is -(-1)^n. For odd n = 2j + 1 the map
-- x -> -x has order two and moves every x except 0, so it is a product of j transpositions and its
-- sign is (-1)^j. Both signs are 1 exactly when n is odd and j is even, i.e. n = 1 mod 4.

namespace MO350238

open Equiv

variable (n : ℕ) [NeZero n]

lemma one_ne_zero' (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  exact one_ne_zero

lemma pow_shift (m : ℕ) : ((Equiv.addRight (1 : ZMod n)) ^ m) 0 = (m : ZMod n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih, Equiv.coe_addRight]
    push_cast
    rfl

lemma sign_add (hn : 3 ≤ n) :
    Perm.sign (Equiv.addRight (1 : ZMod n)) = -(-1) ^ n := by
  have h1 := one_ne_zero' n hn
  have hsupp : (Equiv.addRight (1 : ZMod n)).support = Finset.univ := by
    ext x
    simp only [Perm.mem_support, Equiv.coe_addRight, Finset.mem_univ, iff_true]
    intro h
    exact h1 (by simpa using h)
  have hcyc : (Equiv.addRight (1 : ZMod n)).IsCycle := by
    refine ⟨0, ?_, fun y _ => ⟨(y.val : ℤ), ?_⟩⟩
    · simpa using h1
    · rw [zpow_natCast, pow_shift]
      simp
  rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card]

lemma sign_neg (j : ℕ) (hj : n = 2 * j + 1) (hn : 3 ≤ n) :
    Perm.sign (Equiv.neg (ZMod n)) = (-1) ^ j := by
  have h0 : ((2 * j + 1 : ℕ) : ZMod n) = 0 := by
    rw [← hj]; exact ZMod.natCast_self n
  push_cast at h0
  have hfix : ∀ x : ZMod n, -x = x → x = 0 := by
    intro x hx
    linear_combination x * h0 + (j : ZMod n) * hx
  have hsq : (Equiv.neg (ZMod n)) ^ 2 = 1 := by
    ext x; simp [sq]
  have hne : Equiv.neg (ZMod n) ≠ 1 := by
    intro h
    have h1 := congrArg (fun f : Perm (ZMod n) => f 1) h
    simp only [Equiv.neg_apply, Perm.coe_one, id_eq] at h1
    exact one_ne_zero' n hn (hfix 1 h1)
  have hord : orderOf (Equiv.neg (ZMod n)) = 2 := orderOf_eq_prime hsq hne
  obtain ⟨m, hm⟩ := Perm.cycleType_prime_order (σ := Equiv.neg (ZMod n))
    (by rw [hord]; exact Nat.prime_two)
  rw [hord] at hm
  have hsupp : (Equiv.neg (ZMod n)).support = Finset.univ.erase 0 := by
    ext x
    simp only [Perm.mem_support, Equiv.neg_apply, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h hx; exact h (by rw [hx, neg_zero])
    · intro h hx; exact h (hfix x hx)
  have hcard : (Equiv.neg (ZMod n)).support.card = 2 * j := by
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hsum := Perm.sum_cycleType (Equiv.neg (ZMod n))
  rw [hm, Multiset.sum_replicate, hcard, smul_eq_mul] at hsum
  have hmj : m + 1 = j := by omega
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType, hcard, hm, Multiset.card_replicate, hmj,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

end MO350238

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  rw [Subgroup.closure_le]
  have hadd := MO350238.sign_add n hn
  constructor
  · intro h
    have ha : Equiv.addRight (1 : ZMod n) ∈ alternatingGroup (ZMod n) := h (by simp)
    have hb : Equiv.neg (ZMod n) ∈ alternatingGroup (ZMod n) := h (by simp)
    rw [Equiv.Perm.mem_alternatingGroup] at ha hb
    rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
    · rw [hadd, hj, pow_mul, neg_one_sq, one_pow] at ha
      exact absurd ha (by decide)
    · rw [MO350238.sign_neg n j hj hn] at hb
      rcases Nat.even_or_odd j with hev | hod
      · obtain ⟨i, hi⟩ := hev
        omega
      · rw [hod.neg_one_pow] at hb
        exact absurd hb (by decide)
  · intro h4
    have hj : n = 2 * (n / 2) + 1 := by omega
    intro σ hσ
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    rcases hσ with rfl | rfl
    · rw [hadd]
      have hodd : Odd n := ⟨n / 2, hj⟩
      rw [hodd.neg_one_pow, neg_neg]
    · rw [MO350238.sign_neg n (n / 2) hj hn]
      have hev : Even (n / 2) := ⟨n / 4, by omega⟩
      exact hev.neg_one_pow
