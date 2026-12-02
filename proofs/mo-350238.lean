import OMAStatements.S_mo_350238
import Mathlib

/-- The rotation `x ↦ x + 1` of `Fin (m + 1)` has sign `(-1) ^ m`. -/
theorem OMA.rotFin350238 (m : ℕ) :
    Equiv.Perm.sign (Equiv.addRight (1 : Fin (m + 1))) = (-1) ^ m := by
  have h : Equiv.addRight (1 : Fin (m + 1)) = finRotate (m + 1) := by
    refine Equiv.ext fun i => ?_
    rw [finRotate_apply]
    rfl
  rw [h, sign_finRotate]
  simp

/-- The rotation `x ↦ x + 1` of `ZMod (m + 1)` has sign `(-1) ^ m`. -/
theorem OMA.rot350238 (m : ℕ) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod (m + 1))) = (-1) ^ m :=
  OMA.rotFin350238 m

/-- For odd `n ≥ 3`, negation on `ZMod n` is a product of `(n - 1) / 2` transpositions. -/
theorem OMA.neg350238 (n : ℕ) [NeZero n] (hodd : n % 2 = 1) (h3 : 3 ≤ n) :
    ∃ k, Equiv.Perm.sign (Equiv.neg (ZMod n)) = (-1) ^ k ∧ 2 * k + 1 = n := by
  have hne : Equiv.neg (ZMod n) ≠ 1 := by
    intro h
    have h1 := congrArg (fun f : Equiv.Perm (ZMod n) => f 1) h
    simp only [Equiv.neg_apply, Equiv.Perm.coe_one, id_eq] at h1
    rcases (ZMod.neg_eq_self_iff (1 : ZMod n)).1 h1 with h2 | h2
    · have : Fact (1 < n) := ⟨by omega⟩
      exact one_ne_zero h2
    · omega
  have hord : orderOf (Equiv.neg (ZMod n)) = 2 := by
    refine orderOf_eq_prime ?_ hne
    ext x
    simp [pow_two, Equiv.Perm.mul_apply]
  obtain ⟨k, hk⟩ := Equiv.Perm.cycleType_prime_order
    (σ := Equiv.neg (ZMod n)) (by rw [hord]; exact Nat.prime_two)
  rw [hord] at hk
  have hsupp : (Equiv.neg (ZMod n)).support = Finset.univ.erase 0 := by
    ext x
    rw [Equiv.Perm.mem_support, Finset.mem_erase, Equiv.neg_apply]
    constructor
    · intro hx
      refine ⟨fun h0 => hx ?_, Finset.mem_univ _⟩
      rw [h0, neg_zero]
    · rintro ⟨hx, -⟩ hneg
      rcases (ZMod.neg_eq_self_iff x).1 hneg with h2 | h2
      · exact hx h2
      · omega
  have hsum := Equiv.Perm.sum_cycleType (Equiv.neg (ZMod n))
  rw [hk, hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    Multiset.sum_replicate, smul_eq_mul] at hsum
  refine ⟨k + 1, ?_, by omega⟩
  rw [Equiv.Perm.sign_of_cycleType', hk, Multiset.map_replicate, Multiset.prod_replicate]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ h3
  rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  simp only [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [OMA.rot350238, neg_one_pow_eq_one_iff_even (by decide), Nat.even_iff]
  by_cases hodd : (m + 1) % 2 = 1
  · obtain ⟨k, hk, hkn⟩ := OMA.neg350238 (m + 1) hodd h3
    rw [hk, neg_one_pow_eq_one_iff_even (by decide), Nat.even_iff]
    omega
  · constructor
    · rintro ⟨h, -⟩
      omega
    · intro h
      omega
