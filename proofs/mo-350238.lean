import OMAStatements.S_mo_350238

-- Problem: How to (easily) obtain the splitting field for dihedral extensions
-- Upstream: formal-conjectures statements/mo-350238.lean:0 (declaration OMA.S_mo_350238.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- The rotation `x ↦ x + 1` on `ZMod (m+1)` is an `(m+1)`-cycle, of sign `(-1)^m`. -/
theorem OMA.sign_rot (m : ℕ) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod (m + 1))) = (-1) ^ m := by
  have h : (Equiv.addRight (1 : ZMod (m + 1))) = (finRotate (m + 1) : Equiv.Perm (Fin (m + 1))) :=
    Equiv.ext (fun x => (finRotate_apply x).symm)
  rw [h]
  exact sign_finRotate (m + 1)

/-- Negation on `ZMod (2k+1)` is a product of `k` transpositions. -/
theorem OMA.sign_neg (k : ℕ) (hk : 1 ≤ k) :
    Equiv.Perm.sign (Equiv.neg (ZMod (2 * k + 1))) = (-1) ^ k := by
  set σ : Equiv.Perm (ZMod (2 * k + 1)) := Equiv.neg (ZMod (2 * k + 1)) with hσ
  have hsupp : σ.support = Finset.univ.erase 0 := by
    ext x
    simp only [Equiv.Perm.mem_support, hσ, Equiv.neg_apply, Finset.mem_erase, Finset.mem_univ,
      and_true, ne_eq]
    rw [ZMod.neg_eq_self_iff]
    constructor
    · intro h h0
      exact h (Or.inl h0)
    · intro h h'
      rcases h' with h' | h'
      · exact h h'
      · omega
  have hcard : σ.support.card = 2 * k := by
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hsq : σ ^ 2 = 1 := by
    ext x
    simp [hσ, pow_two]
  have hne : σ ≠ 1 := by
    intro h1
    rw [h1, Equiv.Perm.support_one, Finset.card_empty] at hcard
    omega
  have hord : orderOf σ = 2 := orderOf_eq_prime hsq hne
  obtain ⟨j, hj⟩ := Equiv.Perm.cycleType_prime_order (σ := σ) (by rw [hord]; exact Nat.prime_two)
  rw [hord] at hj
  have hsum := Equiv.Perm.sum_cycleType σ
  rw [hj, Multiset.sum_replicate, hcard] at hsum
  have hjk : j + 1 = k := by
    simp only [smul_eq_mul] at hsum
    omega
  rw [Equiv.Perm.sign_of_cycleType, hj, hjk]
  simp
  rw [pow_add, Even.neg_one_pow ⟨k, by ring⟩, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  simp only [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
  have hu : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : Odd m := by
      rcases he with ⟨a, ha⟩
      exact ⟨a - 1, by omega⟩
    rw [OMA.sign_rot, hm.neg_one_pow]
    constructor
    · intro h
      exact absurd h.1 hu
    · intro h
      rcases he with ⟨a, ha⟩
      omega
  · obtain ⟨k, rfl⟩ := ho
    have h1 := OMA.sign_rot (2 * k)
    rw [h1, OMA.sign_neg k (by omega), neg_one_pow_eq_one_iff_even hu,
      neg_one_pow_eq_one_iff_even hu]
    constructor
    · rintro ⟨_, a, ha⟩
      omega
    · intro h
      exact ⟨⟨k, by ring⟩, ⟨k / 2, by omega⟩⟩
