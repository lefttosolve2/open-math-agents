import OMAStatements.S_mo_154939

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ h₁ h₂ heq
    have hEven : Even (2 * k) := ⟨k, two_mul k⟩
    have signCycles (c : Equiv.Perm (Fin (2 * k))) (hc : c.cycleType = {2 * k}) :
        Equiv.Perm.sign c = -1 := by
      rw [Equiv.Perm.sign_of_cycleType', hc]
      simp [hEven.neg_one_pow]
    have hsign : Equiv.Perm.sign σ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType', hσ, Multiset.map_replicate, Multiset.prod_replicate]
      simpa using hk.neg_one_pow (α := ℤˣ)
    have h := congrArg Equiv.Perm.sign heq
    rw [map_mul, signCycles c₁ h₁, signCycles c₂ h₂, hsign, neg_mul_neg, one_mul] at h
    exact (by decide : (1 : ℤˣ) ≠ -1) h
  · decide +kernel
