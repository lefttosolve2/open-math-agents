import OMAStatements.S_mo_245434

-- Problem: I = mI, Nakayama and perfect rings (MathOverflow 245434)
-- Upstream: formal-conjectures statements/mo-245434.lean (declaration OMA.S_mo_245434.main)
-- Credit: @yhay81
-- Nakayama's lemma with m = Jacobson radical. For a prime P of a perfect ring: x = y^p with
-- y ∈ P, so x = y * y^(p-1) ∈ P * P. Then P = P * P ≤ m * P ≤ P.

namespace OMA.P245434

theorem idem (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] [PerfectRing R p]
    (P : Ideal R) (hP : P.IsPrime) : P * P = P := by
  refine le_antisymm Ideal.mul_le_left fun x hx => ?_
  obtain ⟨y, rfl⟩ := (PerfectRing.bijective_frobenius (R := R) (p := p)).2 x
  have hy : y ∈ P := hP.mem_of_pow_mem p hx
  have h1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  have hyp : y ^ (p - 1) ∈ P := P.pow_mem_of_mem hy _ (by omega)
  have : y ^ p = y * y ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    have := hp.out.two_le
    omega
  show y ^ p ∈ P * P
  rw [this]
  exact Ideal.mul_mem_mul hy hyp

end OMA.P245434

open OMA.P245434 in
theorem OMA.solution : type_of% @OMA.S_mo_245434.main := by
  refine ⟨?_, fun R _ p _ _ _ P hP => idem R p P hP, ?_⟩
  · intro R _ _ I hI h
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) I hI
      (le_of_eq h) ?_
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  · intro R _ _ p _ _ _ P hP
    refine le_antisymm Ideal.mul_le_right ?_
    calc P = P * P := (idem R p P hP).symm
      _ ≤ IsLocalRing.maximalIdeal R * P :=
          Ideal.mul_mono_left (IsLocalRing.le_maximalIdeal hP.ne_top)
