import OMAStatements.S_mo_369751

namespace OMA.Helpers

theorem mo369751_coprime (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (hd : Disjoint S T) : Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ T, p) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  have hpq : p ≠ q := fun e => Finset.disjoint_left.mp hd hp (e ▸ hq)
  exact (Nat.coprime_primes (hS p hp) (hT q hq)).mpr hpq

theorem mo369751_main (n : ℕ) (U V : Finset ℕ) (hU : U ⊆ n.primeFactors)
    (hV : V ⊆ n.primeFactors) :
    (∏ p ∈ symmDiff U V, p) =
      (∏ p ∈ U, p) * (∏ p ∈ V, p) / Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) ^ 2 ∧
    (∏ p ∈ U ∩ V, p) = Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) := by
  have hpU : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hU hp)
  have hpV : ∀ p ∈ V, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hV hp)
  set x := ∏ p ∈ U \ V, p with hx
  set y := ∏ p ∈ V \ U, p with hy
  set z := ∏ p ∈ U ∩ V, p with hz
  have hA : ∏ p ∈ U, p = x * z := by
    rw [hx, hz, mul_comm, Finset.prod_inter_mul_prod_sdiff]
  have hB : ∏ p ∈ V, p = y * z := by
    rw [hy, hz, mul_comm, Finset.inter_comm, Finset.prod_inter_mul_prod_sdiff]
  have hxy : Nat.Coprime x y :=
    mo369751_coprime _ _ (fun p hp => hpU p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => hpV p (Finset.mem_sdiff.mp hp).1) disjoint_sdiff_sdiff
  have hg : Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) = z := by
    rw [hA, hB, Nat.gcd_mul_right, hxy.gcd_eq_one, one_mul]
  have hz0 : 0 < z := Finset.prod_pos fun p hp =>
    (hpU p (Finset.mem_inter.mp hp).1).pos
  refine ⟨?_, hg.symm⟩
  rw [hg, hA, hB, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff, ← hx, ← hy]
  rw [show x * z * (y * z) = x * y * z ^ 2 by ring]
  rw [Nat.mul_div_cancel _ (by positivity)]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  exact OMA.Helpers.mo369751_main n U V hU hV
