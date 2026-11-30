import OMAStatements.S_mo_369751

namespace OMA.X_mo_369751

theorem cop (n : ℕ) (U V : Finset ℕ) (hU : U ⊆ n.primeFactors) (hV : V ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ U \ V, p) (∏ p ∈ V \ U, p) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (hU (Finset.mem_sdiff.mp hp).1)
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors (hV (Finset.mem_sdiff.mp hq).1)
  rw [Nat.coprime_primes hp' hq']
  rintro rfl
  exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1

theorem pos (n : ℕ) (U : Finset ℕ) (hU : U ⊆ n.primeFactors) : 0 < ∏ p ∈ U, p :=
  Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (hU hp)).pos)

end OMA.X_mo_369751

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  have e1 := Finset.prod_inter_mul_prod_diff U V (fun p => p)
  have e2 := Finset.prod_inter_mul_prod_diff V U (fun p => p)
  rw [Finset.inter_comm] at e2
  have hc := OMA.X_mo_369751.cop n U V hU hV
  have ha := OMA.X_mo_369751.pos n (U ∩ V) (Finset.inter_subset_left.trans hU)
  set a := ∏ p ∈ U ∩ V, p
  set b := ∏ p ∈ U \ V, p
  set c := ∏ p ∈ V \ U, p
  have hg : Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) = a := by
    rw [← e1, ← e2, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  have hs : (∏ p ∈ symmDiff U V, p) = b * c := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.prod_union disjoint_sdiff_sdiff]
  refine ⟨?_, hg.symm⟩
  rw [hg, hs, ← e1, ← e2]
  rw [show a * b * (a * c) = (b * c) * a ^ 2 by ring, Nat.mul_div_cancel _ (by positivity)]
