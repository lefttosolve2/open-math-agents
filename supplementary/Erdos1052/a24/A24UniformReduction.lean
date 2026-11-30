import A24DistinctWitnesses
import A24UniformGuard
import A24InitialInventory

namespace Erdos1052.Fifth73.Search
set_option maxRecDepth 8192

theorem may_of_witness {i : Fin 5} {q : ℕ} (h : witnessFor i q) : mayWitness i q=true := by
  rcases h with ⟨j,hj,rfl⟩ | ⟨big,out,own,_⟩
  · simp [mayWitness,lowWitness_tagged i j hj]
  · have pos : 0 < seed i^131072 := Nat.pow_pos ((by decide : ∀ i, 0 < seed i) i)
    have mod : seed i^131072 % q=1 := by
      calc
        _ = ((seed i^131072-1)+1)%q := by rw [Nat.sub_add_cancel pos]
        _ = 1 := by
          rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd own]
          simp [Nat.mod_eq_of_lt (by omega : 1 < q)]
    have sq : PrivateFactor.squareIter q (seed i) 17=1 := by
      rw [PrivateFactor.squareIter_correct]
      exact mod
    simp [mayWitness,big,out,sq]

theorem actual_representatives {n : ℕ} (c : Case n) : HasRepresentatives n := by
  obtain ⟨f,inj,entry⟩ := five_separate_witnesses c
  refine ⟨f,inj,fun i => ?_⟩
  obtain ⟨mem,details,floor⟩ := entry i
  have min := (by decide : ∀ i, 2 < witnessFloor i) i
  exact ⟨mem,by omega,may_of_witness details⟩

theorem uniform_realization {n : ℕ} (c : Case n) :
    Remainder n uniformStart (firstRemaining n) ∧ Inventory n uniformData uniformStart (firstRemaining n) := by
  have h := first_remainder c
  have inv := first_inventory c
  refine ⟨⟨h.subset,h.previous,?_,h.residual,h.supply⟩,?_⟩
  · intro p hp
    change 0 ≤ _
    exact Nat.zero_le _
  · exact ⟨by simp [uniformData],inv.supplied,inv.coverage,inv.available,inv.fixed,
      inv.fixedPrime,Nat.zero_le _⟩

theorem uniform_witness_keeps_branch {n : ℕ} (c : Case n) : checkUniform=false := by
  obtain ⟨h,inv⟩ := uniform_realization c
  exact visitGuarded_preserves c uniformData rejectsMissing
    (missing_permitted (actual_representatives c)) 26 uniformStart primes101 _ h inv

theorem exclusion_of_uniform_checked (closed : checkUniform=true) : ExclusionAt24 := by
  rintro ⟨n,h,a,e,five⟩
  have c : Case n := ⟨h,a,e,five⟩
  exact Bool.false_ne_true ((uniform_witness_keeps_branch c).symm.trans closed)
end Erdos1052.Fifth73.Search
