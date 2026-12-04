import OMAReductions.R_oeis_a000961_R2_H2_R1

-- Target: oeis-a000961.R2.H2.R1.H2
theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ hT
  have key : ∀ U : Finset ℕ, (∀ r ∈ U, 1 ≤ r) →
      (∏ r ∈ U, (r : ℤ)) ≤ (∏ r ∈ U, ((r : ℤ) - 1)) + ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ) := by
    intro U
    refine Finset.induction_on U ?_ ?_
    · intro _; simp
    · intro s U hs ih h
      have h1 := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
      have hs1 : (1:ℤ) ≤ s := by exact_mod_cast h s (Finset.mem_insert_self s U)
      rw [Finset.prod_insert hs, Finset.prod_insert hs, Finset.sum_insert hs, Finset.erase_insert hs]
      have hsum : ∑ r ∈ U, ∏ q ∈ (insert s U).erase r, (q : ℤ)
          = (s : ℤ) * ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : s ≠ r := fun e => hs (e ▸ hr)
        rw [Finset.erase_insert_of_ne hne,
          Finset.prod_insert (fun hm => hs (Finset.mem_of_mem_erase hm))]
      rw [hsum]
      have hE : 0 ≤ ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ) :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
      nlinarith
  exact key T fun r hr => (hT r hr).1.one_le
