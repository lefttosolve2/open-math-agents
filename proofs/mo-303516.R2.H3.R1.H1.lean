import OMAReductions.R_mo_303516_R2_H3_R1

open Finset

theorem OMA.solution : OMA.R_mo_303516_R2_H3_R1.H1 := by
  intro N L large odd small
  obtain ⟨k,x,eq,sf⟩ := Nat.sq_mul_squarefree N
  have dk : k ∣ N := ⟨x^2,by rw [mul_comm];exact eq.symm⟩
  have sub : k.primeFactors ⊆ (range (L+1)).filter Nat.Prime := by
    intro p h
    have pr := Nat.prime_of_mem_primeFactors h
    have le := small p pr ((Nat.dvd_of_mem_primeFactors h).trans dk)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩
  have prod := Finset.prod_dvd_prod_of_subset _ _ (fun z => z) sub
  rw [Nat.prod_primeFactors_of_squarefree sf] at prod
  have hx : Odd x := odd.of_dvd_nat (by
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  have sq : x^2%8 = 1 := by
    have := Nat.odd_iff.mp hx
    rw [pow_two,Nat.mul_mod]
    rcases (show x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 by omega) with h|h|h|h <;> rw [h]
  obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd (by omega : N≠1)
  refine ⟨k,x,q,eq.symm.trans (mul_comm _ _),prod,?_,pr,?_,small q pr d,d⟩
  · rw [← eq,Nat.mul_mod,sq,one_mul,Nat.mod_mod]
  · rintro rfl
    exact odd.not_two_dvd_nat d
