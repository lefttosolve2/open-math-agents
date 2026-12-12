import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R2.H1: a divisor of a product of distinct primes is the product over a subset, by induction on the set
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro z _ hz
    rw [Finset.prod_empty] at hz
    refine ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, ?_⟩
    rw [Finset.prod_empty]
    exact Nat.dvd_one.1 hz
  | insert p U' hp ih =>
    intro z hU hz
    rw [Finset.prod_insert hp] at hz
    have hpp : p.Prime := hU p (Finset.mem_insert_self p U')
    have hU' : ∀ q ∈ U', q.Prime := fun q hq => hU q (Finset.mem_insert_of_mem hq)
    by_cases hpz : p ∣ z
    · obtain ⟨z', rfl⟩ := hpz
      have hz' : z' ∣ ∏ q ∈ U', q := Nat.dvd_of_mul_dvd_mul_left hpp.pos hz
      obtain ⟨V, W, hd, hu, hv⟩ := ih z' hU' hz'
      have hpV : p ∉ V := fun h => hp (by rw [hu]; exact Finset.mem_union_left W h)
      have hpW : p ∉ W := fun h => hp (by rw [hu]; exact Finset.mem_union_right V h)
      refine ⟨insert p V, W, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_insert_left]; exact ⟨hpW, hd⟩
      · rw [hu, Finset.insert_union]
      · rw [Finset.prod_insert hpV, ← hv]
    · have hcop : Nat.Coprime z p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpz)
      have hz' : z ∣ ∏ q ∈ U', q := hcop.dvd_of_dvd_mul_left hz
      obtain ⟨V, W, hd, hu, hv⟩ := ih z hU' hz'
      have hpV : p ∉ V := fun h => hp (by rw [hu]; exact Finset.mem_union_left W h)
      refine ⟨V, insert p W, ?_, ?_, hv⟩
      · rw [Finset.disjoint_insert_right]; exact ⟨hpV, hd⟩
      · rw [hu, Finset.union_insert]
