import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @NathanNT
open Finset

-- Only one factor of the squarefree product can contribute a copy of three.
private lemma prime_product (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization 3 ≤ 1 := by
  rw [Nat.factorization_prod_apply (fun p hp => (pr p hp).ne_zero)]
  rw [sum_congr rfl (g := fun p : ℕ => if p = 3 then 1 else 0) (by
    intro p hp
    rw [(pr p hp).factorization, Finsupp.single_apply])]
  by_cases h : 3 ∈ S <;> simp [h]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c a U S hc hp bal
  have nc : c ≠ 0 := by obtain ⟨k, rfl⟩ := hc; omega
  have prod_ne : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have shifts : ∀ p ∈ S, 1 + p ≠ 0 := by intros; omega
  have div : (∏ p ∈ S, (1 + p)) ∣ 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    rw [← bal]
    exact dvd_mul_left _ _
  calc
    _ = ∑ _p ∈ S.filter (fun p => 3 ∣ 1 + p), 1 := by simp
    _ ≤ ∑ p ∈ S.filter (fun p => 3 ∣ 1 + p), (1 + p).factorization 3 := by
      refine sum_le_sum ?_
      intro p h
      obtain ⟨hs, hd⟩ := mem_filter.mp h
      exact Nat.prime_three.factorization_pos_of_dvd (shifts p hs) hd
    _ ≤ ∑ p ∈ S, (1 + p).factorization 3 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (∏ p ∈ S, (1 + p)).factorization 3 := (Nat.factorization_prod_apply shifts).symm
    _ ≤ (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 3 :=
      (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr shifts)
        (mul_ne_zero (by positivity) prod_ne)).mpr div 3
    _ ≤ c.factorization 3 + 1 := by
      rw [Nat.factorization_mul (by positivity) prod_ne,
        Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by positivity),
        Nat.factorization_mul (by positivity) nc, Nat.prime_two.factorization_pow,
        Nat.prime_two.factorization]
      simpa [Finsupp.single_apply] using Nat.add_le_add_left (prime_product S hp) (c.factorization 3)
