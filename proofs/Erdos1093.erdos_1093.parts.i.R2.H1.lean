import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R2

namespace A8E1093R2

open Finset

lemma bound (k n : ℕ) (hdef : Erdos1093.deficiency n k = 1)
    (hch : ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p) : n ≤ k.factorial + k := by
  unfold Erdos1093.deficiency at hdef
  rw [Finset.card_eq_one] at hdef
  obtain ⟨i, hs⟩ := hdef
  have hi : i ∈ ({i} : Finset ℕ) := Finset.mem_singleton_self i
  rw [← hs, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hik, hsm⟩ := hi
  rw [Nat.mem_smoothNumbers'] at hsm
  have hcop : Nat.Coprime (n - i) (Nat.choose n k) := by
    refine Nat.coprime_of_dvd' fun p hp hpm hpc => ?_
    have h1 := hsm p hp hpm
    have h2 := hch p hp hpc
    omega
  have hdvd : n - i ∣ k.factorial * Nat.choose n k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hik)
  have hd : n - i ∣ k.factorial := hcop.dvd_of_dvd_mul_right hdvd
  have hle : n - i ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) hd
  omega

theorem main : OMA.R_Erdos1093_erdos_1093_parts_i_R2.H1 := by
  intro k
  apply (Set.finite_Iic (k.factorial + k)).subset
  rintro n ⟨_, hdef, hch⟩
  exact bound k n hdef hch

end A8E1093R2

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_i_R2.H1 := A8E1093R2.main
