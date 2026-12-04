import OMAReductions.R_oeis_a293555_R1
import Mathlib

open OMA.S_oeis_a293555

theorem OMA.solution : OMA.R_oeis_a293555_R1.H1 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · first
      | simp [A010846, A243822]
      | decide
      | rfl
  have hn0 : n ≠ 0 := hn.ne'
  have hrad : ∀ k, rad k ∣ n ↔ k.primeFactors ⊆ n.primeFactors := fun k =>
    Nat.prod_primeFactors_dvd_iff hn0
  unfold A010846 A243822
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union,
      Nat.mem_divisors, hrad]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hd : k ∣ n
      · exact Or.inr ⟨hd, hn0⟩
      · left
        refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3, hd⟩
        rintro rfl
        exact hd dvd_rfl
    · rintro (⟨⟨h1, h2⟩, h3, _⟩ | ⟨hd, _⟩)
      · exact ⟨⟨h1, h2.le⟩, h3⟩
      · exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩,
          Nat.primeFactors_mono hd hn0⟩
  · rw [Finset.disjoint_left]
    intro k hk hk'
    rw [Finset.mem_filter] at hk
    exact hk.2.2 (Nat.dvd_of_mem_divisors hk')
