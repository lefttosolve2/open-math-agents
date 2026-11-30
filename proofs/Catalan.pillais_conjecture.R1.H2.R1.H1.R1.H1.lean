import OMAReductions.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h c hc
  obtain ⟨B, hB⟩ := h c hc
  refine ⟨2 * B + c, ?_⟩
  intro x y m n hx hy hm hn hmp hnp hcop hd1 hd2 hsub
  have heq : x ^ n = y ^ m + c := by omega
  have hcase : (m = 4 ∧ n.Prime ∧ Odd n) ∨ (n = 4 ∧ m.Prime ∧ Odd m) ∨
      (m.Prime ∧ n.Prime ∧ Odd m ∧ Odd n ∧ m ≠ n) := by
    rcases hmp with hmp | hm4 <;> rcases hnp with hnp | hn4
    · right; right
      refine ⟨hmp, hnp, hmp.odd_of_ne_two (by omega), hnp.odd_of_ne_two (by omega), ?_⟩
      intro hmn
      rw [hmn] at hcop
      have hg : Nat.gcd n n = 1 := hcop
      rw [Nat.gcd_self] at hg
      omega
    · right; left
      exact ⟨hn4, hmp, hmp.odd_of_ne_two (by omega)⟩
    · left
      exact ⟨hm4, hnp, hnp.odd_of_ne_two (by omega)⟩
    · exfalso
      subst hm4
      subst hn4
      have hg : Nat.gcd 4 4 = 1 := hcop
      rw [Nat.gcd_self] at hg
      omega
  have hb := hB x y m n (by omega) (by omega) hcase hd1 hd2 heq
  omega
