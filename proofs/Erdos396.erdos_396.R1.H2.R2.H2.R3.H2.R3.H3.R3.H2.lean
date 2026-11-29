import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
# Scratch proofs for Erdos396.R1.H2.R1.H2.R2.H2.R3 H1 and H2
-/

namespace Scratch396R1H2R1H2R2H2R3

open scoped BigOperators

theorem h1 :
    ∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0 := by
  intro m p hm hp hlt
  have hnot : ∀ w : ℕ, w ≤ 9 → ¬ p ∣ m.descFactorial w := by
    intro w hw
    induction w with
    | zero => simpa using hp.not_dvd_one
    | succ w ih =>
      rw [Nat.descFactorial_succ]
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · have hpos : 0 < m - w := by omega
        have hle := Nat.le_of_dvd hpos h1
        omega
      · exact ih (by omega) h2
  exact Nat.factorization_eq_zero_of_not_dvd (hnot 9 le_rfl)

theorem h2 :
    ∀ m p : ℕ, 9 ≤ m → p.Prime → 17 < p →
      (m.descFactorial 9).factorization p =
        ∑ i ∈ Finset.range 9, (m - i).factorization p ∧
      ∃ i < 9, (m.descFactorial 9).factorization p = (m - i).factorization p := by
  intro m p hm hp h17
  have hprod_eq : ∀ w : ℕ, w ≤ 9 →
      m.descFactorial w = ∏ i ∈ Finset.range w, (m - i) := by
    intro w _
    induction w with
    | zero => simp
    | succ w ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih (by omega), mul_comm]
  have hsum : (m.descFactorial 9).factorization p =
      ∑ i ∈ Finset.range 9, (m - i).factorization p := by
    rw [hprod_eq 9 le_rfl,
      Nat.factorization_prod (g := fun i => m - i) (fun i hi => by
        have := Finset.mem_range.mp hi; omega),
      Finsupp.finsetSum_apply]
  refine ⟨hsum, ?_⟩
  by_cases hex : ∃ i ∈ Finset.range 9, p ∣ m - i
  · obtain ⟨i₀, hi₀, hdvd₀⟩ := hex
    have hi₀lt : i₀ < 9 := Finset.mem_range.mp hi₀
    refine ⟨i₀, hi₀lt, ?_⟩
    rw [hsum]
    have hother : ∀ i ∈ Finset.range 9, i ≠ i₀ → (m - i).factorization p = 0 := by
      intro i hi hne
      have hilt : i < 9 := Finset.mem_range.mp hi
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvdi
      have hdiff : p ∣ (if i < i₀ then i₀ - i else i - i₀) := by
        split_ifs with hlt
        · have heq : (m - i₀) + (i₀ - i) = m - i := by omega
          exact (Nat.dvd_add_right hdvd₀).mp (heq.symm ▸ hdvdi)
        · have heq : (m - i) + (i - i₀) = m - i₀ := by omega
          exact (Nat.dvd_add_right hdvdi).mp (heq.symm ▸ hdvd₀)
      have hpos : 0 < (if i < i₀ then i₀ - i else i - i₀) := by split_ifs <;> omega
      have hle := Nat.le_of_dvd hpos hdiff
      split_ifs at hle <;> omega
    rw [Finset.sum_eq_single i₀ hother (fun h => absurd hi₀ h)]
  · push Not at hex
    refine ⟨0, by decide, ?_⟩
    rw [hsum]
    have hall0 : ∀ i ∈ Finset.range 9, (m - i).factorization p = 0 := fun i hi =>
      Nat.factorization_eq_zero_of_not_dvd (hex i hi)
    rw [Finset.sum_eq_zero hall0, hall0 0 (Finset.mem_range.mpr (by decide))]

end Scratch396R1H2R1H2R2H2R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3.H2 := Scratch396R1H2R1H2R2H2R3.h1
