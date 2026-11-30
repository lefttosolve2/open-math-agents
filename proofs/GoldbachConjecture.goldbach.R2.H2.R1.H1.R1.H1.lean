import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1
import Mathlib

/-!
The term d = 1 contributes nothing because log 1 = 0, non-squarefree d are annihilated by the
Moebius function, and for squarefree d the Moebius value is the parity sign of the number of
prime factors. So the Moebius-weighted sum is the even-parity sum minus the odd-parity sum.
-/

namespace GoldbachParityBridge

open ArithmeticFunction

theorem key (n D : ℕ) :
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n),
        (moebius d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) =
      ∑ d ∈ (Finset.Icc 2 D).filter
          (fun d => Nat.Coprime d n ∧ Squarefree d ∧ cardFactors d % 2 = 0),
        Real.log (d : ℝ) / (Nat.totient d : ℝ) -
      ∑ d ∈ (Finset.Icc 2 D).filter
          (fun d => Nat.Coprime d n ∧ Squarefree d ∧ cardFactors d % 2 = 1),
        Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
  have hE : (Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d n ∧ Squarefree d ∧ cardFactors d % 2 = 0) =
      ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d n)).filter
        (fun d => 2 ≤ d ∧ Squarefree d ∧ cardFactors d % 2 = 0) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hD⟩, hc, hs, hp⟩
      exact ⟨⟨⟨by omega, hD⟩, hc⟩, h2, hs, hp⟩
    · rintro ⟨⟨⟨_, hD⟩, hc⟩, h2, hs, hp⟩
      exact ⟨⟨h2, hD⟩, hc, hs, hp⟩
  have hO : (Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d n ∧ Squarefree d ∧ cardFactors d % 2 = 1) =
      ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d n)).filter
        (fun d => 2 ≤ d ∧ Squarefree d ∧ cardFactors d % 2 = 1) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hD⟩, hc, hs, hp⟩
      exact ⟨⟨⟨by omega, hD⟩, hc⟩, h2, hs, hp⟩
    · rintro ⟨⟨⟨_, hD⟩, hc⟩, h2, hs, hp⟩
      exact ⟨⟨h2, hD⟩, hc, hs, hp⟩
  rw [hE, hO, Finset.sum_filter (fun d => 2 ≤ d ∧ Squarefree d ∧ cardFactors d % 2 = 0),
    Finset.sum_filter (fun d => 2 ≤ d ∧ Squarefree d ∧ cardFactors d % 2 = 1),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  by_cases h2 : 2 ≤ d
  · by_cases hs : Squarefree d
    · rw [moebius_apply_of_squarefree hs]
      rcases Nat.mod_two_eq_zero_or_one (cardFactors d) with h | h
      · have he : Even (cardFactors d) := Nat.even_iff.mpr h
        simp [h2, hs, h, he.neg_one_pow]
      · have ho : Odd (cardFactors d) := Nat.odd_iff.mpr h
        simp [h2, hs, h, ho.neg_one_pow]
        try ring
    · simp [moebius_eq_zero_of_not_squarefree hs, hs]
  · have h1 : d = 1 := by omega
    subst h1
    simp

end GoldbachParityBridge

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H1 := by
  intro h n hn he
  obtain ⟨m, hm⟩ := he
  have hnm : n = 2 * m := by omega
  subst hnm
  rw [GoldbachParityBridge.key]
  have := h m (by omega)
  linarith
