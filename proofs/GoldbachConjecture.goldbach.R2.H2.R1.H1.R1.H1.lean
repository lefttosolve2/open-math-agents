import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1
import Mathlib

/-!
# Möbius-Parity Equivalence for the Truncated Goldbach Singular Series

Unconditionally proves `OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H1`: writing `n = 2 * m`
(`25000 < m`), dropping `d = 1` (`log 1 = 0`) and non-squarefree `d` (`μ(d) = 0`), and partitioning
squarefree coprime divisors by `cardFactors d % 2` identifies `-∑ μ(d) log d / φ(d)` with the
difference between odd-parity and even-parity sums.
-/

namespace OMA.GoldbachSingularParity

open Finset

private lemma moebius_cast_even {d : ℕ} (hsf : Squarefree d)
    (he : ArithmeticFunction.cardFactors d % 2 = 0) :
    (ArithmeticFunction.moebius d : ℝ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
  have hk : Even (ArithmeticFunction.cardFactors d) := Nat.even_iff.mpr he
  rw [hk.neg_one_pow]
  norm_num

private lemma moebius_cast_odd {d : ℕ} (hsf : Squarefree d)
    (ho : ArithmeticFunction.cardFactors d % 2 = 1) :
    (ArithmeticFunction.moebius d : ℝ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
  have hk : Odd (ArithmeticFunction.cardFactors d) := Nat.odd_iff.mpr ho
  rw [hk.neg_one_pow]
  norm_num

end OMA.GoldbachSingularParity

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H1 := by
  intro h m_all hm50000 heven
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  have hm : 25000 < m := by omega
  have hmain := h m hm
  set D : ℕ := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
  set f : ℕ → ℝ := fun d =>
    (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)
  set g : ℕ → ℝ := fun d => Real.log (d : ℝ) / (Nat.totient d : ℝ)
  set S1 : Finset ℕ := (Finset.Icc 1 D).filter (fun d => Nat.Coprime d (2 * m))
  set S2 : Finset ℕ := (Finset.Icc 2 D).filter (fun d => Nat.Coprime d (2 * m))
  set Ssf : Finset ℕ := (Finset.Icc 2 D).filter (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d)
  set Seven : Finset ℕ := (Finset.Icc 2 D).filter
    (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)
  set Sodd : Finset ℕ := (Finset.Icc 2 D).filter
    (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)
  have h12 : ∑ d ∈ S1, f d = ∑ d ∈ S2, f d := by
    symm
    apply Finset.sum_subset
    · intro d hd
      simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨⟨by omega, hd.1.2⟩, hd.2⟩
    · intro d hd1 hd2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at hd1 hd2
      have hd_eq : d = 1 := by omega
      subst hd_eq
      simp [f]
  have h2sf : ∑ d ∈ S2, f d = ∑ d ∈ Ssf, f d := by
    symm
    apply Finset.sum_subset
    · intro d hd
      simp only [S2, Ssf, Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, hd.2.1⟩
    · intro d hd2 hdsf
      simp only [S2, Ssf, Finset.mem_filter] at hd2 hdsf
      have hnot : ¬ Squarefree d := fun hs => hdsf ⟨hd2.1, hd2.2, hs⟩
      simp [f, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot]
  have hsplit : ∑ d ∈ Ssf, f d =
      (∑ d ∈ Ssf.filter (fun d => ArithmeticFunction.cardFactors d % 2 = 0), f d) +
      (∑ d ∈ Ssf.filter (fun d => ¬ ArithmeticFunction.cardFactors d % 2 = 0), f d) :=
    (Finset.sum_filter_add_sum_filter_not Ssf
      (fun d => ArithmeticFunction.cardFactors d % 2 = 0) f).symm
  have hfeven : Ssf.filter (fun d => ArithmeticFunction.cardFactors d % 2 = 0) = Seven := by
    ext d
    simp only [Ssf, Seven, Finset.mem_filter]
    tauto
  have hfodd : Ssf.filter (fun d => ¬ ArithmeticFunction.cardFactors d % 2 = 0) = Sodd := by
    ext d
    simp only [Ssf, Sodd, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hI, hc, hs⟩, hne⟩
      exact ⟨hI, hc, hs, by omega⟩
    · rintro ⟨hI, hc, hs, h1⟩
      exact ⟨⟨hI, hc, hs⟩, by omega⟩
  have hsum_even : ∑ d ∈ Seven, f d = ∑ d ∈ Seven, g d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Seven, Finset.mem_filter] at hd
    simp [f, g, OMA.GoldbachSingularParity.moebius_cast_even hd.2.2.1 hd.2.2.2]
  have hsum_odd : ∑ d ∈ Sodd, f d = -(∑ d ∈ Sodd, g d) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Sodd, Finset.mem_filter] at hd
    simp [f, g, OMA.GoldbachSingularParity.moebius_cast_odd hd.2.2.1 hd.2.2.2, neg_div]
  change (1 : ℝ) < -(∑ d ∈ S1, f d)
  change (1 : ℝ) + (∑ d ∈ Seven, g d) < ∑ d ∈ Sodd, g d at hmain
  rw [h12, h2sf, hsplit, hfeven, hfodd, hsum_even, hsum_odd]
  linarith
