import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1
import Mathlib

/-!
# Exploiting the `[58, 64]` Even-Parity Squarefree Desert in Goldbach's Singular Series

For every `m` with `25000 < m ≤ 31687` (`13,374` consecutive even integers `50002 ≤ 2m ≤ 63374`),
the Bombieri–Vinogradov divisor cutoff `D(m) = Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))`
lies in `[58, 64]`. Every integer `d ∈ [58, 64]` is either even (`58, 60, 62, 64`, hence not coprime
to `2m`), prime (`59, 61`, hence odd `cardFactors`), or `63 = 3^2 * 7` (not squarefree). Thus the
even-parity squarefree sum up to `D(m)` equals the fixed sum up to `57`, while the odd-parity sum
up to `D(m)` dominates the sum up to `57`.

* `H1`: fixed-cutoff `Icc 2 57` singular-series bound across `25000 < m ≤ 31687`.
* `H2`: remaining range `31687 < m` (`D(m) ≥ 65`).
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1

open Finset

/-- Fixed-cutoff `57` singular-series bound across the `[58, 64]` desert (`25000 < m ≤ 31687`). -/
def H1 : Prop :=
  ∀ m : ℕ, 25000 < m → m ≤ 31687 →
    1 + ∑ d ∈ ((Finset.Icc 2 57).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 57).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

/-- Remaining singular-series bound above `m = 31687` (`D(m) ≥ 65`). -/
def H2 : Prop :=
  ∀ m : ℕ, 31687 < m →
    1 + ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

section Helpers

private lemma sqrt_bounds {n a b : ℕ} (ha : a * a ≤ n) (hb : n < (b + 1) * (b + 1)) :
    a ≤ Nat.sqrt n ∧ Nat.sqrt n ≤ b := by
  refine ⟨Nat.le_sqrt.mpr ha, ?_⟩
  by_contra! hgt
  have hle : (b + 1) * (b + 1) ≤ n := Nat.le_sqrt.mp hgt
  omega

private lemma cutoff_in_desert {m : ℕ} (hlo : 25000 < m) (hhi : m ≤ 31687) :
    58 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ∧
    Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ≤ 64 := by
  by_cases hmid : m ≤ 25312
  · have hs1 : 223 ≤ Nat.sqrt (2 * m) ∧ Nat.sqrt (2 * m) ≤ 224 :=
      sqrt_bounds (by omega) (by omega)
    have hs2 : 14 ≤ Nat.sqrt (Nat.sqrt (2 * m)) ∧ Nat.sqrt (Nat.sqrt (2 * m)) ≤ 14 :=
      sqrt_bounds (by omega) (by omega)
    have hq : Nat.sqrt (Nat.sqrt (2 * m)) = 14 := by omega
    rw [hq]
    exact sqrt_bounds (by omega) (by omega)
  · have hs1 : 225 ≤ Nat.sqrt (2 * m) ∧ Nat.sqrt (2 * m) ≤ 255 :=
      sqrt_bounds (by omega) (by omega)
    have hs2 : 15 ≤ Nat.sqrt (Nat.sqrt (2 * m)) ∧ Nat.sqrt (Nat.sqrt (2 * m)) ≤ 15 :=
      sqrt_bounds (by omega) (by omega)
    have hq : Nat.sqrt (Nat.sqrt (2 * m)) = 15 := by omega
    rw [hq]
    exact sqrt_bounds (by omega) (by omega)

private lemma not_coprime_two_mul_of_even {d m : ℕ} (hd : 2 ∣ d) : ¬ Nat.Coprime d (2 * m) := by
  intro hc
  have hg : 2 ∣ Nat.gcd d (2 * m) := Nat.dvd_gcd hd (dvd_mul_right 2 m)
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hg
  omega

private lemma desert_even_filter_eq {m D : ℕ} (h58 : 58 ≤ D) (h64 : D ≤ 64) :
    ((Finset.Icc 2 D).filter
      (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)) =
    ((Finset.Icc 2 57).filter
      (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd2, hdD⟩, hcop, hsf, hpar⟩
    refine ⟨⟨hd2, ?_⟩, hcop, hsf, hpar⟩
    by_contra! hgt
    have hd_hi : d ≤ 64 := by omega
    interval_cases d
    · exact not_coprime_two_mul_of_even (by decide) hcop
    · have hc59 : ArithmeticFunction.cardFactors 59 = 1 :=
        ArithmeticFunction.cardFactors_apply_prime (by decide)
      omega
    · exact not_coprime_two_mul_of_even (by decide) hcop
    · have hc61 : ArithmeticFunction.cardFactors 61 = 1 :=
        ArithmeticFunction.cardFactors_apply_prime (by decide)
      omega
    · exact not_coprime_two_mul_of_even (by decide) hcop
    · have hu : IsUnit (3 : ℕ) := hsf 3 (by decide)
      exact absurd (Nat.isUnit_iff.mp hu) (by decide)
    · exact not_coprime_two_mul_of_even (by decide) hcop
  · rintro ⟨⟨hd2, hd57⟩, hcop, hsf, hpar⟩
    exact ⟨⟨hd2, by omega⟩, hcop, hsf, hpar⟩

end Helpers

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 31687
  · set D : ℕ := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
    obtain ⟨h58, h64⟩ := cutoff_in_desert hm hle
    have heven := desert_even_filter_eq (m := m) h58 h64
    have hodd_le :
        ∑ d ∈ ((Finset.Icc 2 57).filter
            (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
          Real.log (d : ℝ) / (Nat.totient d : ℝ) ≤
        ∑ d ∈ ((Finset.Icc 2 D).filter
            (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
          Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        exact ⟨⟨hd.1.1, by omega⟩, hd.2⟩
      · intro d hd _
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
        positivity
    have hbase := h1 m hm hle
    change 1 + ∑ d ∈ ((Finset.Icc 2 D).filter _), _ < ∑ d ∈ ((Finset.Icc 2 D).filter _), _
    rw [heven]
    linarith
  · exact h2 m (by omega)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1
