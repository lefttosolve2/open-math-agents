import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Finset

private lemma div_sqrt_bounds {n k a b : ℕ} (hk : 0 < k)
    (ha : a * a * k ≤ n) (hb : n < (b + 1) * (b + 1) * k) :
    a ≤ Nat.sqrt (n / k) ∧ Nat.sqrt (n / k) ≤ b := by
  have h1 : a * a ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr ha
  have h2 : n / k < (b + 1) * (b + 1) := (Nat.div_lt_iff_lt_mul hk).mpr hb
  refine ⟨Nat.le_sqrt.mpr h1, ?_⟩
  by_contra! hgt
  exact not_lt_of_ge (Nat.le_sqrt.mp (Nat.lt_iff_add_one_le.mp hgt)) h2

private lemma sqrt_sqrt_eq {n k : ℕ}
    (ha : (k * k) * (k * k) ≤ n) (hb : n < ((k + 1) * (k + 1)) * ((k + 1) * (k + 1))) :
    Nat.sqrt (Nat.sqrt n) = k := by
  have h1 : k * k ≤ Nat.sqrt n := Nat.le_sqrt.mpr ha
  have h2 : Nat.sqrt n < (k + 1) * (k + 1) := by
    by_contra! hge
    exact not_lt_of_ge (Nat.le_sqrt.mp hge) hb
  have h3 : k ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr h1
  have h4 : Nat.sqrt (Nat.sqrt n) ≤ k := by
    by_contra! hgt
    exact not_lt_of_ge (Nat.le_sqrt.mp (Nat.lt_iff_add_one_le.mp hgt)) h2
  omega

private lemma cutoff_shell1 {m : ℕ} (hlo : 31687 < m) (hhi : m ≤ 50000) :
    64 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ∧
    Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ≤ 76 := by
  by_cases hc1 : m ≤ 32767
  · rw [sqrt_sqrt_eq (k := 15) (by omega) (by omega)]
    exact div_sqrt_bounds (by decide) (by omega) (by omega)
  · by_cases hc2 : m ≤ 41760
    · rw [sqrt_sqrt_eq (k := 16) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)
    · rw [sqrt_sqrt_eq (k := 17) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)

private lemma cutoff_shell2 {m : ℕ} (hlo : 50000 < m) (hhi : m ≤ 79999) :
    76 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ∧
    Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ≤ 91 := by
  by_cases hc1 : m ≤ 52487
  · rw [sqrt_sqrt_eq (k := 17) (by omega) (by omega)]
    exact div_sqrt_bounds (by decide) (by omega) (by omega)
  · by_cases hc2 : m ≤ 65160
    · rw [sqrt_sqrt_eq (k := 18) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)
    · rw [sqrt_sqrt_eq (k := 19) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)

private lemma cutoff_shell3 {m : ℕ} (hlo : 79999 < m) (hhi : m ≤ 125000) :
    89 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ∧
    Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ≤ 106 := by
  by_cases hc1 : m ≤ 97240
  · rw [sqrt_sqrt_eq (k := 20) (by omega) (by omega)]
    exact div_sqrt_bounds (by decide) (by omega) (by omega)
  · by_cases hc2 : m ≤ 117127
    · rw [sqrt_sqrt_eq (k := 21) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)
    · rw [sqrt_sqrt_eq (k := 22) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)

private lemma shell_dominance {m dlo dhi : ℕ}
    (hd : dlo ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ∧
          Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ≤ dhi)
    (hdom : 1 + ∑ d ∈ ((Finset.Icc 2 dhi).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 dlo).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)) :
    1 + ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
  set D := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
  have hev : ∑ d ∈ ((Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) ≤
    ∑ d ∈ ((Finset.Icc 2 dhi).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨hx.1.1, hx.1.2.trans hd.2⟩, hx.2⟩
    · intro x hx _
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))) (Nat.cast_nonneg _)
  have hodd : ∑ d ∈ ((Finset.Icc 2 dlo).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) ≤
    ∑ d ∈ ((Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨hx.1.1, hx.1.2.trans hd.1⟩, hx.2⟩
    · intro x hx _
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))) (Nat.cast_nonneg _)
  linarith

def H1 : Prop :=
  ∀ m : ℕ, 31687 < m → m ≤ 50000 →
    1 + ∑ d ∈ ((Finset.Icc 2 76).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 64).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, 50000 < m → m ≤ 79999 →
    1 + ∑ d ∈ ((Finset.Icc 2 91).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 76).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

def H3 : Prop :=
  ∀ m : ℕ, 79999 < m → m ≤ 125000 →
    1 + ∑ d ∈ ((Finset.Icc 2 106).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 89).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

def H4 : Prop :=
  ∀ m : ℕ, 125000 < m →
    1 + ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m hm
  by_cases hc1 : m ≤ 50000
  · exact shell_dominance (cutoff_shell1 hm hc1) (h1 m hm hc1)
  · by_cases hc2 : m ≤ 79999
    · exact shell_dominance (cutoff_shell2 (by omega) hc2) (h2 m (by omega) hc2)
    · by_cases hc3 : m ≤ 125000
      · exact shell_dominance (cutoff_shell3 (by omega) hc3) (h3 m (by omega) hc3)
      · exact h4 m (by omega)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1
