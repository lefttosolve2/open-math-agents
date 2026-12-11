import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1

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

private lemma cutoff_shell1 {m : ℕ} (hlo : 125000 < m) (hhi : m ≤ 175000) :
    106 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ∧
    Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ≤ 120 := by
  by_cases hc1 : m ≤ 139920
  · rw [sqrt_sqrt_eq (k := 22) (by omega) (by omega)]
    exact div_sqrt_bounds (by decide) (by omega) (by omega)
  · by_cases hc2 : m ≤ 165887
    · rw [sqrt_sqrt_eq (k := 23) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)
    · rw [sqrt_sqrt_eq (k := 24) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)

private lemma cutoff_shell2 {m : ℕ} (hlo : 175000 < m) (hhi : m ≤ 235000) :
    120 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ∧
    Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ≤ 135 := by
  by_cases hc1 : m ≤ 195312
  · rw [sqrt_sqrt_eq (k := 24) (by omega) (by omega)]
    exact div_sqrt_bounds (by decide) (by omega) (by omega)
  · by_cases hc2 : m ≤ 228487
    · rw [sqrt_sqrt_eq (k := 25) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)
    · rw [sqrt_sqrt_eq (k := 26) (by omega) (by omega)]
      exact div_sqrt_bounds (by decide) (by omega) (by omega)

private lemma cutoff_shell3 {m : ℕ} (hlo : 235000 < m) (hhi : m ≤ 305000) :
    134 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ∧
    Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) ≤ 150 := by
  by_cases hc1 : m ≤ 265720
  · rw [sqrt_sqrt_eq (k := 26) (by omega) (by omega)]
    exact div_sqrt_bounds (by decide) (by omega) (by omega)
  · rw [sqrt_sqrt_eq (k := 27) (by omega) (by omega)]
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
  ∀ m : ℕ, 125000 < m → m ≤ 175000 →
    1 + ∑ d ∈ ((Finset.Icc 2 120).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 106).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, 175000 < m → m ≤ 235000 →
    1 + ∑ d ∈ ((Finset.Icc 2 135).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 120).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

def H3 : Prop :=
  ∀ m : ℕ, 235000 < m → m ≤ 305000 →
    1 + ∑ d ∈ ((Finset.Icc 2 150).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 134).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

def H4 : Prop :=
  ∀ m : ℕ, 305000 < m →
    1 + ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ) <
    ∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 m hm
  by_cases hc1 : m ≤ 175000
  · exact shell_dominance (cutoff_shell1 hm hc1) (h1 m hm hc1)
  · by_cases hc2 : m ≤ 235000
    · exact shell_dominance (cutoff_shell2 (by omega) hc2) (h2 m (by omega) hc2)
    · by_cases hc3 : m ≤ 305000
      · exact shell_dominance (cutoff_shell3 (by omega) hc3) (h3 m (by omega) hc3)
      · exact h4 m (by omega)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
