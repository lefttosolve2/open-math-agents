import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduce the nonneutral meridional count to arrays with simple axial zeros.
The sample may include degenerate positive-height equilibria. -/
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open scoped BigOperators

/-- A finite off-axis sample survives regularization of every axial zero away
from the active poles, preserving a nonzero total charge. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (t c : Fin (2*m) → ℝ), Function.Injective t →
    (∃ k, c k ≠ 0) → (∑ k, c k) ≠ 0 →
    ∀ T : Finset (ℝ × ℝ), (∀ v ∈ T, v ∈ {v : ℝ × ℝ | 0 < v.2 ∧
        (∑ k, c k * (t k - v.1) / (Real.sqrt ((t k-v.1)^2+v.2))^3) = 0 ∧
        (∑ k, c k / (Real.sqrt ((t k-v.1)^2+v.2))^3) = 0}) →
    ∃ b : Fin (2*m) → ℝ, (∑ i, b i) ≠ 0 ∧
      (∀ x : ℝ, (∀ i, b i ≠ 0 → x ≠ t i) →
        let f := fun y : ℝ => ∑ i, b i * (t i-y) / |y-t i|^3
        f x = 0 → deriv f x ≠ 0) ∧
      (T.card : ℕ∞) ≤ ({v : ℝ × ℝ | 0 < v.2 ∧
        (∑ k, b k * (t k - v.1) / (Real.sqrt ((t k-v.1)^2+v.2))^3) = 0 ∧
        (∑ k, b k / (Real.sqrt ((t k-v.1)^2+v.2))^3) = 0}).encard

/-- The nonneutral bound for configurations with simple axial zeros. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (t c : Fin (2*m) → ℝ), Function.Injective t →
    (∃ k, c k ≠ 0) → (∑ k, c k) ≠ 0 →
    (∀ x : ℝ, (∀ i, c i ≠ 0 → x ≠ t i) →
        let f := fun y : ℝ => ∑ i, c i * (t i-y) / |y-t i|^3
        f x = 0 → deriv f x ≠ 0) →
    ({v : ℝ × ℝ | 0 < v.2 ∧
        (∑ k, c k * (t k - v.1) / (Real.sqrt ((t k-v.1)^2+v.2))^3) = 0 ∧
        (∑ k, c k / (Real.sqrt ((t k-v.1)^2+v.2))^3) = 0}).encard < (m : ℕ∞)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro transfer count m hm t c ht hc hq
  by_contra! hlarge
  obtain ⟨S,hS,hn⟩ := Set.exists_subset_encard_eq hlarge
  let hf := Set.finite_of_encard_eq_coe hn
  let T := hf.toFinset
  have hcard : (T.card : ℕ∞) = m := hf.encard_eq_coe_toFinset_card.symm.trans hn
  obtain ⟨b,hb,hregular,hbound⟩ := transfer m hm t c ht hc hq T
    (fun v hv => hS (hf.mem_toFinset.mp hv))
  have hne : ∃ k, b k ≠ 0 := by
    by_contra! hall
    simp [hall] at hb
  exact (not_lt_of_ge (hcard.symm.trans_le hbound)) (count m hm t b ht hne hb hregular)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
