import OMAStatements.S_arxiv_1901_02140
import Mathlib

namespace OMA.P_arxiv_1901_02140
open OMA.S_arxiv_1901_02140

theorem ident (r μ a t : ℝ) (hμ : μ ≠ 0) (hw2 : Real.sqrt (μ ^ 2 - r) ^ 2 = μ ^ 2 - r) :
    quadratic r μ a t = ((r * a + t * Real.sqrt (μ ^ 2 - r)) / μ + 1) *
      ((r * a + t * Real.sqrt (μ ^ 2 - r)) / μ + 2) - (r * a ^ 2 + r * a + t ^ 2 + t - 4) := by
  unfold quadratic
  set w := Real.sqrt (μ ^ 2 - r)
  field_simp
  linear_combination (-(t ^ 2)) * hw2

end OMA.P_arxiv_1901_02140

open OMA.S_arxiv_1901_02140 OMA.P_arxiv_1901_02140 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_02140.main := by
  intro r d t m μ hr hμ hd ht htd hX hmax
  simp only
  set S : ℝ := ∑ i, (m i : ℝ) with hS
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hμ0 : 0 < μ := lt_of_le_of_lt (Real.sqrt_nonneg _) hμ
  have hμr : (r : ℝ) < μ ^ 2 := (Real.sqrt_lt' hμ0).mp hμ
  set w := Real.sqrt (μ ^ 2 - r) with hw
  have hw2 : w ^ 2 = μ ^ 2 - r := Real.sq_sqrt (by linarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => by positivity)
  set a := S / r with ha
  have hSa : S = r * a := by rw [ha]; field_simp
  have hdX : (d : ℝ) ≤ (S + t * w) / μ := by
    rw [div_le_iff₀ ht0] at hX
    rw [le_div_iff₀ hμ0]; linarith
  have hQ : ∑ i, (m i : ℝ) * ((m i : ℝ) + 1) = ∑ i, (m i : ℝ) ^ 2 + S := by
    rw [hS, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  have hCS : S ^ 2 ≤ (r : ℝ) * ∑ i, (m i : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := fun i => (m i : ℝ))
    simpa using this
  have hsq : r * a ^ 2 ≤ ∑ i, (m i : ℝ) ^ 2 := by
    rw [hSa] at hCS
    have : (r : ℝ) * (r * a ^ 2) ≤ r * ∑ i, (m i : ℝ) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hr0
  have hmax' : (t : ℝ) * (t + 1) - 4 < ((d : ℝ) + 2) * ((d : ℝ) + 1) - (∑ i, (m i : ℝ) * ((m i : ℝ) + 1)) :=
    lt_of_le_of_lt (le_max_left _ _) hmax
  rw [hQ] at hmax'
  set X := (S + t * w) / μ with hXdef
  have h1 : ((d : ℝ) + 2) * ((d : ℝ) + 1) ≤ (X + 1) * (X + 2) := by nlinarith
  refine ⟨ht1, div_nonneg hS0 hr0.le, ?_⟩
  rw [ident r μ a t hμ0.ne' hw2]
  rw [← hSa]
  rw [hSa] at hmax'
  nlinarith
