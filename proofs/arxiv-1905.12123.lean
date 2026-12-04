import OMAStatements.S_arxiv_1905_12123
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a ha ha' m hm hpair
  rw [ae_all_iff]
  intro x
  have h := hpair x x
  have hdet : Matrix.det !![OMA.S_arxiv_1905_12123.sineKernel a x x,
      OMA.S_arxiv_1905_12123.sineKernel a x x;
      OMA.S_arxiv_1905_12123.sineKernel a x x, OMA.S_arxiv_1905_12123.sineKernel a x x] = 0 := by
    rw [Matrix.det_fin_two_of]
    ring
  rw [hdet, mul_zero, ENNReal.ofReal_zero] at h
  simp only [OMA.S_arxiv_1905_12123.jointCount, if_pos rfl, if_true, ite_true] at h
  have hmeas : Measurable fun ω => ((m ω x * (m ω x - 1) : ℕ) : ℝ≥0∞) :=
    (measurable_from_nat (f := fun n : ℕ => ((n * (n - 1) : ℕ) : ℝ≥0∞))).comp (hm x)
  rw [lintegral_eq_zero_iff hmeas] at h
  filter_upwards [h] with ω hω
  have h2 : m ω x * (m ω x - 1) = 0 := by
    have := hω
    simp only [Pi.zero_apply, Nat.cast_eq_zero] at this
    exact this
  rcases Nat.mul_eq_zero.mp h2 with h3 | h3 <;> omega
