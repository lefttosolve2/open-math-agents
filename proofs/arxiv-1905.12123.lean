import OMAStatements.S_arxiv_1905_12123
import Mathlib

/-!
Take `y = x` in the hypothesis: the two-by-two determinant has equal rows, so the expectation of
`m x * (m x - 1)` is zero. A nonnegative measurable function with zero integral vanishes almost
surely, so `m x ≤ 1` almost surely for each `x`, hence for all `x` at once (countably many).
-/

open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a _ _ m hm hpair
  rw [MeasureTheory.ae_all_iff]
  intro x
  have h0 := hpair x x
  have hdet : Matrix.det !![OMA.S_arxiv_1905_12123.sineKernel a x x,
        OMA.S_arxiv_1905_12123.sineKernel a x x;
      OMA.S_arxiv_1905_12123.sineKernel a x x, OMA.S_arxiv_1905_12123.sineKernel a x x] = 0 := by
    rw [Matrix.det_fin_two_of]
    ring
  rw [hdet, mul_zero, ENNReal.ofReal_zero] at h0
  have hmeas : Measurable (fun ω => OMA.S_arxiv_1905_12123.jointCount m x x ω) := by
    have h1 : Measurable (fun k : ℕ => ((k * (if x = x then k - 1 else k) : ℕ) : ℝ≥0∞)) :=
      measurable_from_nat
    exact h1.comp (hm x)
  rw [MeasureTheory.lintegral_eq_zero_iff hmeas] at h0
  filter_upwards [h0] with ω hω
  have h2 : ((m ω x * (if x = x then m ω x - 1 else m ω x) : ℕ) : ℝ≥0∞) = 0 := hω
  rw [if_pos rfl] at h2
  have h3 : m ω x * (m ω x - 1) = 0 := by exact_mod_cast h2
  rcases Nat.mul_eq_zero.mp h3 with h | h <;> omega
