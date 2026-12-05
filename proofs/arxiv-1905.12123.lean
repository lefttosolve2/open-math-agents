import OMAStatements.S_arxiv_1905_12123

open MeasureTheory OMA.S_arxiv_1905_12123
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a _ _ m hm hpair
  apply ae_all_iff.mpr
  intro x
  let factorialCount : ℕ → ℝ≥0∞ := fun n => ((n * (n - 1) : ℕ) : ℝ≥0∞)
  have hcount : jointCount m x x = factorialCount ∘ (fun ω => m ω x) := by
    funext ω
    change jointCount m x x ω = factorialCount (m ω x)
    unfold jointCount
    rw [if_pos (rfl : x = x)]
  have hmeas : Measurable (jointCount m x x) := by
    rw [hcount]
    exact (measurable_of_countable factorialCount).comp (hm x)
  have hzero : (∫⁻ ω, jointCount m x x ω ∂μ) = 0 := by
    simpa only [Matrix.det_fin_two_of, sub_self, mul_zero, ENNReal.ofReal_zero] using
      hpair x x
  filter_upwards [(lintegral_eq_zero_iff hmeas).mp hzero] with ω hω
  change jointCount m x x ω = 0 at hω
  rw [hcount] at hω
  have hprod : m ω x * (m ω x - 1) = 0 := Nat.cast_eq_zero.mp hω
  rcases mul_eq_zero.mp hprod with h | h <;> omega
