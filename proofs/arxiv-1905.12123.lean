import OMAStatements.S_arxiv_1905_12123
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a ha ha' m hm hpair
  have hzero : ∀ x : ℤ, ∫⁻ ω, OMA.S_arxiv_1905_12123.jointCount m x x ω ∂μ = 0 := by
    intro x
    rw [hpair x x]
    simp [OMA.S_arxiv_1905_12123.sineKernel]
  have hcount : ∀ x : ℤ, ∀ᵐ ω ∂μ, OMA.S_arxiv_1905_12123.jointCount m x x ω = 0 := by
    intro x
    have hmeas : Measurable (fun ω => OMA.S_arxiv_1905_12123.jointCount m x x ω) := by
      unfold OMA.S_arxiv_1905_12123.jointCount
      fun_prop
    exact (lintegral_eq_zero_iff hmeas).mp (hzero x)
  rw [MeasureTheory.ae_all_iff]
  intro x
  filter_upwards [hcount x] with ω hω
  by_contra hn
  have hgt : 2 ≤ m ω x := by omega
  have hp : 0 < OMA.S_arxiv_1905_12123.jointCount m x x ω := by
    simp [OMA.S_arxiv_1905_12123.jointCount]
    omega
  exact (ne_of_gt hp) hω
