import OMAStatements.S_arxiv_1905_12123

open OMA.S_arxiv_1905_12123

namespace OMA.P_arxiv_1905_12123
end OMA.P_arxiv_1905_12123

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a ha ha' m hm hpair
  rw [MeasureTheory.ae_all_iff]
  intro x
  have h := hpair x x
  have hdet : Matrix.det !![sineKernel a x x, sineKernel a x x;
      sineKernel a x x, sineKernel a x x] = 0 := by
    rw [Matrix.det_fin_two_of]
    ring
  rw [hdet, mul_zero, ENNReal.ofReal_zero] at h
  have hfun : jointCount m x x =
      fun ω => (fun k : ℕ => ((k * (k - 1) : ℕ) : ENNReal)) (m ω x) := by
    funext ω
    unfold jointCount
    rw [if_pos rfl]
  have hmeas : Measurable (jointCount m x x) := by
    rw [hfun]
    exact (Measurable.of_discrete (f := fun k : ℕ => ((k * (k - 1) : ℕ) : ENNReal))).comp (hm x)
  have h' : ∫⁻ ω, jointCount m x x ω ∂μ = 0 := h
  rw [MeasureTheory.lintegral_eq_zero_iff hmeas] at h'
  filter_upwards [h'] with ω hω
  have hω' : jointCount m x x ω = 0 := hω
  rw [hfun] at hω'
  have h3 : ((m ω x * (m ω x - 1) : ℕ) : ENNReal) = 0 := hω'
  have h2 : m ω x * (m ω x - 1) = 0 := Nat.cast_eq_zero.mp h3
  rcases Nat.mul_eq_zero.mp h2 with h3 | h3 <;> omega
