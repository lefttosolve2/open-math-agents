import OMAStatements.S_mo_394192
import Mathlib

open InnerProductSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394192.main) := by
  intro h
  let f : ℂ → ℝ := fun z => z.re ^ 2 + z.im ^ 2
  let g : ℂ → ℝ := fun z => (f z - 1) * (f z - 4)
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro z hz
    exact ((Complex.reCLM.analyticAt z).pow 2).add ((Complex.imCLM.analyticAt z).pow 2)
  have hg : AnalyticOnNhd ℝ g Set.univ := by
    intro z hz
    exact ((hf z hz).sub analyticAt_const).mul ((hf z hz).sub analyticAt_const)
  have hn (z : ℂ) : f z = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [f, Complex.normSq_apply, pow_two]
  have hs : g ⁻¹' {0} = Metric.sphere (0 : ℂ) 1 ∪ Metric.sphere (0 : ℂ) 2 := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Metric.mem_sphere, dist_zero_right, g, mul_eq_zero, sub_eq_zero, hn]
    constructor
    · rintro (h₁ | h₂)
      · left; nlinarith [norm_nonneg z]
      · right; nlinarith [norm_nonneg z]
    · rintro (h₁ | h₂)
      · left; rw [h₁]; norm_num
      · right; rw [h₂]; norm_num
  have hreg : ∀ z, g z = 0 → fderiv ℝ g z ≠ 0 := by
    intro z hz hd
    have hD : HasFDerivAt (𝕜 := ℝ) g 0 ((1 : ℝ) • z) := by
      rw [one_smul, ← hd]
      exact (hg z (Set.mem_univ z)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => t • z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    have hz' : f z = 1 ∨ f z = 4 := by simpa [g, mul_eq_zero, sub_eq_zero] using hz
    have heq : (fun t : ℝ => g (t • z)) = fun t => (t^2 * f z - 1) * (t^2 * f z - 4) := by
      funext t
      simp [g, f]
      ring
    have hzero : HasDerivAt (fun t : ℝ => g (t • z)) 0 1 := by
      simpa [Function.comp_def] using hD.comp_hasDerivAt (1 : ℝ) hline
    rw [heq] at hzero
    have hp := (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (f z)).sub_const (1 : ℝ)
    have hq := (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (f z)).sub_const (4 : ℝ)
    have hh := (hp.mul hq).unique hzero
    rcases hz' with hh' | hh' <;> norm_num [hh', id] at hh
  obtain ⟨u, hu, hue⟩ := h g hg hreg (by rw [hs]; exact (isCompact_sphere _ _).union (isCompact_sphere _ _)) f hf
  have hav (r : ℝ) (hr : r = 1 ∨ r = 2) : u 0 = r ^ 2 := by
    have hmean := (hu.mono (Set.subset_univ (Metric.closedBall (0 : ℂ) |r|))).circleAverage_eq
    have hval : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, u z = r ^ 2 := by
      intro z hz
      have hmem : z ∈ g ⁻¹' {0} := by
        rw [hs]
        rcases hr with hr | hr
        · left; simpa [hr] using hz
        · right; simpa [hr] using hz
      have hzdist : ‖z‖ = |r| := by
        simpa [Metric.mem_sphere, dist_zero_right] using hz
      calc
        u z = f z := hue hmem
        _ = ‖z‖ ^ 2 := hn z
        _ = r ^ 2 := by rw [hzdist]; simp [sq_abs]
    rw [← hmean, Real.circleAverage_congr_sphere hval]
    rw [Real.circleAverage_const]
  have h1 := hav 1 (Or.inl rfl)
  have h2 := hav 2 (Or.inr rfl)
  norm_num at h1 h2
  linarith
