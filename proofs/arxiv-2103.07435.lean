import OMAStatements.S_arxiv_2103_07435
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07435.main := by
  intro H _ _ _ e he P hP hweak f
  have hee : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  -- the squared norms converge to c ^ 2
  have h1 : Filter.Tendsto (fun j => ‖P j f‖ ^ 2) Filter.atTop (nhds ((inner ℝ e f) ^ 2)) := by
    have h := hweak f f
    have e1 : ∀ j, inner ℝ f ((P j).adjoint (P j f)) = ‖P j f‖ ^ 2 := by
      intro j
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have e2 : inner ℝ f ((inner ℝ e f : ℝ) • e) = (inner ℝ e f) ^ 2 := by
      rw [real_inner_smul_right, real_inner_comm e f]
      ring
    rw [e2] at h
    exact h.congr e1
  -- the cross terms converge to c
  have h2 : Filter.Tendsto (fun j => inner ℝ (P j f) e) Filter.atTop (nhds (inner ℝ e f)) := by
    have h := hweak f e
    have e1 : ∀ j, inner ℝ f ((P j).adjoint (P j e)) = inner ℝ (P j f) e := by
      intro j
      rw [ContinuousLinearMap.adjoint_inner_right, hP j]
    have e2 : inner ℝ f ((inner ℝ e e : ℝ) • e) = inner ℝ e f := by
      rw [hee, one_smul]
      exact real_inner_comm e f
    rw [e2] at h
    exact h.congr e1
  -- expansion of the squared distance
  have hexp : ∀ j, ‖P j f - (inner ℝ e f : ℝ) • e‖ ^ 2
      = ‖P j f‖ ^ 2 - 2 * inner ℝ e f * inner ℝ (P j f) e + (inner ℝ e f) ^ 2 := by
    intro j
    have a1 : inner ℝ (P j f) ((inner ℝ e f : ℝ) • e) = inner ℝ e f * inner ℝ (P j f) e :=
      real_inner_smul_right _ _ _
    have a2 : ‖(inner ℝ e f : ℝ) • e‖ ^ 2 = (inner ℝ e f) ^ 2 := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    rw [norm_sub_sq_real, a1, a2]
    ring
  have hsq : Filter.Tendsto (fun j => ‖P j f - (inner ℝ e f : ℝ) • e‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have h := (h1.sub (h2.const_mul (2 * inner ℝ e f))).add
      (tendsto_const_nhds (x := (inner ℝ e f : ℝ) ^ 2) (f := (Filter.atTop : Filter ℕ)))
    have e0 : (inner ℝ e f : ℝ) ^ 2 - 2 * inner ℝ e f * inner ℝ e f + (inner ℝ e f) ^ 2 = 0 := by
      ring
    rw [e0] at h
    exact h.congr (fun j => (hexp j).symm)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := hsq.sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr (fun j => Real.sqrt_sq (norm_nonneg _))
