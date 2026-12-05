import OMAStatements.S_arxiv_2602_18215
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f hf hf' hf''
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = deriv (deriv f) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = deriv (deriv (deriv f)) 0 := ⟨_, rfl⟩
  rw [← hB]
  have h1 : Tendsto (fun δ : ℝ => (deriv (deriv f) δ - A) / δ) (𝓝[≠] 0) (𝓝 B) := by
    have h := (hf'' 0).hasDerivAt.tendsto_slope
    rw [← hB] at h
    refine Tendsto.congr (fun δ => ?_) h
    rw [slope_def_field, sub_zero, hA]
  have hF : ∀ x : ℝ, HasDerivAt (fun δ : ℝ => δ * deriv f δ - (f δ - f 0) - A * δ ^ 2 / 2)
      (x * (deriv (deriv f) x - A)) x := by
    intro x
    have a1 : HasDerivAt (fun δ : ℝ => δ * deriv f δ)
        (1 * deriv f x + x * deriv (deriv f) x) x :=
      (hasDerivAt_id' x).mul (hf' x).hasDerivAt
    have a2 : HasDerivAt (fun δ : ℝ => f δ - f 0) (deriv f x) x :=
      (hf x).hasDerivAt.sub_const (f 0)
    have a3 : HasDerivAt (fun δ : ℝ => A * δ ^ 2 / 2) (A * x) x :=
      (((hasDerivAt_pow 2 x).const_mul A).div_const 2).congr_deriv (by norm_num <;> ring)
    have h : HasDerivAt (fun δ : ℝ => δ * deriv f δ - (f δ - f 0) - A * δ ^ 2 / 2)
        (1 * deriv f x + x * deriv (deriv f) x - deriv f x - A * x) x := (a1.sub a2).sub a3
    exact h.congr_deriv (by ring)
  have hG : ∀ x : ℝ, HasDerivAt (fun δ : ℝ => δ ^ 3) (3 * x ^ 2) x := by
    intro x
    exact (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
  have h2 : Tendsto (fun δ : ℝ => (δ * deriv f δ - (f δ - f 0) - A * δ ^ 2 / 2) / δ ^ 3)
      (𝓝[≠] 0) (𝓝 (B / 3)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => x * (deriv (deriv f) x - A))
      (g' := fun x => 3 * x ^ 2) (Eventually.of_forall hF) (Eventually.of_forall hG) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      positivity
    · have hcont : Continuous (fun δ : ℝ => δ * deriv f δ - (f δ - f 0) - A * δ ^ 2 / 2) := by
        have c1 := hf.continuous
        have c2 := hf'.continuous
        fun_prop
      have h0 := hcont.tendsto 0
      have e0 : (0 : ℝ) * deriv f 0 - (f 0 - f 0) - A * 0 ^ 2 / 2 = 0 := by ring
      rw [e0] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    · have hcont : Continuous (fun δ : ℝ => δ ^ 3) := by fun_prop
      have h0 := hcont.tendsto 0
      have e0 : (0 : ℝ) ^ 3 = 0 := by norm_num
      rw [e0] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    · have h3 : Tendsto (fun δ : ℝ => (deriv (deriv f) δ - A) / δ / 3) (𝓝[≠] 0) (𝓝 (B / 3)) :=
        h1.div_const 3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      field_simp
  have h4 := h1.sub (h2.const_mul 2)
  have e : B - 2 * (B / 3) = B / 3 := by ring
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := hδ
  field_simp
  ring
