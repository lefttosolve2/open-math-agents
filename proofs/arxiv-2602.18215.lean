import OMAStatements.S_arxiv_2602_18215

namespace OMA.X_arxiv_2602_18215

open Filter Asymptotics Set Topology

lemma littleO_antiderivative {f g : ℝ → ℝ} {n : ℕ}
    (h : ∀ x, HasDerivAt f (g x) x) (h0 : f 0 = 0) (hg : g =o[𝓝 0] (fun x => x ^ n)) :
    f =o[𝓝 0] (fun x => x ^ (n + 1)) := by
  have H := Convex.isLittleO_pow_succ_real (f := f) (f' := g) (n := n)
    (x₀ := 0) (s := univ) convex_univ (mem_univ _)
    (fun x _ => (h x).hasDerivWithinAt) (by simpa using hg)
  simpa [h0] using H

lemma d_quadratic (b c d x : ℝ) :
    HasDerivAt (fun y => c * y + d / 2 * y ^ 2 + b) (c + d * x) x := by
  refine ((((hasDerivAt_id x).const_mul c).add
    ((hasDerivAt_pow 2 x).const_mul (d / 2))).add_const b).congr_deriv ?_
  norm_num
  ring

lemma d_cubic (a b c d x : ℝ) :
    HasDerivAt (fun y => b * y + c / 2 * y ^ 2 + d / 6 * y ^ 3 + a)
      (c * x + d / 2 * x ^ 2 + b) x := by
  refine (((((hasDerivAt_id x).const_mul b).add
    ((hasDerivAt_pow 2 x).const_mul (c / 2))).add
    ((hasDerivAt_pow 3 x).const_mul (d / 6))).add_const a).congr_deriv ?_
  norm_num
  ring

end OMA.X_arxiv_2602_18215

open Filter Asymptotics Set Topology OMA.X_arxiv_2602_18215

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f hf hf' hf''
  let a := f 0
  let b := deriv f 0
  let c := deriv (deriv f) 0
  let d := deriv (deriv (deriv f)) 0
  let R₂ := fun x => deriv (deriv f) x - (c + d * x)
  let R₁ := fun x => deriv f x - (c * x + d / 2 * x ^ 2 + b)
  let R₀ := fun x => f x - (b * x + c / 2 * x ^ 2 + d / 6 * x ^ 3 + a)
  have h₂ : R₂ =o[𝓝 0] (fun x => x ^ 1) := by
    simpa [R₂, c, d, sub_add_eq_sub_sub, mul_comm] using (hf'' 0).hasDerivAt.isLittleO
  have h₁ : R₁ =o[𝓝 0] (fun x => x ^ 2) :=
    littleO_antiderivative (fun x => (hf' x).hasDerivAt.sub (d_quadratic b c d x))
      (by simp [R₁, b]) h₂
  have h₀ : R₀ =o[𝓝 0] (fun x => x ^ 3) :=
    littleO_antiderivative (fun x => (hf x).hasDerivAt.sub (d_cubic a b c d x))
      (by simp [R₀, a]) h₁
  have h₂' := h₂.tendsto_div_nhds_zero
  have h₁' := h₁.tendsto_div_nhds_zero
  have h₀' := h₀.tendsto_div_nhds_zero
  have hlimit : Tendsto (fun x => d / 3 + R₂ x / x -
      2 * (R₁ x / x ^ 2 - R₀ x / x ^ 3)) (𝓝 0) (𝓝 (d / 3)) := by
    simpa using (tendsto_const_nhds.add h₂').sub ((h₁'.sub h₀').const_mul (2 : ℝ))
  apply (hlimit.mono_left nhdsWithin_le_nhds).congr'
  have hne : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hne] with x hx0
  dsimp [R₀, R₁, R₂, a, b, c, d]
  field_simp [hx0]
  ring
