import OMAStatements.S_arxiv_2203_10687
namespace OMA.X_arxiv_2203_10687
open OMA.S_arxiv_2203_10687

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normalize_lip {r : ℝ} (hr : 0 < r) {x y : E} (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 / r * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
  have hsplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖‖x‖⁻¹ • (x - y)‖ = ‖x - y‖ / ‖x‖ := by
    rw [norm_smul, norm_inv, norm_norm]; field_simp
  have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ ‖x - y‖ / ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have : (‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖ = (‖y‖ - ‖x‖) / ‖x‖ := by field_simp
    have e : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |(‖y‖ - ‖x‖) / ‖x‖| := by
      rw [← this, abs_mul, abs_of_pos hy0]
    rw [e, abs_div, abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ hx0.le
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ := by rw [h1]; linarith
    _ = 2 * ‖x - y‖ / ‖x‖ := by ring
    _ ≤ 2 * ‖x - y‖ / r := by
        apply div_le_div_of_nonneg_left (by positivity) hr hx
    _ = 2 / r * ‖x - y‖ := by ring

theorem inner_lip {a b a' b' : E} (hb : ‖b‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) :
    |inner ℝ a b - inner ℝ a' b'| ≤ ‖a - a'‖ + ‖b - b'‖ := by
  have : inner ℝ a b - inner ℝ a' b' = inner ℝ (a - a') b + inner ℝ a' (b - b') := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [this]
  calc |inner ℝ (a - a') b + inner ℝ a' (b - b')|
      ≤ |inner ℝ (a - a') b| + |inner ℝ a' (b - b')| := abs_add_le _ _
    _ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖a - a'‖ * 1 + 1 * ‖b - b'‖ := by
        gcongr
    _ = ‖a - a'‖ + ‖b - b'‖ := by ring

theorem g_lip {r : ℝ} (hr : 0 < r) {x y x' y' : E} (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖)
    (hx' : r ≤ ‖x'‖) (hy' : r ≤ ‖y'‖) :
    |inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) - inner ℝ (‖x'‖⁻¹ • x') (‖y'‖⁻¹ • y')| ≤
      2 / r * ‖x - x'‖ + 2 / r * ‖y - y'‖ := by
  have hy0 : ‖y‖ ≠ 0 := (lt_of_lt_of_le hr hy).ne'
  have hx0 : ‖x'‖ ≠ 0 := (lt_of_lt_of_le hr hx').ne'
  have n1 : ‖‖y‖⁻¹ • y‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0]
  have n2 : ‖‖x'‖⁻¹ • x'‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
  refine (inner_lip n1 n2).trans ?_
  exact add_le_add (normalize_lip hr hx hx') (normalize_lip hr hy hy')

end OMA.X_arxiv_2203_10687

open OMA.X_arxiv_2203_10687 OMA.S_arxiv_2203_10687 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m _ r hr
  let g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p => inner ℝ (‖p.1‖⁻¹ • p.1) (‖p.2‖⁻¹ • p.2)
  have hgeq : ∀ p, InnerProductGeometry.angle p.1 p.2 = Real.arccos (g p) := by
    intro p
    unfold InnerProductGeometry.angle
    congr 1
    simp only [g, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hgU : UniformContinuousOn g (angleDomain m r) := by
    have hK : 0 ≤ 4 / r := by positivity
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (4 / r)) ?_).uniformContinuousOn
    intro p hp q hq
    rw [Real.coe_toNNReal _ hK]
    rw [Real.dist_eq]
    refine (g_lip hr hp.1 hp.2 hq.1 hq.2).trans ?_
    have h1 : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm]; rw [Prod.dist_eq]; exact le_max_left _ _
    have h2 : ‖p.2 - q.2‖ ≤ dist p q := by rw [← dist_eq_norm]; rw [Prod.dist_eq]; exact le_max_right _ _
    have : 0 ≤ 2 / r := by positivity
    have e : 4 / r = 2 / r + 2 / r := by ring
    rw [e, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 this) (mul_le_mul_of_nonneg_left h2 this)
  have hmaps : Set.MapsTo g (angleDomain m r) (Set.Icc (-1) 1) := by
    intro p _
    have := abs_real_inner_le_norm (‖p.1‖⁻¹ • p.1) (‖p.2‖⁻¹ • p.2)
    have n1 : ‖‖p.1‖⁻¹ • p.1‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm]
      rcases eq_or_ne ‖p.1‖ 0 with h | h
      · rw [h]; simp
      · rw [inv_mul_cancel₀ h]
    have n2 : ‖‖p.2‖⁻¹ • p.2‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm]
      rcases eq_or_ne ‖p.2‖ 0 with h | h
      · rw [h]; simp
      · rw [inv_mul_cancel₀ h]
    have h3 : |g p| ≤ 1 := by
      refine this.trans ?_
      calc _ ≤ 1 * 1 := mul_le_mul n1 n2 (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    exact abs_le.mp h3
  have hc : UniformContinuousOn (fun t => Real.cos (Real.arccos t)) (Set.Icc (-1) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_cos.comp Real.continuous_arccos).continuousOn
  have hs : UniformContinuousOn (fun t => Real.sin (Real.arccos t)) (Set.Icc (-1) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_sin.comp Real.continuous_arccos).continuousOn
  constructor
  · have := hc.comp hgU hmaps
    refine this.congr ?_
    intro p _
    simp only [Function.comp_apply, hgeq]
  · have := hs.comp hgU hmaps
    refine this.congr ?_
    intro p _
    simp only [Function.comp_apply, hgeq]
