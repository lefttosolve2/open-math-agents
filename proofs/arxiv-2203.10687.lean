import OMAStatements.S_arxiv_2203_10687
import Mathlib

namespace OMA.S_arxiv_2203_10687_aux

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma normalize_lip (r : ℝ) (hr : 0 < r) (x y : E) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 / r * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = ‖x‖⁻¹ * ‖x - y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx0)]
    _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * ‖x - y‖ := by
        have hkey : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ ≤ ‖x‖⁻¹ * ‖x - y‖ := by
          rw [inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0)]
          have h1 : |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
            field_simp
          rw [h1, div_eq_inv_mul]
          have := abs_norm_sub_norm_le y x
          rw [norm_sub_rev y x] at this
          exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hx0.le)
        linarith
    _ = 2 * ‖x‖⁻¹ * ‖x - y‖ := by ring
    _ ≤ 2 / r * ‖x - y‖ := by
        have hi : ‖x‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hx
        rw [div_eq_mul_inv]
        have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hi hn]
end

end OMA.S_arxiv_2203_10687_aux

open OMA.S_arxiv_2203_10687 OMA.S_arxiv_2203_10687_aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m _ r hr
  set f := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
    Real.cos (InnerProductGeometry.angle p.1 p.2) with hf
  have hfo : ∀ p ∈ angleDomain m r, f p =
      inner ℝ (‖p.1‖⁻¹ • p.1) (‖p.2‖⁻¹ • p.2) := by
    intro p hp
    simp only [hf, InnerProductGeometry.cos_angle, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    field_simp
  have hunit : ∀ x : EuclideanSpace ℝ (Fin m), r ≤ ‖x‖ → ‖‖x‖⁻¹ • x‖ = 1 := by
    intro x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hr hx)),
      inv_mul_cancel₀ (lt_of_lt_of_le hr hx).ne']
  have hlip : LipschitzOnWith (Real.toNNReal (4 / r)) f (angleDomain m r) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    rw [hfo p hp, hfo q hq, Real.dist_eq]
    set a := ‖p.1‖⁻¹ • p.1
    set b := ‖p.2‖⁻¹ • p.2
    set a' := ‖q.1‖⁻¹ • q.1
    set b' := ‖q.2‖⁻¹ • q.2
    have hb : ‖b‖ = 1 := hunit _ hp.2
    have ha' : ‖a'‖ = 1 := hunit _ hq.1
    have h1 := normalize_lip r hr p.1 q.1 hp.1 hq.1
    have h2 := normalize_lip r hr p.2 q.2 hp.2 hq.2
    have hd1 : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have hd2 : ‖p.2 - q.2‖ ≤ dist p q := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
    have e : inner ℝ a b - inner ℝ a' b' = inner ℝ (a - a') b + inner ℝ a' (b - b') := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [e, Real.coe_toNNReal _ (by positivity)]
    calc |inner ℝ (a - a') b + inner ℝ a' (b - b')|
        ≤ |inner ℝ (a - a') b| + |inner ℝ a' (b - b')| := abs_add_le _ _
      _ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = ‖a - a'‖ + ‖b - b'‖ := by rw [hb, ha']; ring
      _ ≤ 2 / r * ‖p.1 - q.1‖ + 2 / r * ‖p.2 - q.2‖ := add_le_add h1 h2
      _ ≤ 2 / r * dist p q + 2 / r * dist p q := by gcongr
      _ = 4 / r * dist p q := by ring
  have hcos : UniformContinuousOn f (angleDomain m r) := hlip.uniformContinuousOn
  refine ⟨hcos, ?_⟩
  have hg : UniformContinuousOn (fun c : ℝ => Real.sqrt (1 - c ^ 2)) (Set.Icc (-1) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)
  have hmaps : Set.MapsTo f (angleDomain m r) (Set.Icc (-1) 1) := fun p _ =>
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hcomp := hg.comp hcos hmaps
  refine hcomp.congr ?_
  intro p _
  simp only [Function.comp_apply, hf]
  rw [← Real.sin_eq_sqrt_one_sub_cos_sq]
  · exact InnerProductGeometry.angle_nonneg _ _
  · exact InnerProductGeometry.angle_le_pi _ _
