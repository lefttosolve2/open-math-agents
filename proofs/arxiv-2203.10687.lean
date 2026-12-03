import OMAStatements.S_arxiv_2203_10687
import Mathlib
open Metric Set
namespace Auxiliary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def unit (x : E) := ‖x‖⁻¹ • x
lemma bound (x y : E) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖unit x - unit y‖ ≤ 2 * ‖x-y‖ / ‖x‖ := by
  have he : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖-‖x‖)/(‖x‖*‖y‖) := by
    field_simp
    <;> ring
  calc
    ‖unit x - unit y‖ = ‖‖x‖⁻¹ • (x-y) + (‖x‖⁻¹-‖y‖⁻¹) • y‖ := by
      congr 1
      simp only [unit, smul_sub, sub_smul]
      abel
    _ ≤ ‖‖x‖⁻¹ • (x-y)‖ + ‖(‖x‖⁻¹-‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = (‖x-y‖ + |‖y‖-‖x‖|) / ‖x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he,
        abs_inv, abs_of_pos hx, abs_div, abs_mul, abs_of_pos hx, abs_of_pos hy]
      field_simp
      <;> ring
    _ ≤ (‖x-y‖ + ‖x-y‖) / ‖x‖ := by
      apply div_le_div_of_nonneg_right _ hx.le
      exact add_le_add_right (by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x) _
    _ = _ := by ring
lemma uc (r : ℝ) (hr : 0 < r) :
    UniformContinuousOn (unit : E → E) {x | r ≤ ‖x‖} := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε*r/2, by positivity, ?_⟩
  intro x hx y hy hxy
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
  rw [dist_eq_norm] at hxy ⊢
  have hb := bound x y hx0 hy0
  have hd : 2 * ‖x-y‖ / ‖x‖ ≤ 2 * ‖x-y‖ / r :=
    div_le_div_of_nonneg_left (by positivity) hr hx
  exact lt_of_le_of_lt (hb.trans hd) ((div_lt_iff₀ hr).2 (by linarith))
end Auxiliary
open Auxiliary InnerProductGeometry OMA.S_arxiv_2203_10687
 theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m hm r hr
  let E := EuclideanSpace ℝ (Fin m)
  let s : Set (E × E) := sphere 0 1 ×ˢ sphere 0 1
  have hs : IsCompact s := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
  have hc : ContinuousOn (fun p : E × E => angle p.1 p.2) s := by
    intro p hp
    apply (continuousAt_angle ?_ ?_).continuousWithinAt
    · intro h
      have := hp.1
      simp [s, h] at this
    · intro h
      have := hp.2
      simp [s, h] at this
  have hu := hs.uniformContinuousOn_of_continuous hc
  have h1 : UniformContinuousOn (fun p : E × E => Auxiliary.unit p.1) (angleDomain m r) :=
    (uc r hr).comp uniformContinuous_fst.uniformContinuousOn (fun p hp => hp.1)
  have h2 : UniformContinuousOn (fun p : E × E => Auxiliary.unit p.2) (angleDomain m r) :=
    (uc r hr).comp uniformContinuous_snd.uniformContinuousOn (fun p hp => hp.2)
  have hn : UniformContinuousOn (fun p : E × E => (Auxiliary.unit p.1, Auxiliary.unit p.2)) (angleDomain m r) := by
    rw [Metric.uniformContinuousOn_iff] at h1 h2 ⊢
    intro ε hε
    obtain ⟨a, ha, hA⟩ := h1 ε hε
    obtain ⟨b, hb, hB⟩ := h2 ε hε
    refine ⟨min a b, lt_min ha hb, ?_⟩
    intro x hx y hy hxy
    change max (dist (Auxiliary.unit x.1) (Auxiliary.unit y.1)) (dist (Auxiliary.unit x.2) (Auxiliary.unit y.2)) < ε
    exact max_lt (hA x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _)))
      (hB x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _)))
  have hmap : MapsTo (fun p : E × E => (Auxiliary.unit p.1, Auxiliary.unit p.2)) (angleDomain m r) s := by
    intro p hp
    have ha : ‖p.1‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hr hp.1)
    have hb : ‖p.2‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hr hp.2)
    simp [s, Auxiliary.unit, mem_sphere, dist_eq_norm, norm_smul, ha, hb]
  have hang := hu.comp hn hmap
  have he : EqOn (fun p : E × E => angle (Auxiliary.unit p.1) (Auxiliary.unit p.2))
      (fun p => angle p.1 p.2) (angleDomain m r) := by
    intro p hp
    simp only [Auxiliary.unit]
    rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (lt_of_lt_of_le hr hp.1)),
      angle_smul_right_of_pos _ _ (inv_pos.mpr (lt_of_lt_of_le hr hp.2))]
  have ha : UniformContinuousOn (fun p : E × E => angle p.1 p.2) (angleDomain m r) := hang.congr he
  have hcos : UniformContinuousOn Real.cos (Icc 0 Real.pi) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_cos.continuousOn
  have hsin : UniformContinuousOn Real.sin (Icc 0 Real.pi) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_sin.continuousOn
  have hmapping : MapsTo (fun p : E × E => angle p.1 p.2)
      (angleDomain m r) (Icc 0 Real.pi) := by
    intro p hp
    exact ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  exact ⟨hcos.comp ha hmapping, hsin.comp ha hmapping⟩
