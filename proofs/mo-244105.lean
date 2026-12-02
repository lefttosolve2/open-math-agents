import OMAStatements.S_mo_244105
import Mathlib

namespace OMA.MO244105

open Topology Filter

/-- Abstract counterexample from a non-surjective linear isometry. -/
theorem abstract_cex (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : X →ₗᵢ[ℂ] X) (q : X) (hq : q ∉ Set.range S) :
    ∃ (U V : Set X) (f : X → X), IsOpen U ∧ IsOpen V ∧ AnalyticOnNhd ℂ f U ∧ Set.BijOn f U V ∧
      ¬ ∃ g : X → X, AnalyticOnNhd ℂ g V ∧ ∀ x ∈ U, g (f x) = x := by
  classical
  have hq0 : q ≠ 0 := by
    rintro rfl; exact hq ⟨0, map_zero S⟩
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  -- a point of norm 3
  set p : X := ((3 / ‖q‖ : ℝ) : ℂ) • q with hp
  have hpn : ‖p‖ = 3 := by
    rw [hp, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hclosed : IsClosed (Set.range S) := S.isometry.isClosedEmbedding.isClosed_range
  set U1 : Set X := Metric.ball p 1 with hU1
  set U2 : Set X := Metric.ball (0 : X) 1 ∩ (Set.range S)ᶜ with hU2
  set f : X → X := fun x => if ‖x - p‖ < 1 then S (x - p) else x with hf
  have hU1o : IsOpen U1 := Metric.isOpen_ball
  have hU2o : IsOpen U2 := Metric.isOpen_ball.inter hclosed.isOpen_compl
  have mem1 : ∀ x, x ∈ U1 ↔ ‖x - p‖ < 1 := fun x => by
    rw [hU1, Metric.mem_ball, dist_eq_norm]
  have mem2 : ∀ x, x ∈ U2 → ¬ ‖x - p‖ < 1 := by
    intro x hx h
    have hx1 : ‖x‖ < 1 := by simpa using hx.1
    have h3 := norm_sub_le x (x - p)
    simp only [sub_sub_cancel] at h3
    linarith
  have f1 : ∀ x ∈ U1, f x = S (x - p) := fun x hx => by
    simp only [hf]; rw [if_pos ((mem1 x).1 hx)]
  have f2 : ∀ x ∈ U2, f x = x := fun x hx => by
    simp only [hf]; rw [if_neg (mem2 x hx)]
  refine ⟨U1 ∪ U2, Metric.ball 0 1, f, hU1o.union hU2o, Metric.isOpen_ball, ?_, ?_, ?_⟩
  · -- analytic
    rintro x (hx | hx)
    · have han : AnalyticAt ℂ (fun y : X => S (y - p)) x :=
        (S.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
      refine han.congr ?_
      filter_upwards [hU1o.mem_nhds hx] with y hy using (f1 y hy).symm
    · have han : AnalyticAt ℂ (fun y : X => y) x := analyticAt_id
      refine han.congr ?_
      filter_upwards [hU2o.mem_nhds hx] with y hy using (f2 y hy).symm
  · -- bijective
    refine ⟨?_, ?_, ?_⟩
    · rintro x (hx | hx)
      · rw [f1 x hx, Metric.mem_ball, dist_zero_right, S.norm_map]
        exact (mem1 x).1 hx
      · rw [f2 x hx]; exact hx.1
    · rintro x hx y hy hxy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [f1 x hx, f1 y hy] at hxy
        have := S.injective hxy
        exact sub_left_injective this
      · rw [f1 x hx, f2 y hy] at hxy
        exact absurd ⟨x - p, hxy⟩ hy.2
      · rw [f2 x hx, f1 y hy] at hxy
        exact absurd ⟨y - p, hxy.symm⟩ hx.2
      · rw [f2 x hx, f2 y hy] at hxy
        exact hxy
    · intro y hy
      by_cases hyr : y ∈ Set.range S
      · obtain ⟨w, rfl⟩ := hyr
        have hw : ‖w‖ < 1 := by
          have : ‖S w‖ < 1 := by simpa using hy
          rwa [S.norm_map] at this
        have hmem : w + p ∈ U1 := by rw [mem1]; simpa using hw
        refine ⟨w + p, Or.inl hmem, ?_⟩
        rw [f1 _ hmem]; simp
      · have hmem : y ∈ U2 := ⟨hy, hyr⟩
        exact ⟨y, Or.inr hmem, f2 y hmem⟩
  · -- no analytic inverse
    rintro ⟨g, hg, hgf⟩
    have h0V : (0 : X) ∈ Metric.ball (0 : X) 1 := Metric.mem_ball_self one_pos
    have hpU : p ∈ U1 := by rw [mem1]; simp
    have hfp : f p = 0 := by rw [f1 p hpU]; simp
    have hg0 : g 0 = p := by rw [← hfp]; exact hgf p (Or.inl hpU)
    have hcont : ContinuousAt g 0 := (hg 0 h0V).continuousAt
    -- the curve t ↦ t • q
    have hcurve : Tendsto (fun t : ℂ => t • q) (𝓝[≠] 0) (𝓝 (0 : X)) := by
      have : Tendsto (fun t : ℂ => t • q) (𝓝 0) (𝓝 ((0 : ℂ) • q)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlim1 : Tendsto (fun t : ℂ => g (t • q)) (𝓝[≠] 0) (𝓝 p) := by
      have := hcont.tendsto.comp hcurve
      rwa [hg0] at this
    have hev : ∀ᶠ t : ℂ in 𝓝[≠] 0, g (t • q) = t • q := by
      have hsmall : ∀ᶠ t : ℂ in 𝓝[≠] 0, t • q ∈ Metric.ball (0 : X) 1 :=
        hcurve.eventually (Metric.isOpen_ball.mem_nhds h0V)
      filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
      have ht0' : t ≠ 0 := ht0
      have hnr : t • q ∉ Set.range S := by
        rintro ⟨w, hw⟩
        apply hq
        refine ⟨t⁻¹ • w, ?_⟩
        rw [map_smul, hw, smul_smul, inv_mul_cancel₀ ht0', one_smul]
      have hmem : t • q ∈ U2 := ⟨ht, hnr⟩
      have := hgf (t • q) (Or.inr hmem)
      rwa [f2 _ hmem] at this
    have hlim2 : Tendsto (fun t : ℂ => g (t • q)) (𝓝[≠] 0) (𝓝 (0 : X)) :=
      hcurve.congr' (hev.mono fun t ht => ht.symm)
    have hp0 : p = 0 := tendsto_nhds_unique hlim1 hlim2
    rw [hp0, norm_zero] at hpn
    norm_num at hpn

/-- The map `n ↦ n - 1` on `ℕ`. -/
def predMap : C(ℕ, ℕ) := ⟨Nat.pred, continuous_of_discreteTopology⟩

/-- Precomposition with `n ↦ n - 1` on bounded sequences: a non-surjective linear isometry. -/
noncomputable def shift : (BoundedContinuousFunction ℕ ℂ) →ₗᵢ[ℂ] (BoundedContinuousFunction ℕ ℂ) where
  toFun x := x.compContinuous predMap
  map_add' x y := by ext n; rfl
  map_smul' c x := by ext n; rfl
  norm_map' x := by
    apply le_antisymm
    · rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
      intro n
      exact x.norm_coe_le_norm _
    · rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
      intro n
      exact (x.compContinuous predMap).norm_coe_le_norm (n + 1)

theorem shift_apply (x : BoundedContinuousFunction ℕ ℂ) (n : ℕ) : shift x n = x (Nat.pred n) := rfl

/-- The indicator of `0`. -/
noncomputable def delta : BoundedContinuousFunction ℕ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => if n = 0 then 1 else 0) 1
    (fun n => by split_ifs <;> simp)

theorem delta_notMem : delta ∉ Set.range shift := by
  rintro ⟨x, hx⟩
  have h0 : shift x 0 = delta 0 := by rw [hx]
  have h1 : shift x 1 = delta 1 := by rw [hx]
  rw [shift_apply] at h0 h1
  have e0 : delta 0 = 1 := by simp [delta]
  have e1 : delta 1 = 0 := by simp [delta]
  rw [e0] at h0
  rw [e1] at h1
  simp at h0 h1
  rw [h0] at h1
  exact one_ne_zero h1

theorem dis : ¬ (type_of% @OMA.S_mo_244105.main) := by
  intro h
  obtain ⟨U, V, f, hU, hV, hf, hbij, hno⟩ := abstract_cex (BoundedContinuousFunction ℕ ℂ) shift delta delta_notMem
  exact hno (h (BoundedContinuousFunction ℕ ℂ) (BoundedContinuousFunction ℕ ℂ) U V f hU hV hf hbij)

end OMA.MO244105

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244105.main) := OMA.MO244105.dis
