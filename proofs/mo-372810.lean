import OMAStatements.S_mo_372810
import Mathlib

-- Credit: @treybeathard-jpg

namespace OMA.S_mo_372810

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable [ProperSpace E] {v : ℝ → E → E} {T L : ℝ} {X : ℝ → E}

private theorem comparison (hL : SpatialBound v T L) (hX : Trajectory v T X)
    {C : Set E} (hc : IsClosed C) (hn : C.Nonempty)
    (htan : ∀ s ∈ Ico 0 T, ∀ y ∈ C, infDist (X s) C = dist (X s) y →
      RightVelocity C y (v s y)) :
    ∀ t ∈ Icc 0 T, infDist (X t) C ≤ infDist (X 0) C * Real.exp (L * t) := by
  have hcX : ContinuousOn (fun r => infDist (X r) C) (Icc 0 T) :=
    (continuous_infDist_pt C).comp_continuousOn hX.1
  have hD : ∀ s ∈ Ico 0 T, ∀ a, L * infDist (X s) C < a →
      ∃ᶠ r in 𝓝[>] s, (r - s)⁻¹ * (infDist (X r) C - infDist (X s) C) < a := by
    intro s hs a ha
    obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hn (X s)
    obtain ⟨g,hg,hDg,hgC⟩ := htan s hs y hy he s
    have hd : HasDerivWithinAt X (v s (X s)) (Ici s) s :=
      (hX.2 s ⟨hs.1,hs.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
    have hv : ‖v s (X s) - v s y‖ < a := by
      rw [he] at ha
      exact (hL s ⟨hs.1,hs.2.le⟩ _ _).trans_lt ha
    apply ((hd.fun_sub hDg).liminf_right_slope_norm_le hv).mp
    filter_upwards [self_mem_nhdsWithin] with r hr hb
    have hp : s < r := hr
    have h₁ : infDist (X r) C ≤ ‖X r - g r‖ := by
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem (hgC r hp.le)
    rw [hg, ← dist_eq_norm (X s) y, ← he] at hb
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub h₁ le_rfl)
      (inv_nonneg.mpr (sub_nonneg.mpr hp.le))) hb
  intro t ht
  simpa only [gronwallBound_ε0, sub_zero] using
    le_gronwallBound_of_liminf_deriv_right_le (δ := infDist (X 0) C) (K := L) (ε := 0)
      hcX hD le_rfl (by intros; simp) t ht

private theorem ahead (hL : SpatialBound v T L) (hX : Trajectory v T X)
    {C : Set E} (hc : IsClosed C)
    (ha : ∀ s ∈ Ico 0 T, ∀ y ∈ C, RightVelocity C y (v s y))
    (h₀ : X 0 ∈ C) (t : ℝ) (ht : t ∈ Icc 0 T) : X t ∈ C := by
  have hn : C.Nonempty := ⟨_,h₀⟩
  have h := comparison hL hX hc hn (fun s hs y hy _ => ha s hs y hy) t ht
  rw [infDist_zero_of_mem h₀, zero_mul] at h
  exact (hc.mem_iff_infDist_zero hn).mpr (le_antisymm h infDist_nonneg)

private theorem backward (hL : SpatialBound v T L) (hX : Trajectory v T X)
    {B : Set E} (hb : IsClosed B) (hn : B.Nonempty)
    (ha : ∀ s ∈ Ioc 0 T, ∀ y ∈ B, RightVelocity B y (-v s y))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    infDist (X 0) B ≤ infDist (X t) B * Real.exp (L * t) := by
  let r := fun u : ℝ => t - u
  have hr : MapsTo r (Icc 0 t) (Icc 0 T) := by
    intro u hu
    exact ⟨sub_nonneg.mpr hu.2, (sub_le_self _ hu.1).trans ht.2⟩
  let w := fun s y => -v (r s) y
  have hl : SpatialBound w t L := by
    intro s hs y z
    simp only [w, neg_sub_neg, ← neg_sub (v (r s) y), norm_neg]
    exact hL _ (hr hs) y z
  have hx : Trajectory w t (X ∘ r) := by
    refine ⟨hX.1.comp (by unfold r; fun_prop) hr, ?_⟩
    intro u hu
    have hd : HasDerivWithinAt r (-1) (Icc 0 t) u :=
      ((hasDerivAt_id' u).const_sub t).hasDerivWithinAt
    simpa only [neg_one_smul, Function.comp_apply, w] using
      (hX.2 (r u) (hr hu)).scomp u hd hr
  have hw : ∀ s ∈ Ico 0 t, ∀ y ∈ B, RightVelocity B y (w s y) := by
    intro s hs
    exact ha (r s) ⟨sub_pos.mpr hs.2, (sub_le_self _ hs.1).trans ht.2⟩
  have e := comparison hl hx hb hn (fun s hs y hy _ => hw s hs y hy) t ⟨ht.1,le_rfl⟩
  simpa only [Function.comp_apply, r, sub_self, sub_zero] using e

private theorem short_time (hT : 0 < T) (hL : SpatialBound v T L) (hX : Trajectory v T X)
    {S : Set E} (hs : IsLocallyClosed S)
    (ha : ∀ s ∈ Ico 0 T, ∀ y ∈ S, RightVelocity S y (v s y))
    (h₀ : X 0 ∈ S) :
    ∃ δ ∈ Ioc 0 T, ∀ t ∈ Icc 0 δ, X t ∈ S := by
  obtain ⟨U,C,hu,hc,rfl⟩ := hs
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hu (X 0) h₀.1
  have hcont : ContinuousWithinAt X (Ici 0) 0 :=
    (hX.1 0 (left_mem_Icc.mpr hT.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
  have hpre : X ⁻¹' ball (X 0) (ρ/2) ∈ 𝓝[≥] (0:ℝ) :=
    hcont.preimage_mem_nhdsWithin (ball_mem_nhds _ (half_pos hρ))
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hpre
  let δ := min b T
  have hδ : δ ≤ T := min_le_right _ _
  have hm : Icc 0 δ ⊆ Icc 0 T := Icc_subset_Icc_right hδ
  have he : ∀ t ∈ Icc 0 δ, dist (X t) (X 0) < ρ/2 := fun _ ht =>
    hsub (Icc_subset_Icc_right (min_le_left b T) ht)
  have hx : Trajectory v δ X :=
    ⟨hX.1.mono hm, fun s h => (hX.2 s (hm h)).mono hm⟩
  have hl : SpatialBound v δ L := fun s h => hL s (hm h)
  have hn : C.Nonempty := ⟨X 0,h₀.2⟩
  have hy : ∀ s ∈ Ico 0 δ, ∀ y ∈ C, infDist (X s) C = dist (X s) y →
      RightVelocity C y (v s y) := by
    intro s ht y hmem hd
    have h₁ := he s ⟨ht.1,ht.2.le⟩
    have h₂ : dist (X s) y ≤ dist (X s) (X 0) := hd ▸ infDist_le_dist_of_mem h₀.2
    have hU : y ∈ U := by
      apply hball
      rw [Metric.mem_ball]
      linarith [dist_triangle y (X s) (X 0), dist_comm y (X s)]
    intro r
    obtain ⟨g,hg,hg',hgS⟩ := ha s ⟨ht.1,ht.2.trans_le hδ⟩ y ⟨hU,hmem⟩ r
    exact ⟨g,hg,hg',fun a h => (hgS a h).2⟩
  refine ⟨δ, ⟨lt_min hb hT,hδ⟩, ?_⟩
  intro t ht
  have h := comparison hl hx hc hn hy t ht
  rw [infDist_zero_of_mem h₀.2, zero_mul] at h
  exact ⟨hball (Metric.mem_ball.mpr ((he t ht).trans (half_lt_self hρ))),
    (hc.mem_iff_infDist_zero hn).mpr (le_antisymm h infDist_nonneg)⟩

private theorem trajectory (hT : 0 < T) (hL₀ : 0 ≤ L)
    (hL : SpatialBound v T L) (hv : ∀ y, ContinuousOn (fun s => v s y) (Icc 0 T))
    (hx : ContinuousOn X (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, X t = X 0 + ∫ s in (0:ℝ)..t, v s (X s)) :
    Trajectory v T X := by
  have hc : ContinuousOn (fun s => v s (X s)) (Icc 0 T) := by
    intro t ht
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,h₁⟩ := Metric.continuousWithinAt_iff.mp (hx t ht)
      (ε/(2*(L+1))) (by positivity)
    obtain ⟨η,hη,h₂⟩ := Metric.continuousWithinAt_iff.mp (hv (X t) t ht) (ε/2) (by positivity)
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro s hs h
    have hi := (lt_div_iff₀ (by positivity : 0 < 2*(L+1))).mp (h₁ hs (lt_min_iff.mp h).1)
    have hj := h₂ hs (lt_min_iff.mp h).2
    have h₃ := hL s hs (X s) (X t)
    rw [← dist_eq_norm] at h₃
    linarith [dist_triangle (v s (X s)) (v s (X t)) (v t (X t)), dist_nonneg (x := X s) (y := X t)]
  let F := fun r : ℝ => v (projIcc 0 T hT.le r) (X (projIcc 0 T hT.le r))
  have hF : Continuous F :=
    hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (projIcc 0 T hT.le x).property)
  have hF' : ∀ t ∈ Icc 0 T, F t = v t (X t) := by
    intro t ht
    simp [F, projIcc_of_mem hT.le ht]
  have hEq : ∀ t ∈ Icc 0 T, X t = X 0 + ∫ s in (0:ℝ)..t, F s := by
    intro t ht
    rw [he t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => (hF' s (Icc_subset_Icc_right ht.2 hs)).symm
  refine ⟨hx, ?_⟩
  intro t ht
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  rw [← hF' t ht]
  exact (hd.const_add (X 0)).hasDerivWithinAt.congr hEq (hEq t ht)

private theorem chart_velocity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (φ : F → E) (p u : F) (D : F →L[ℝ] E)
    (hD : HasFDerivAt φ D p) (hu : ∀ᶠ q in 𝓝 p, φ q ∈ S) :
    RightVelocity S (φ p) (D u) := by
  classical
  intro s
  let z := fun r : ℝ => p + (r - s) • u
  have he : z s = p := by simp [z]
  have hd : HasDerivAt z u s := by
    simpa only [one_smul, z] using (((hasDerivAt_id' s).sub_const s).smul_const u).const_add p
  have hf : HasFDerivAt φ D (z s) := he.symm ▸ hD
  let g := fun r => if φ (z r) ∈ S then φ (z r) else φ p
  refine ⟨g, by simp [g,he], ?_, fun r _ => ?_⟩
  · apply HasDerivAt.hasDerivWithinAt
    refine (hf.comp_hasDerivAt s hd).congr_of_eventuallyEq ?_
    have hh : Tendsto z (𝓝 s) (𝓝 p) := he ▸ hd.continuousAt
    filter_upwards [hh.eventually hu] with r hr
    exact if_pos hr
  · unfold g
    split
    · assumption
    · exact hu.self_of_nhds

end OMA.S_mo_372810

open OMA.S_mo_372810
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_372810.main := by
  intro E _ _ _
  constructor
  · intro F _ _ S φ p u D hD hu
    exact chart_velocity φ p u D hD hu
  intro v T L X hT hL₀ hL hv hx he
  have hX := trajectory hT hL₀ hL hv hx he
  refine ⟨fun _ hs ha h₀ => short_time hT hL hX hs ha h₀, ?_⟩
  intro C B hc hb ha hback h₀ t ht
  have hm := ahead hL hX hc ha h₀.1 t ht
  obtain hB | hn := B.eq_empty_or_nonempty
  · subst B
    simp [hm]
  have hi := backward hL hX hb hn hback t ht
  refine ⟨⟨hm, ?_⟩, hi⟩
  intro h
  rw [infDist_zero_of_mem h, zero_mul] at hi
  exact h₀.2 ((hb.mem_iff_infDist_zero hn).mpr (le_antisymm hi infDist_nonneg))
