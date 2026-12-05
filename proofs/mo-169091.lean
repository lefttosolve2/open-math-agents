import OMAStatements.S_mo_169091

/-!
# Proof for MathOverflow 169091

Proves `OMA.S_mo_169091.main`: if `C` is a weak-* closed cone in `WeakDual ℝ X` and
`T : V →L[ℝ] WeakDual ℝ X` is an injective continuous linear map from a finite-dimensional
real normed space `V` with `C ∩ Set.range T ⊆ {0}`, then `C + Set.range T` is weak-* closed.

For any `y ∈ closure (C + Set.range T)`, if `y` lies in `closure (C + T '' Metric.closedBall 0 R)`
for some `R : ℝ`, compactness of closed balls in `V` and `IsClosed.add_right_of_isCompact` place
`y` inside `C + T '' Metric.closedBall 0 R ⊆ C + Set.range T`. Otherwise `y` escapes every
bounded cylinder, producing a nontrivial filter of pairs `(c, v) ∈ C × V` with `c + T v → y`
and `‖v‖ → ∞`. Compactness of the unit sphere in `V` gives a cluster direction `u₀` with
`‖u₀‖ = 1` and `‖v‖⁻¹ • c → -T u₀`, forcing `-T u₀ ∈ C ∩ Set.range T` and contradicting the
injectivity of `T`.
-/

namespace OMA.P_mo_169091

open Filter Topology
open scoped Pointwise

/-- If a weak-* closed cone `C` meets the range of an injective continuous linear map `T` from
a finite-dimensional space only at `0`, then `C + Set.range T` is weak-* closed. -/
theorem closed_add_range_of_cone (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →L[ℝ] WeakDual ℝ X) (C : Set (WeakDual ℝ X))
    (hT_inj : Function.Injective T) (hC_closed : IsClosed C)
    (hC_cone : ∀ (r : ℝ), 0 < r → ∀ c ∈ C, r • c ∈ C)
    (hinter : ∀ c ∈ C, c ∈ Set.range T → c = 0) :
    IsClosed (C + Set.range T) := by
  refine closure_subset_iff_isClosed.mp fun y hy => ?_
  by_cases hball : ∃ R : ℝ, y ∈ closure (C + T '' Metric.closedBall (0 : V) R)
  · rcases hball with ⟨R, hyR⟩
    have hK : IsCompact (T '' Metric.closedBall (0 : V) R) :=
      (isCompact_closedBall (0 : V) R).image T.continuous
    have hclosed : IsClosed (C + T '' Metric.closedBall (0 : V) R) :=
      hC_closed.add_right_of_isCompact hK
    have hy_in : y ∈ C + T '' Metric.closedBall (0 : V) R :=
      closure_subset_iff_isClosed.mpr hclosed hyR
    exact Set.add_subset_add_left (Set.image_subset_range _ _) hy_in
  · exfalso
    push Not at hball
    let Flim : Filter (WeakDual ℝ X × V) := comap (fun p => p.1 + T p.2) (𝓝 y)
    let Fnorm : Filter (WeakDual ℝ X × V) := comap (fun p => ‖p.2‖) atTop
    let F : Filter (WeakDual ℝ X × V) := (Flim ⊓ Fnorm) ⊓ 𝓟 {p : WeakDual ℝ X × V | p.1 ∈ C}
    have hF_ne : NeBot F := by
      refine inf_principal_neBot_iff.mpr fun U hU => ?_
      rcases mem_inf_iff.mp hU with ⟨A, hA, B, hB, rfl⟩
      rcases mem_comap.mp hA with ⟨U₁, hU₁, hAU₁⟩
      rcases mem_comap.mp hB with ⟨I, hI, hBI⟩
      rcases mem_atTop_sets.mp hI with ⟨R, hRI⟩
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hsub : U₁ ∩ (C + Set.range T) ⊆ C + T '' Metric.closedBall (0 : V) R := by
        rintro x ⟨hxU₁, c, hc, _, ⟨v, rfl⟩, rfl⟩
        have hlt : ‖v‖ < R := by
          by_contra hge
          push Not at hge
          have hp_mem : (c, v) ∈ (A ∩ B) ∩ {p : WeakDual ℝ X × V | p.1 ∈ C} :=
            ⟨⟨hAU₁ hxU₁, hBI (hRI ‖v‖ hge)⟩, hc⟩
          rw [h_empty] at hp_mem
          exact hp_mem
        exact Set.add_mem_add hc ⟨v, mem_closedBall_zero_iff.mpr hlt.le, rfl⟩
      have hy_inter : y ∈ closure (U₁ ∩ (C + Set.range T)) := by
        rw [mem_closure_iff_nhds]
        intro W hW
        obtain ⟨z, ⟨hzW, hzU₁⟩, hzS⟩ :=
          mem_closure_iff_nhds.mp hy (W ∩ U₁) (inter_mem hW hU₁)
        exact ⟨z, hzW, hzU₁, hzS⟩
      exact hball R (closure_mono hsub hy_inter)
    have hF_C : ∀ᶠ p in F, p.1 ∈ C := mem_inf_of_right (mem_principal_self _)
    have hF_lim : Tendsto (fun p => p.1 + T p.2) F (𝓝 y) :=
      tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
    have hF_norm : Tendsto (fun p => ‖p.2‖) F atTop :=
      tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
    have hF_pos : ∀ᶠ p in F, 0 < ‖p.2‖ := hF_norm.eventually (eventually_gt_atTop 0)
    have hF_inv : Tendsto (fun p => ‖p.2‖⁻¹) F (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hF_norm
    let u : WeakDual ℝ X × V → V := fun p => ‖p.2‖⁻¹ • p.2
    have hF_sphere : map u F ≤ 𝓟 (Metric.sphere (0 : V) 1) := by
      refine le_principal_iff.mpr (mem_map.mpr (hF_pos.mono fun p hp => ?_))
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    obtain ⟨u₀, hu₀_sphere, hu₀_cl⟩ := (isCompact_sphere (0 : V) 1).exists_mapClusterPt hF_sphere
    let G : Filter (WeakDual ℝ X × V) := F ⊓ comap u (𝓝 u₀)
    have hG_ne : NeBot G := by
      refine neBot_inf_comap_iff_map.mpr ?_
      rw [inf_comm]
      exact hu₀_cl
    have hG_u : Tendsto u G (𝓝 u₀) := tendsto_comap.mono_left inf_le_right
    have hG_Tu : Tendsto (fun p => T (u p)) G (𝓝 (T u₀)) :=
      T.continuous.continuousAt.tendsto.comp hG_u
    have hG_inv : Tendsto (fun p => ‖p.2‖⁻¹) G (𝓝 0) := hF_inv.mono_left inf_le_left
    have hG_lim : Tendsto (fun p => p.1 + T p.2) G (𝓝 y) := hF_lim.mono_left inf_le_left
    have hG_sub : Tendsto (fun p => ‖p.2‖⁻¹ • (p.1 + T p.2) - T (u p)) G (𝓝 ((0 : ℝ) • y - T u₀)) :=
      (hG_inv.smul hG_lim).sub hG_Tu
    have hG_cone_lim : Tendsto (fun p => ‖p.2‖⁻¹ • p.1) G (𝓝 (-T u₀)) := by
      rw [zero_smul, zero_sub] at hG_sub
      refine hG_sub.congr fun p => ?_
      dsimp [u]
      rw [smul_add, T.map_smul, add_sub_cancel_right]
    have hG_mem : ∀ᶠ p in G, ‖p.2‖⁻¹ • p.1 ∈ C :=
      (hF_pos.filter_mono inf_le_left).and (hF_C.filter_mono inf_le_left) |>.mono
        fun p ⟨hp, hc⟩ => hC_cone _ (inv_pos.mpr hp) p.1 hc
    have h_neg_mem : -T u₀ ∈ C := hC_closed.mem_of_tendsto hG_cone_lim hG_mem
    have h_neg_zero : -T u₀ = 0 := hinter (-T u₀) h_neg_mem ⟨-u₀, T.map_neg u₀⟩
    have h_Tu_zero : T u₀ = 0 := neg_eq_zero.mp h_neg_zero
    have h_u₀_zero : u₀ = 0 := hT_inj (by rw [h_Tu_zero, T.map_zero])
    have h_norm_one : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_sphere
    rw [h_u₀_zero, norm_zero] at h_norm_one
    norm_num at h_norm_one

end OMA.P_mo_169091

/-- Proves `OMA.S_mo_169091.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_169091.main :=
  OMA.P_mo_169091.closed_add_range_of_cone
