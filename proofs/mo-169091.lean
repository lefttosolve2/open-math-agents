import OMAStatements.S_mo_169091
import Mathlib

-- Credit: @Oceanswave

/-!
# Closedness of the Sum of a Weak-* Closed Cone and a Finite-Dimensional Subspace

For a weak-* closed cone `C ⊆ WeakDual ℝ X` and an injective continuous linear map
`T : V →L[ℝ] WeakDual ℝ X` from a finite-dimensional real normed space `V` with
`C ∩ Set.range T ⊆ {0}`, any `w ∈ closure (C + Set.range T)` is approached along a
filter `L` on `C × V`. Either `‖v‖` does not tend to `∞` along `L`, in which case compactness
of closed balls in `V` yields a cluster point `v` with `w - T v ∈ C`, or `‖v‖ → ∞`, in which
case compactness of the unit sphere in `V` produces a nonzero `u₀` with `-T u₀ ∈ C ∩ range T`,
contradicting injectivity of `T`.
-/

open scoped Pointwise Topology

theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hT hC hcone hinter
  rw [← closure_subset_iff_isClosed]
  intro w hw
  let f : WeakDual ℝ X × V → WeakDual ℝ X := fun p => p.1 + T p.2
  have hf_img : f '' (C ×ˢ Set.univ) = C + Set.range T := by
    ext y
    rw [Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨⟨c, v⟩, ⟨hc, -⟩, rfl⟩
      exact ⟨c, hc, T v, ⟨v, rfl⟩, rfl⟩
    · rintro ⟨c, hc, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨⟨c, v⟩, ⟨hc, Set.mem_univ v⟩, rfl⟩
  let L : Filter (WeakDual ℝ X × V) := Filter.comap f (𝓝 w) ⊓ Filter.principal (C ×ˢ Set.univ)
  have : L.NeBot := by
    have h1 : (𝓝 w ⊓ Filter.map f (Filter.principal (C ×ˢ Set.univ))).NeBot := by
      rw [Filter.map_principal, hf_img]
      exact mem_closure_iff_clusterPt.mp hw
    refine Filter.neBot_iff.mpr fun hbot => (Filter.neBot_iff.mp h1) ?_
    rw [← Filter.push_pull', show Filter.comap f (𝓝 w) ⊓ Filter.principal (C ×ˢ Set.univ) = ⊥ from hbot,
      Filter.map_bot]
  have hLw : Filter.Tendsto f L (𝓝 w) := Filter.tendsto_comap.mono_left inf_le_left
  have hLC : ∀ᶠ p in L, p.1 ∈ C :=
    Filter.mem_inf_of_right (Filter.mem_principal.mpr fun _ hp => hp.1)
  by_cases htop : Filter.Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖) L Filter.atTop
  · exfalso
    have hpos : ∀ᶠ p in L, 0 < ‖p.2‖ := htop.eventually (Filter.eventually_gt_atTop 0)
    let u : WeakDual ℝ X × V → V := fun p => ‖p.2‖⁻¹ • p.2
    have hu_sphere : ∀ᶠ p in L, u p ∈ Metric.sphere (0 : V) 1 := by
      refine hpos.mono fun p hp => ?_
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    obtain ⟨u₀, hu₀_mem, hu₀⟩ :=
      (isCompact_sphere (0 : V) 1).exists_mapClusterPt_of_frequently hu_sphere.frequently
    let L' : Filter (WeakDual ℝ X × V) := L ⊓ Filter.comap u (𝓝 u₀)
    have : L'.NeBot := by
      have h1 : (Filter.map u L ⊓ 𝓝 u₀).NeBot := by
        rw [inf_comm]
        exact hu₀
      refine Filter.neBot_iff.mpr fun hbot => (Filter.neBot_iff.mp h1) ?_
      rw [← Filter.push_pull, show L ⊓ Filter.comap u (𝓝 u₀) = ⊥ from hbot, Filter.map_bot]
    have h_u : Filter.Tendsto u L' (𝓝 u₀) := Filter.tendsto_comap.mono_left inf_le_right
    have h_Tu : Filter.Tendsto (fun p => T (u p)) L' (𝓝 (T u₀)) :=
      (T.continuous.tendsto u₀).comp h_u
    have h_inv : Filter.Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹) L' (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp htop).mono_left inf_le_left
    have h_sum : Filter.Tendsto f L' (𝓝 w) := hLw.mono_left inf_le_left
    have h_scaled : Filter.Tendsto (fun p => ‖p.2‖⁻¹ • f p) L' (𝓝 0) := by
      simpa only [zero_smul] using h_inv.smul h_sum
    have h_sub : Filter.Tendsto (fun p => ‖p.2‖⁻¹ • f p - T (u p)) L' (𝓝 (-T u₀)) := by
      simpa only [zero_sub] using h_scaled.sub h_Tu
    have h_scaledC : Filter.Tendsto (fun p => ‖p.2‖⁻¹ • p.1) L' (𝓝 (-T u₀)) :=
      Filter.Tendsto.congr (fun p => by
        simp only [f, u, smul_add, map_smul, add_sub_cancel_right]) h_sub
    have h_evC : ∀ᶠ p in L', ‖p.2‖⁻¹ • p.1 ∈ C :=
      ((hpos.filter_mono inf_le_left).and (hLC.filter_mono inf_le_left)).mono
        fun p ⟨hp, hc⟩ => hcone _ (inv_pos.mpr hp) p.1 hc
    have hnegTu : -T u₀ ∈ C := hC.mem_of_tendsto h_scaledC h_evC
    have hzero : -T u₀ = 0 := hinter (-T u₀) hnegTu ⟨-u₀, map_neg T u₀⟩
    have hTu₀ : T u₀ = T 0 := by
      rw [map_zero, ← neg_eq_zero]
      exact hzero
    have hu₀_zero : u₀ = 0 := hT hTu₀
    rw [Metric.mem_sphere, dist_zero_right, hu₀_zero, norm_zero] at hu₀_mem
    exact zero_ne_one hu₀_mem
  · rw [Filter.tendsto_atTop] at htop
    rcases not_forall.mp htop with ⟨R, hR⟩
    have hfreq : ∃ᶠ p in L, p.2 ∈ Metric.closedBall (0 : V) R :=
      (Filter.not_eventually.mp hR).mono fun p hp => mem_closedBall_zero_iff.mpr (le_of_not_ge hp)
    obtain ⟨v, -, hv⟩ :=
      (isCompact_closedBall (0 : V) R).exists_mapClusterPt_of_frequently hfreq
    let L' : Filter (WeakDual ℝ X × V) := L ⊓ Filter.comap Prod.snd (𝓝 v)
    have : L'.NeBot := by
      have h1 : (Filter.map Prod.snd L ⊓ 𝓝 v).NeBot := by
        rw [inf_comm]
        exact hv
      refine Filter.neBot_iff.mpr fun hbot => (Filter.neBot_iff.mp h1) ?_
      rw [← Filter.push_pull, show L ⊓ Filter.comap Prod.snd (𝓝 v) = ⊥ from hbot, Filter.map_bot]
    have h_snd : Filter.Tendsto Prod.snd L' (𝓝 v) := Filter.tendsto_comap.mono_left inf_le_right
    have h_Tv : Filter.Tendsto (fun p : WeakDual ℝ X × V => T p.2) L' (𝓝 (T v)) :=
      (T.continuous.tendsto v).comp h_snd
    have h_sum : Filter.Tendsto f L' (𝓝 w) := hLw.mono_left inf_le_left
    have h_fst : Filter.Tendsto Prod.fst L' (𝓝 (w - T v)) :=
      Filter.Tendsto.congr (fun p => add_sub_cancel_right p.1 (T p.2)) (h_sum.sub h_Tv)
    have hwTv : w - T v ∈ C := hC.mem_of_tendsto h_fst (hLC.filter_mono inf_le_left)
    exact Set.mem_add.mpr ⟨w - T v, hwTv, T v, ⟨v, rfl⟩, sub_add_cancel w (T v)⟩
