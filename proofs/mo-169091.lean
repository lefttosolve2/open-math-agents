import OMAStatements.S_mo_169091
import Mathlib

open Filter Topology Set
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hT hC hcone hint
  have hP : ProperSpace V := FiniteDimensional.proper_real V
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨u, hSu, huy⟩ := mem_closure_iff_ultrafilter.1 hy
  classical
  have hex : ∀ z ∈ C + range T, ∃ v : V, z - T v ∈ C := by
    intro z hz
    obtain ⟨c, hc, t, ⟨v, rfl⟩, rfl⟩ := Set.mem_add.1 hz
    exact ⟨v, by rw [add_sub_cancel_right]; exact hc⟩
  let vf : WeakDual ℝ X → V := fun z =>
    if h : z ∈ C + range T then Classical.choose (hex z h) else 0
  have hvf : ∀ z ∈ C + range T, z - T (vf z) ∈ C := by
    intro z hz
    simp only [vf, dif_pos hz]
    exact Classical.choose_spec (hex z hz)
  have huy' : Tendsto (fun z => z) (u : Filter (WeakDual ℝ X)) (𝓝 y) := tendsto_id'.2 huy
  have evC : ∀ᶠ z in (u : Filter (WeakDual ℝ X)), z - T (vf z) ∈ C :=
    Filter.mem_of_superset hSu hvf
  by_cases hb : ∃ R : ℝ, {z | ‖vf z‖ ≤ R} ∈ u
  · obtain ⟨R, hR⟩ := hb
    have hK : IsCompact (Metric.closedBall (0 : V) R) := isCompact_closedBall 0 R
    obtain ⟨v0, -, hv0⟩ := hK.ultrafilter_le_nhds (u.map vf) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 <| Filter.mem_of_superset hR fun z (hz : ‖vf z‖ ≤ R) => by
        simpa [Metric.mem_closedBall] using hz)
    have hv : Tendsto vf (u : Filter (WeakDual ℝ X)) (𝓝 v0) := hv0
    have hlim : Tendsto (fun z => z - T (vf z)) (u : Filter (WeakDual ℝ X)) (𝓝 (y - T v0)) :=
      huy'.sub ((T.continuous.tendsto v0).comp hv)
    have hmem : y - T v0 ∈ C := hC.mem_of_tendsto hlim evC
    exact Set.mem_add.2 ⟨y - T v0, hmem, T v0, ⟨v0, rfl⟩, sub_add_cancel _ _⟩
  · push Not at hb
    have hbig : ∀ R : ℝ, {z | R < ‖vf z‖} ∈ u := by
      intro R
      have := (Ultrafilter.compl_mem_iff_notMem).2 (hb R)
      exact Filter.mem_of_superset this fun z (hz : z ∉ {z | ‖vf z‖ ≤ R}) =>
        show R < ‖vf z‖ by simpa using hz
    have hn : Tendsto (fun z => ‖vf z‖) (u : Filter (WeakDual ℝ X)) atTop :=
      tendsto_atTop.2 fun R => Filter.mem_of_superset (hbig R) fun z (hz : R < ‖vf z‖) => show R ≤ ‖vf z‖ from hz.le
    let w : WeakDual ℝ X → V := fun z => ‖vf z‖⁻¹ • vf z
    have hpos : ∀ᶠ z in (u : Filter (WeakDual ℝ X)), 0 < ‖vf z‖ := hbig 0
    have hsph : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
    obtain ⟨w0, hw0s, hw0⟩ := hsph.ultrafilter_le_nhds (u.map w) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      refine Filter.mem_map.2 <| Filter.mem_of_superset hpos fun z (hz : 0 < ‖vf z‖) => ?_
      simp only [mem_preimage, mem_sphere_iff_norm, sub_zero, w, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hz.ne')
    have hw : Tendsto w (u : Filter (WeakDual ℝ X)) (𝓝 w0) := hw0
    have hinv : Tendsto (fun z => ‖vf z‖⁻¹) (u : Filter (WeakDual ℝ X)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hn
    have h1 : Tendsto (fun z => ‖vf z‖⁻¹ • z) (u : Filter (WeakDual ℝ X)) (𝓝 ((0 : ℝ) • y)) :=
      hinv.smul huy'
    rw [zero_smul] at h1
    have h2 : Tendsto (fun z => ‖vf z‖⁻¹ • z - T (w z)) (u : Filter (WeakDual ℝ X))
        (𝓝 (0 - T w0)) := h1.sub ((T.continuous.tendsto w0).comp hw)
    have ev2 : ∀ᶠ z in (u : Filter (WeakDual ℝ X)), ‖vf z‖⁻¹ • z - T (w z) ∈ C := by
      filter_upwards [evC, hpos] with z hz hp
      have : ‖vf z‖⁻¹ • z - T (w z) = ‖vf z‖⁻¹ • (z - T (vf z)) := by
        simp only [w, map_smul, smul_sub]
      rw [this]
      exact hcone _ (inv_pos.2 hp) _ hz
    have hm : 0 - T w0 ∈ C := hC.mem_of_tendsto h2 ev2
    have hz : 0 - T w0 = 0 := hint _ hm ⟨-w0, by simp⟩
    have : w0 = 0 := hT (by rw [map_zero]; simpa [sub_eq_zero, eq_comm] using hz)
    rw [mem_sphere_iff_norm, sub_zero, this, norm_zero] at hw0s
    exact absurd hw0s zero_ne_one
