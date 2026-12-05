import OMAStatements.S_mo_169091

open scoped Pointwise Topology
open Filter Metric Set

namespace OMA.P_mo_169091

theorem solution : ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →L[ℝ] WeakDual ℝ X) (C : Set (WeakDual ℝ X)),
    Function.Injective T → IsClosed C →
    (∀ (r : ℝ), 0 < r → ∀ c ∈ C, r • c ∈ C) →
    (∀ c ∈ C, c ∈ Set.range T → c = 0) →
    IsClosed (C + Set.range T) := by
  intro X V _ _ _ _ _ _ T C hT_inj hC_closed hC_cone hC_inter
  rw [← closure_subset_iff_isClosed]
  intro z hz
  -- Build a proper filter on `WeakDual ℝ X × V` concentrated on `C ×ˢ univ`
  -- whose image under `(c, v) ↦ c + T v` converges to `z`.
  let φ : WeakDual ℝ X × V → WeakDual ℝ X := fun p => p.1 + T p.2
  let l : Filter (WeakDual ℝ X × V) := comap φ (𝓝 z) ⊓ 𝓟 (C ×ˢ Set.univ)
  have hl_neBot : l.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    rw [Filter.mem_comap] at hs
    obtain ⟨U, hU, hUs⟩ := hs
    rw [mem_closure_iff_nhds] at hz
    obtain ⟨w, hwU, hwmem⟩ := hz U hU
    obtain ⟨c, hc, y, ⟨v, rfl⟩, rfl⟩ := Set.mem_add.mp hwmem
    exact ⟨(c, v), hUs hwU, hc, trivial⟩
  let u : Ultrafilter (WeakDual ℝ X × V) := Ultrafilter.of l
  have hu_le : (u : Filter (WeakDual ℝ X × V)) ≤ l := Ultrafilter.of_le l
  have hu_tendsto : Tendsto φ (u : Filter (WeakDual ℝ X × V)) (𝓝 z) :=
    (tendsto_comap.mono_left inf_le_left).mono_left hu_le
  have hu_C : ∀ᶠ p in (u : Filter (WeakDual ℝ X × V)), p.1 ∈ C := by
    have hmem : C ×ˢ (Set.univ : Set V) ∈ (u : Filter (WeakDual ℝ X × V)) :=
      hu_le (mem_inf_of_right (mem_principal_self _))
    exact Filter.mem_of_superset hmem (fun p hp => hp.1)
  -- Case split on whether `‖p.2‖` is bounded along the ultrafilter `u`.
  by_cases hbdd : ∃ R : ℝ, ∀ᶠ p in (u : Filter (WeakDual ℝ X × V)), ‖p.2‖ ≤ R
  · -- Bounded case: `p.2` stays in the compact closed ball `closedBall 0 R` in `V`.
    obtain ⟨R, hR⟩ := hbdd
    have hcomp : IsCompact (closedBall (0 : V) R) := isCompact_closedBall 0 R
    have hmem_ball : ∀ᶠ p in (u : Filter (WeakDual ℝ X × V)), p.2 ∈ closedBall (0 : V) R := by
      filter_upwards [hR] with p hp
      simpa [Metric.mem_closedBall, dist_zero_right] using hp
    have hmap_le : Filter.map Prod.snd (u : Filter (WeakDual ℝ X × V)) ≤ 𝓟 (closedBall (0 : V) R) :=
      Filter.le_principal_iff.mpr hmem_ball
    obtain ⟨v, _, hv⟩ := hcomp.ultrafilter_le_nhds (u.map Prod.snd) hmap_le
    have hv_tendsto : Tendsto (fun p : WeakDual ℝ X × V => p.2) (u : Filter (WeakDual ℝ X × V)) (𝓝 v) :=
      hv
    have hTv_tendsto : Tendsto (fun p : WeakDual ℝ X × V => T p.2)
        (u : Filter (WeakDual ℝ X × V)) (𝓝 (T v)) :=
      (T.continuous.tendsto v).comp hv_tendsto
    have hc_tendsto : Tendsto (fun p : WeakDual ℝ X × V => p.1)
        (u : Filter (WeakDual ℝ X × V)) (𝓝 (z - T v)) := by
      have hsub := hu_tendsto.sub hTv_tendsto
      refine hsub.congr fun p => ?_
      dsimp only [φ]
      abel
    have hzm : z - T v ∈ C := hC_closed.mem_of_tendsto hc_tendsto hu_C
    exact ⟨z - T v, hzm, T v, ⟨v, rfl⟩, sub_add_cancel z (T v)⟩
  · -- Unbounded case: `‖p.2‖ → ∞`, rescale to get a nonzero vector in `C ∩ range T`.
    exfalso
    have hgt : ∀ R : ℝ, ∀ᶠ p in (u : Filter (WeakDual ℝ X × V)), R < ‖p.2‖ := by
      intro R
      have hnot : ¬ ∀ᶠ p in (u : Filter (WeakDual ℝ X × V)), ‖p.2‖ ≤ R := fun h => hbdd ⟨R, h⟩
      have hcompl : ∀ᶠ p in (u : Filter (WeakDual ℝ X × V)), ¬ (‖p.2‖ ≤ R) :=
        (Ultrafilter.eventually_not (f := u)).mpr hnot
      filter_upwards [hcompl] with p hp
      exact lt_of_not_ge hp
    have hnorm_top : Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖)
        (u : Filter (WeakDual ℝ X × V)) atTop := by
      rw [Filter.tendsto_atTop]
      intro R
      filter_upwards [hgt R] with p hp
      exact le_of_lt hp
    have hinv_zero : Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹)
        (u : Filter (WeakDual ℝ X × V)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnorm_top
    have hpos : ∀ᶠ p in (u : Filter (WeakDual ℝ X × V)), 0 < ‖p.2‖ := hgt 0
    -- Unit vectors `w p = ‖p.2‖⁻¹ • p.2` lie in the compact unit sphere of `V`.
    let w : WeakDual ℝ X × V → V := fun p => ‖p.2‖⁻¹ • p.2
    have hmem_sph : ∀ᶠ p in (u : Filter (WeakDual ℝ X × V)), w p ∈ Metric.sphere (0 : V) 1 := by
      filter_upwards [hpos] with p hp
      simp only [Metric.mem_sphere, dist_zero_right, w, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp]
      exact inv_mul_cancel₀ (ne_of_gt hp)
    have hcomp_sph : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
    obtain ⟨v₀, hv₀_sph, hv₀_tendsto⟩ :=
      hcomp_sph.ultrafilter_le_nhds (u.map w) (Filter.le_principal_iff.mpr hmem_sph)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv₀_sph
      norm_num at hv₀_sph
    have hsmul_zero : Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹ • φ p)
        (u : Filter (WeakDual ℝ X × V)) (𝓝 (0 : WeakDual ℝ X)) := by
      simpa using hinv_zero.smul hu_tendsto
    have hTw_tendsto : Tendsto (fun p : WeakDual ℝ X × V => T (w p))
        (u : Filter (WeakDual ℝ X × V)) (𝓝 (T v₀)) :=
      (T.continuous.tendsto v₀).comp hv₀_tendsto
    have hscaled_c : Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹ • p.1)
        (u : Filter (WeakDual ℝ X × V)) (𝓝 (-T v₀)) := by
      have hsub := hsmul_zero.sub hTw_tendsto
      rw [zero_sub] at hsub
      refine hsub.congr fun p => ?_
      dsimp only [φ, w]
      rw [smul_add, map_smul]
      abel
    have hscaled_mem : ∀ᶠ p in (u : Filter (WeakDual ℝ X × V)), ‖p.2‖⁻¹ • p.1 ∈ C := by
      filter_upwards [hpos, hu_C] with p hp hc
      exact hC_cone ‖p.2‖⁻¹ (inv_pos.mpr hp) p.1 hc
    have hneg_mem : -T v₀ ∈ C := hC_closed.mem_of_tendsto hscaled_c hscaled_mem
    have hneg_range : -T v₀ ∈ Set.range T := ⟨-v₀, by rw [map_neg]⟩
    have hzero : -T v₀ = 0 := hC_inter (-T v₀) hneg_mem hneg_range
    have hTv0 : T v₀ = T 0 := by
      rw [map_zero]
      exact neg_eq_zero.mp hzero
    exact hv₀_ne (hT_inj hTv0)

end OMA.P_mo_169091

theorem OMA.solution : type_of% @OMA.S_mo_169091.main :=
  OMA.P_mo_169091.solution
