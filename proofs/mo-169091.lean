import OMAStatements.S_mo_169091
import Mathlib

open Filter Topology Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hinj hC hcone hint
  have hproper : ProperSpace V := FiniteDimensional.proper_real V
  rw [isClosed_iff_ultrafilter]
  intro φ u hu hmem
  let g : WeakDual ℝ X × V → WeakDual ℝ X := fun p => p.1 + T p.2
  have himg : g '' (C ×ˢ (Set.univ : Set V)) ∈ u := by
    refine Filter.mem_of_superset hmem ?_
    rintro y ⟨c, hc, z, ⟨v, rfl⟩, rfl⟩
    exact ⟨(c, v), ⟨hc, Set.mem_univ v⟩, rfl⟩
  let w : Ultrafilter (WeakDual ℝ X × V) := Ultrafilter.ofComapInfPrincipal himg
  have hwmap : w.map g = u := Ultrafilter.ofComapInfPrincipal_eq_of_map himg
  have hw1 : Tendsto g w (𝓝 φ) := by
    have h : Filter.map g (w : Filter (WeakDual ℝ X × V)) = (u : Filter (WeakDual ℝ X)) :=
      congrArg (fun a : Ultrafilter (WeakDual ℝ X) => (a : Filter (WeakDual ℝ X))) hwmap
    exact h.le.trans hu
  have hw2 : ∀ᶠ p in (w : Filter (WeakDual ℝ X × V)), p.1 ∈ C := by
    have h : C ×ˢ (Set.univ : Set V) ∈ w := Ultrafilter.ofComapInfPrincipal_mem himg
    filter_upwards [h] with p hp using hp.1
  have hT : Continuous T := T.continuous
  by_cases hb : ∃ M : ℝ, ∀ᶠ p in (w : Filter (WeakDual ℝ X × V)), ‖p.2‖ ≤ M
  · obtain ⟨M, hM⟩ := hb
    have hcomp : IsCompact (Metric.closedBall (0 : V) M) := isCompact_closedBall 0 M
    have hmemb : Metric.closedBall (0 : V) M ∈ w.map Prod.snd := by
      rw [Ultrafilter.mem_map]
      filter_upwards [hM] with p hp
      simpa using hp
    obtain ⟨v₀, -, hv₀⟩ := hcomp.ultrafilter_le_nhds' _ hmemb
    have hs : Tendsto (fun p : WeakDual ℝ X × V => p.2) w (𝓝 v₀) := hv₀
    have hTs : Tendsto (fun p : WeakDual ℝ X × V => T p.2) w (𝓝 (T v₀)) :=
      (hT.tendsto v₀).comp hs
    have h1 : Tendsto (fun p : WeakDual ℝ X × V => p.1) w (𝓝 (φ - T v₀)) := by
      refine (hw1.sub hTs).congr fun p => ?_
      simp [g]
    have hmemC : φ - T v₀ ∈ C := hC.mem_of_tendsto h1 hw2
    have h2 : φ = (φ - T v₀) + T v₀ := (sub_add_cancel _ _).symm
    rw [h2]
    exact Set.add_mem_add hmemC (Set.mem_range_self v₀)
  · exfalso
    have hbig : ∀ M : ℝ, ∀ᶠ p in (w : Filter (WeakDual ℝ X × V)), M < ‖p.2‖ := by
      intro M
      have h := Ultrafilter.eventually_not.mpr (fun h' => hb ⟨M, h'⟩)
      filter_upwards [h] with p hp using not_le.mp hp
    have hatTop : Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖) w atTop :=
      tendsto_atTop.mpr fun M => (hbig M).mono fun p hp => hp.le
    have hinv : Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹) w (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hatTop
    have hcomp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
    let un : WeakDual ℝ X × V → V := fun p => ‖p.2‖⁻¹ • p.2
    have hmemb : Metric.sphere (0 : V) 1 ∈ w.map un := by
      rw [Ultrafilter.mem_map]
      filter_upwards [hbig 0] with p hp
      simp only [Set.mem_preimage, mem_sphere_zero_iff_norm, un]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
    obtain ⟨u₀, hu₀mem, hu₀⟩ := hcomp.ultrafilter_le_nhds' _ hmemb
    have hs : Tendsto un w (𝓝 u₀) := hu₀
    have hTs : Tendsto (fun p => T (un p)) w (𝓝 (T u₀)) := (hT.tendsto u₀).comp hs
    have h0 : Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹ • g p) w (𝓝 ((0 : ℝ) • φ)) :=
      hinv.smul hw1
    have h1 : Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹ • p.1) w
        (𝓝 ((0 : ℝ) • φ - T u₀)) := by
      refine (h0.sub hTs).congr fun p => ?_
      simp [g, un, smul_add]
    have hev : ∀ᶠ p in (w : Filter (WeakDual ℝ X × V)), ‖p.2‖⁻¹ • p.1 ∈ C := by
      filter_upwards [hbig 0, hw2] with p hp hpC
      exact hcone _ (inv_pos.mpr hp) _ hpC
    have hmemC : (0 : ℝ) • φ - T u₀ ∈ C := hC.mem_of_tendsto h1 hev
    have hrange : (0 : ℝ) • φ - T u₀ ∈ Set.range T := ⟨-u₀, by simp⟩
    have hz := hint _ hmemC hrange
    have hTu : T u₀ = 0 := by simpa using hz
    have hu0 : u₀ = 0 := hinj (hTu.trans (map_zero T).symm)
    rw [mem_sphere_zero_iff_norm, hu0, norm_zero] at hu₀mem
    exact zero_ne_one hu₀mem
