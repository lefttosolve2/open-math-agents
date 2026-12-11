import OMAStatements.S_mo_511926

/-!
# Escaping disks for a dense simple plane curve

A compact arc has empty planar interior because an open disk contains a copy of the
circle, whereas the circle does not embed in the real line. The closure of a relative
open subset of a dense range contains its ambient open representative. Thus a trapped
component of the range in a disk cannot contain a relative open neighborhood of its center.
-/

namespace OMA.R_mo_511926_R1

open Set Filter Topology

private theorem circle_not_injective_to_real (g : Circle → ℝ) (hg : Continuous g) :
    ¬ Function.Injective g := by
  intro hi
  have hne : (1 : Circle) ≠ -1 := by
    intro h
    have hz := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at hz
  have hgne : g 1 ≠ g (-1) := fun h => hne (hi h)
  obtain ⟨u, v, huv⟩ : ∃ u v : Circle, g u < g v := by
    rcases lt_or_gt_of_ne hgne with h | h
    · exact ⟨1, -1, h⟩
    · exact ⟨-1, 1, h⟩
  let m := (g u + g v) / 2
  have hum : g u < m := by dsimp [m]; linarith
  have hmv : m < g v := by dsimp [m]; linarith
  have hm := (isPreconnected_range hg).ordConnected.out (mem_range_self u) (mem_range_self v)
    (show m ∈ Icc (g u) (g v) from ⟨hum.le, hmv.le⟩)
  obtain ⟨w, hw⟩ := hm
  have hu : u ∈ ({w}ᶜ : Set Circle) := by
    intro hue
    have eq : u = w := by simpa using hue
    exact hum.ne ((congrArg g eq).trans hw)
  have hv : v ∈ ({w}ᶜ : Set Circle) := by
    intro hve
    have eq : v = w := by simpa using hve
    exact hmv.ne (hw.symm.trans (congrArg g eq).symm)
  have hcut := (Circle.isPathConnected_compl_singleton w).isConnected.isPreconnected.image g
    hg.continuousOn
  obtain ⟨w', hw', he⟩ := hcut.ordConnected.out (mem_image_of_mem g hu) (mem_image_of_mem g hv)
    (show m ∈ Icc (g u) (g v) from ⟨hum.le, hmv.le⟩)
  exact hw' (mem_singleton_iff.mpr (hi (he.trans hw.symm)))

private theorem compact_arc_empty_interior {f : ℝ → ℝ × ℝ} (hf : Continuous f)
    (hi : Function.Injective f) (a b : ℝ) : interior (f '' Icc a b) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let φ : Circle → ℝ × ℝ := fun z => (p.1 + r / 2 * (z : ℂ).re, p.2 + r / 2 * (z : ℂ).im)
  have hφ : Continuous φ := by fun_prop
  have hφi : Function.Injective φ := by
    intro z w h
    apply Subtype.ext
    apply Complex.ext
    · have he : r / 2 * (z : ℂ).re = r / 2 * (w : ℂ).re := by
        have hp := congrArg Prod.fst h
        change p.1 + r / 2 * (z : ℂ).re = p.1 + r / 2 * (w : ℂ).re at hp
        linarith
      exact mul_left_cancel₀ (by positivity : r / 2 ≠ 0) he
    · have he : r / 2 * (z : ℂ).im = r / 2 * (w : ℂ).im := by
        have hp := congrArg Prod.snd h
        change p.2 + r / 2 * (z : ℂ).im = p.2 + r / 2 * (w : ℂ).im at hp
        linarith
      exact mul_left_cancel₀ (by positivity : r / 2 ≠ 0) he
  have hφmem (z : Circle) : φ z ∈ f '' Icc a b := by
    apply hball
    simp only [φ, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    have hr' : 0 ≤ r / 2 := by positivity
    have hRe : |(z : ℂ).re| ≤ 1 := z.norm_coe ▸ Complex.abs_re_le_norm (z : ℂ)
    have hIm : |(z : ℂ).im| ≤ 1 := z.norm_coe ▸ Complex.abs_im_le_norm (z : ℂ)
    constructor
    · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr']
      exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hRe hr') (by linarith)
    · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr']
      exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hIm hr') (by linarith)
  let F : Icc a b → ℝ × ℝ := fun t => f t
  have hF : Continuous F := hf.comp continuous_subtype_val
  have hFi : Function.Injective F := fun _ _ h => Subtype.ext (hi h)
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e := (hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  let ψ : Circle → range F := fun z => ⟨φ z, by
    obtain ⟨t, ht, he⟩ := hφmem z
    exact ⟨⟨t, ht⟩, he⟩⟩
  have hψ : Continuous ψ := hφ.subtype_mk _
  have hψi : Function.Injective ψ := fun _ _ h => hφi (congrArg Subtype.val h)
  exact circle_not_injective_to_real (fun z => (e.symm (ψ z)).val)
    (continuous_subtype_val.comp (e.symm.continuous.comp hψ))
    (Subtype.val_injective.comp (e.symm.injective.comp hψi))

/-- A disk whose inverse image has arbitrarily late exits at both ends traps the
connected component through its center in a bounded portion of the parameter line. -/
def H1 : Prop :=
  ∀ (f : ℝ → ℝ × ℝ), Continuous f → Function.Injective f →
    ∀ (t r : ℝ), 0 < r →
      (∀ A : ℝ, ∃ s ≥ A, r ≤ dist (f s) (f t)) →
      (∀ A : ℝ, ∃ s ≤ A, r ≤ dist (f s) (f t)) →
      ∃ a b : ℝ, connectedComponentIn (range f ∩ Metric.ball (f t) r) (f t) ⊆ f '' Icc a b

/-- Neither end of a dense simple plane curve converges to one of its points. -/
def H2 : Prop :=
  ∀ (f : ℝ → ℝ × ℝ), Continuous f → Function.Injective f → Dense (range f) →
    ∀ t : ℝ, (¬ Tendsto f atTop (𝓝 (f t))) ∧ (¬ Tendsto f atBot (𝓝 (f t)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_511926.main := by
  intro trap hEnds f hf hi hd x hLoc
  obtain ⟨t, ht⟩ := x.property
  obtain ⟨hTop, hBot⟩ := hEnds f hf hi hd t
  rw [Metric.tendsto_nhds] at hTop hBot
  push Not at hTop hBot
  obtain ⟨rTop, hrTop, hTop⟩ := hTop
  obtain ⟨rBot, hrBot, hBot⟩ := hBot
  let r := min rTop rBot
  have hr : 0 < r := lt_min hrTop hrBot
  have hExitTop (A : ℝ) : ∃ s ≥ A, r ≤ dist (f s) (f t) := by
    by_contra! h
    exact hTop (eventually_atTop.mpr ⟨A, fun s hs =>
      not_le.mpr ((h s hs).trans_le (min_le_left _ _))⟩)
  have hExitBot (A : ℝ) : ∃ s ≤ A, r ≤ dist (f s) (f t) := by
    by_contra! h
    exact hBot (eventually_atBot.mpr ⟨A, fun s hs =>
      not_le.mpr ((h s hs).trans_le (min_le_right _ _))⟩)
  obtain ⟨a, b, hTrap⟩ := trap f hf hi t r hr hExitTop hExitBot
  let U : Set (range f) := Subtype.val ⁻¹' Metric.ball (f t) r
  have hxU : x ∈ U := by simpa [U, ← ht] using hr
  have hU : U ∈ 𝓝 x := (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds hxU
  obtain ⟨V, hVo, hxV, hVc, hVU⟩ := hLoc U hU
  let W : Set (ℝ × ℝ) := Subtype.val '' V
  have hxW : f t ∈ W := ⟨x, hxV, ht.symm⟩
  have hW : W ⊆ range f ∩ Metric.ball (f t) r := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.property, hVU hy⟩
  have hArc : W ⊆ f '' Icc a b :=
    (hVc.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn
      |>.subset_connectedComponentIn hxW hW).trans hTrap
  obtain ⟨O, hOo, hOV⟩ := isOpen_induced_iff.mp hVo
  have hWO : W = range f ∩ O := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ Subtype.val ⁻¹' O := by rwa [hOV]
      exact ⟨y.property, hy'⟩
    · rintro ⟨hp, hO⟩
      have hp' : (⟨p, hp⟩ : range f) ∈ V := by
        rw [← hOV]
        exact hO
      exact ⟨⟨p, hp⟩, hp', rfl⟩
  have hClosure := closure_minimal hArc (isCompact_Icc.image hf).isClosed
  rw [hWO, inter_comm] at hClosure
  have hOpenInArc := (hd.open_subset_closure_inter hOo).trans hClosure
  have hEmpty := compact_arc_empty_interior hf hi a b
  have htO := (show f t ∈ range f ∩ O by rwa [← hWO]).2
  have : f t ∈ interior (f '' Icc a b) := interior_maximal hOpenInArc hOo htO
  simp [hEmpty] at this

end OMA.R_mo_511926_R1
