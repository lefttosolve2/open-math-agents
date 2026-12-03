import OMAStatements.S_mo_496236
import Mathlib

/-!
Proof of MathOverflow 496236 as stated: a `d`-rectifiable curve need not be `d₀`-rectifiable.

Take `M = ℝ¹ = EuclideanSpace ℝ (Fin 1)` and let `e : M ≃L ℝ` be the coordinate. For an order
isomorphism `G` of `ℝ`, the metric `ρ_G (x, y) = |G (e x) - G (e y)|` induces the usual topology
and is complete. Put `d₀ = ρ_id` and `d = ρ_F` with `F s = s |s|`, and let `L = ` the `d`-length.
- *Lengths and distances.* Every curve from `x` to `y` has `ρ_G`-length at least `ρ_G (x, y)`.
  The straight segment has `ρ_G`-length at most `ρ_G (x, y)`, since `G` is monotone along it, and
  it is `d₀`-rectifiable. So `d₀` is intrinsic and `d` is the intrinsic metric of `L` over
  `d₀`-rectifiable curves.
- *`L` is a length structure.* Additivity, locality and reparametrisation invariance are the
  standard properties of `eVariationOn`. Continuity of `s ↦ L γ a s` comes from
  `LocallyBoundedVariationOn.tendsto_eVariationOn_Icc_left/right` and the continuity of `γ`.
  The `d`-length of a `d₀`-rectifiable curve is finite because `F` is Lipschitz on bounded sets.
  Paths leaving a `d`-ball of radius `r` have length `≥ r`.
- *The curve.* `c s = s cos (π / s)`. Its `d₀`-length is infinite: the points `1/k` give the
  harmonic series. But `F ∘ c` is `(2 + 2π)`-Lipschitz on `[0, 1]`, so its `d`-length is finite.
-/

open OMA.S_mo_496236
open Set Filter Topology ENNReal

namespace OMA.P496236

abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- The coordinate. -/
noncomputable def e : E1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The metric `|G (e x) - G (e y)|`. -/
noncomputable def met (G : ℝ ≃o ℝ) : MetricSpace E1 :=
  MetricSpace.induced (fun x => G (e x)) (G.injective.comp e.injective) inferInstance

lemma clen_eq (G : ℝ ≃o ℝ) (γ : ℝ → E1) (a b : ℝ) :
    clen (met G) γ a b = eVariationOn (fun s => G (e (γ s))) (Icc a b) := rfl

lemma dist_met (G : ℝ ≃o ℝ) (x y : E1) :
    @dist E1 (met G).toPseudoMetricSpace.toDist x y = |G (e x) - G (e y)| := rfl

lemma topo_eq (G : ℝ ≃o ℝ) :
    (met G).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace E1) := by
  have hh : Topology.IsInducing (fun x : E1 => G (e x)) :=
    G.toHomeomorph.isInducing.comp e.toHomeomorph.isInducing
  exact hh.eq_induced.symm

lemma complete (G : ℝ ≃o ℝ) :
    @CompleteSpace E1 (met G).toPseudoMetricSpace.toUniformSpace := by
  have hiso : @Isometry E1 ℝ (met G).toPseudoMetricSpace.toPseudoEMetricSpace _
      (fun x => G (e x)) := fun x y => rfl
  have hu := @Isometry.isUniformInducing E1 ℝ (met G).toPseudoMetricSpace.toPseudoEMetricSpace _
    _ hiso
  have hs : Function.Surjective (fun x : E1 => G (e x)) :=
    G.surjective.comp e.surjective
  exact (@completeSpace_iff_isComplete_range E1 ℝ (met G).toPseudoMetricSpace.toUniformSpace _ _
    hu).2 (by rw [hs.range_eq]; exact isComplete_univ)

lemma compat (G : ℝ ≃o ℝ) : CompatComplete (inferInstance : TopologicalSpace E1) (met G) :=
  ⟨topo_eq G, complete G⟩

/-- Variation of a monotone or antitone real function. -/
lemma var_le (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal |f b - f a| := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rcases h with h | h
  · have := (h.eVariationOn_eq ha hb).le
    rw [inter_self] at this
    exact this.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  · have hneg : MonotoneOn (fun x => -f x) (Icc a b) := fun x hx y hy hxy => neg_le_neg (h hx hy hxy)
    have h1 := (hneg.eVariationOn_eq ha hb).le
    rw [inter_self] at h1
    have h2 : eVariationOn f (Icc a b) ≤ 1 * eVariationOn (fun x => -f x) (Icc a b) := by
      have := (LipschitzWith.id.neg.lipschitzOnWith (s := univ)).comp_eVariationOn_le
        (g := fun x => -f x) (s := Icc a b) (mapsTo_univ _ _)
      simpa [Function.comp_def] using this
    rw [one_mul] at h2
    refine h2.trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [abs_sub_comm]
    linarith [le_abs_self (f a - f b)]

/-- The straight segment from `x` to `y`. -/
noncomputable def seg (x y : E1) (s : ℝ) : E1 := e.symm (e x + s * (e y - e x))

lemma e_seg (x y : E1) (s : ℝ) : e (seg x y s) = e x + s * (e y - e x) := by
  simp [seg]

lemma seg_var (G : ℝ ≃o ℝ) (x y : E1) :
    eVariationOn (fun s => G (e (seg x y s))) (Icc 0 1) ≤ ENNReal.ofReal |G (e x) - G (e y)| := by
  have h := var_le (fun s => G (e (seg x y s))) zero_le_one ?_
  · simp only [e_seg, zero_mul, add_zero, one_mul, add_sub_cancel] at h
    rw [abs_sub_comm] at h
    exact h
  rcases le_total (e x) (e y) with hxy | hxy
  · left
    intro s _ t _ hst
    simp only [e_seg]
    exact G.monotone (by nlinarith)
  · right
    intro s _ t _ hst
    simp only [e_seg]
    exact G.monotone (by nlinarith)

lemma seg_cont (x y : E1) : Continuous (seg x y) := by
  unfold seg; fun_prop

/-- The intrinsic distances. -/
lemma pathDist_eq (G G' : ℝ ≃o ℝ) (x y : E1) :
    ENNReal.ofReal (@dist E1 (met G).toPseudoMetricSpace.toDist x y) =
      pathDist (inferInstance : TopologicalSpace E1) (met G') (clen (met G)) x y := by
  rw [dist_met]
  apply le_antisymm
  · refine le_iInf fun γ => le_iInf fun a => le_iInf fun b => le_iInf fun hγ => ?_
    obtain ⟨⟨hab, -, -⟩, hx, hy⟩ := hγ
    rw [clen_eq]
    have := eVariationOn.edist_le (fun s => G (e (γ s))) (s := Icc a b)
      (⟨le_rfl, hab⟩ : a ∈ Icc a b) (⟨hab, le_rfl⟩ : b ∈ Icc a b)
    rw [hx, hy, edist_dist, Real.dist_eq] at this
    exact this
  · refine iInf_le_of_le (seg x y) (iInf_le_of_le 0 (iInf_le_of_le 1 (iInf_le_of_le ?_ ?_)))
    · refine ⟨⟨zero_le_one, (seg_cont x y).continuousOn, ?_⟩, by simp [seg], by simp [seg]⟩
      rw [clen_eq]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (seg_var G' x y)
    · rw [clen_eq]
      exact seg_var G x y

/-- `F s = s |s|`. -/
def F (s : ℝ) : ℝ := s * |s|

lemma F_lip (u v : ℝ) : |F u - F v| ≤ (|u| + |v|) * |u - v| := by
  unfold F
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv]
    rw [show u * u - v * v = (u + v) * (u - v) by ring, abs_mul, abs_of_nonneg (by linarith)]
  · rw [abs_of_nonneg hu, abs_of_nonpos hv, abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ u * u - v * -v),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ u - v)]
    nlinarith
  · rw [abs_of_nonpos hu, abs_of_nonneg hv, abs_of_nonpos (by nlinarith : u * -u - v * v ≤ 0),
      abs_of_nonpos (by linarith : u - v ≤ 0)]
    nlinarith
  · rw [abs_of_nonpos hu, abs_of_nonpos hv]
    rw [show u * -u - v * -v = -(u + v) * (u - v) by ring, abs_mul, abs_of_nonneg (by linarith)]
    exact le_of_eq (by ring)

lemma F_strictMono : StrictMono F := by
  intro u v huv
  unfold F
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv]; nlinarith
  · linarith
  · rw [abs_of_nonpos hu, abs_of_nonneg hv]
    rcases hu.lt_or_eq with hu' | hu'
    · nlinarith [mul_pos (neg_pos.mpr hu') (neg_pos.mpr hu'), mul_nonneg hv hv]
    · rw [hu'] at huv ⊢; nlinarith [mul_pos huv huv]
  · rw [abs_of_nonpos hu, abs_of_nonpos hv]; nlinarith

lemma F_surj : Function.Surjective F := by
  intro y
  rcases le_total 0 y with hy | hy
  · refine ⟨Real.sqrt y, ?_⟩
    unfold F
    rw [abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
  · refine ⟨-Real.sqrt (-y), ?_⟩
    unfold F
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, Real.mul_self_sqrt (by linarith)]
    ring

/-- `F` as an order isomorphism. -/
noncomputable def Fo : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective F F_strictMono F_surj

lemma Fo_apply (s : ℝ) : Fo s = F s := rfl

/-- The `d₀`-length of a curve is the variation of its coordinate. -/
lemma clen0 (γ : ℝ → E1) (a b : ℝ) :
    clen (met (OrderIso.refl ℝ)) γ a b = eVariationOn (fun s => e (γ s)) (Icc a b) := rfl

/-- The `d`-length is finite along `d₀`-rectifiable curves. -/
lemma clenF_ne_top {γ : ℝ → E1} {a b : ℝ}
    (hγ : Rect (inferInstance : TopologicalSpace E1) (met (OrderIso.refl ℝ)) γ a b) :
    eVariationOn (fun s => F (e (γ s))) (Icc a b) ≠ ⊤ := by
  obtain ⟨hab, hc, hfin⟩ := hγ
  rw [clen0] at hfin
  have hce : ContinuousOn (fun s => e (γ s)) (Icc a b) := e.continuous.comp_continuousOn hc
  obtain ⟨R, hR⟩ := (isCompact_Icc).exists_bound_of_continuousOn hce
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR a ⟨le_rfl, hab⟩)
  have hlip : LipschitzOnWith (Real.toNNReal (2 * R)) F (Icc (-R) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
    have h1 : |u| ≤ R := abs_le.mpr ⟨hu.1, hu.2⟩
    have h2 : |v| ≤ R := abs_le.mpr ⟨hv.1, hv.2⟩
    calc |F u - F v| ≤ (|u| + |v|) * |u - v| := F_lip u v
      _ ≤ (2 * R) * |u - v| := by
          apply mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hmaps : MapsTo (fun s => e (γ s)) (Icc a b) (Icc (-R) R) := fun s hs => by
    have := hR s hs
    rw [Real.norm_eq_abs] at this
    exact ⟨(abs_le.mp this).1, (abs_le.mp this).2⟩
  have := hlip.comp_eVariationOn_le hmaps
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) this

/-- Continuity of the variation function of a continuous BV real function. -/
lemma var_cont {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hbv : eVariationOn f (Icc a b) ≠ ⊤) :
    ContinuousOn (fun s => eVariationOn f (Icc a s)) (Icc a b) := by
  have hloc : LocallyBoundedVariationOn f (Icc a b) := fun x y _ _ =>
    ne_top_of_le_ne_top hbv (eVariationOn.mono f inter_subset_left)
  have hV : ∀ s ∈ Icc a b, eVariationOn f (Icc a s) = eVariationOn f (Icc a b ∩ Icc a s) :=
    fun s hs => by
      congr 1
      ext t
      simp only [mem_Icc, mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hs.2⟩, h1, h2⟩
      · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  have hfin : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, eVariationOn f (Icc a b ∩ Icc s t) ≠ ⊤ :=
    fun s hs t ht => hloc s t hs ht
  intro s₀ hs₀
  have hsplit : Icc a b = (Icc a b ∩ Iic s₀) ∪ (Icc a b ∩ Ici s₀) := by
    rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
  rw [hsplit]
  apply ContinuousWithinAt.union
  · -- from the left
    have hins : Icc a b ∩ Iic s₀ = insert s₀ (Icc a b ∩ Iio s₀) := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_insert_iff, mem_Iio]
      constructor
      · rintro ⟨ht, h⟩
        rcases h.lt_or_eq with h | h
        · exact Or.inr ⟨ht, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨ht, h⟩)
        · exact ⟨hs₀, le_rfl⟩
        · exact ⟨ht, h.le⟩
    rw [hins, continuousWithinAt_insert_self]
    have hl := hloc.tendsto_eVariationOn_Icc_left
      ((hf s₀ hs₀).tendsto.mono_left (nhdsWithin_mono _ inter_subset_left)) hs₀
    rw [edist_self] at hl
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eVariationOn f (Icc a s₀))) hl
      (Or.inl (by rw [hV s₀ hs₀]; exact hfin a ⟨le_rfl, hs₀.1.trans hs₀.2⟩ s₀ hs₀))
    rw [tsub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have hadd := eVariationOn.Icc_add_Icc f (s := Icc a b) ht1.1 ht2.le ht1
    rw [← hV t ht1, ← hV s₀ hs₀] at hadd
    rw [← hadd, ENNReal.add_sub_cancel_right (hfin t ht1 s₀ hs₀)]
  · -- from the right
    have hins : Icc a b ∩ Ici s₀ = insert s₀ (Icc a b ∩ Ioi s₀) := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_insert_iff, mem_Ioi]
      constructor
      · rintro ⟨ht, h⟩
        rcases h.lt_or_eq with h | h
        · exact Or.inr ⟨ht, h⟩
        · exact Or.inl h.symm
      · rintro (rfl | ⟨ht, h⟩)
        · exact ⟨hs₀, le_rfl⟩
        · exact ⟨ht, h.le⟩
    rw [hins, continuousWithinAt_insert_self]
    have hr := hloc.tendsto_eVariationOn_Icc_right
      ((hf s₀ hs₀).tendsto.mono_left (nhdsWithin_mono _ inter_subset_left)) hs₀
    rw [edist_self] at hr
    have hadd' := (tendsto_const_nhds (x := eVariationOn f (Icc a s₀))).add hr
    rw [add_zero] at hadd'
    refine hadd'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have hadd := eVariationOn.Icc_add_Icc f (s := Icc a b) hs₀.1 ht2.le hs₀
    rw [← hV t ht1, ← hV s₀ hs₀] at hadd
    exact hadd

lemma image_Icc_of_mono {φ : ℝ → ℝ} {a b a' b' : ℝ} (hab' : a' ≤ b')
    (hc : ContinuousOn φ (Icc a' b')) (hm : MonotoneOn φ (Icc a' b'))
    (ha : φ a' = a) (hb : φ b' = b) : φ '' Icc a' b' = Icc a b := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    rw [← ha, ← hb]
    exact ⟨hm ⟨le_rfl, hab'⟩ ht ht.1, hm ht ⟨hab', le_rfl⟩ ht.2⟩
  · have := intermediate_value_Icc hab' hc
    rwa [ha, hb] at this

lemma image_Icc_of_anti {φ : ℝ → ℝ} {a b a' b' : ℝ} (hab' : a' ≤ b')
    (hc : ContinuousOn φ (Icc a' b')) (hm : AntitoneOn φ (Icc a' b'))
    (ha : φ a' = b) (hb : φ b' = a) : φ '' Icc a' b' = Icc a b := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    rw [← ha, ← hb]
    exact ⟨hm ht ⟨hab', le_rfl⟩ ht.2, hm ⟨le_rfl, hab'⟩ ht ht.1⟩
  · have := intermediate_value_Icc' hab' hc
    rwa [ha, hb] at this

lemma lengthStructure :
    IsLengthStructure (inferInstance : TopologicalSpace E1) (met (OrderIso.refl ℝ))
      (clen (met Fo)) := by
  refine ⟨fun γ γ' a b h => ?_, fun γ a b c hγ hc => ?_, fun γ a b hγ => ?_,
    fun γ a b φ a' b' hγ hab' hφc hφ => ?_, fun x U hU => ?_⟩
  · rw [clen_eq, clen_eq]
    exact eVariationOn.eq_of_eqOn fun s hs => by simp only [h hs]
  · rw [clen_eq, clen_eq, clen_eq]
    have := eVariationOn.Icc_add_Icc (fun s => Fo (e (γ s))) (s := univ) hc.1 hc.2 (mem_univ c)
    simp only [univ_inter] at this
    exact this.symm
  · have hfin := clenF_ne_top hγ
    obtain ⟨_, hc, _⟩ := hγ
    have hcF : ContinuousOn (fun s => F (e (γ s))) (Icc a b) := by
      have hFc : Continuous F := by unfold F; fun_prop
      exact hFc.comp_continuousOn (e.continuous.comp_continuousOn hc)
    have := var_cont hcF hfin
    simpa only [clen_eq, Fo_apply] using this
  · rw [clen_eq, clen_eq]
    rcases hφ with ⟨hm, ha, hb⟩ | ⟨hm, ha, hb⟩
    · have := eVariationOn.comp_eq_of_monotoneOn (fun s => Fo (e (γ s))) φ hm.monotoneOn
      rw [image_Icc_of_mono hab' hφc hm.monotoneOn ha hb] at this
      exact this
    · have := eVariationOn.comp_eq_of_antitoneOn (fun s => Fo (e (γ s))) φ hm.antitoneOn
      rw [image_Icc_of_anti hab' hφc hm.antitoneOn ha hb] at this
      exact this
  · rw [← topo_eq Fo] at hU
    obtain ⟨r, hr, hball⟩ := (@Metric.mem_nhds_iff E1 (met Fo).toPseudoMetricSpace x U).1 hU
    refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr, fun γ a b hγ hx hy => ?_⟩
    obtain ⟨hab, -, -⟩ := hγ
    have hd : r ≤ @dist E1 (met Fo).toPseudoMetricSpace.toDist (γ b) x := by
      by_contra h
      exact hy (hball (by simpa [Metric.mem_ball] using not_le.mp h))
    rw [dist_met] at hd
    rw [clen_eq]
    have := eVariationOn.edist_le (fun s => Fo (e (γ s))) (s := Icc a b)
      (⟨hab, le_rfl⟩ : b ∈ Icc a b) (⟨le_rfl, hab⟩ : a ∈ Icc a b)
    rw [hx, edist_dist, Real.dist_eq] at this
    exact (ENNReal.ofReal_le_ofReal hd).trans this

/-! ### The curve -/

/-- `s cos (π / s)`. -/
noncomputable def h (s : ℝ) : ℝ := s * Real.cos (Real.pi / s)

lemma h_abs (s : ℝ) : |h s| ≤ |s| := by
  unfold h
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma h_cont : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [Real.dist_eq, show h 0 = 0 by simp [h], sub_zero]
    rw [Real.dist_eq, sub_zero] at hx
    exact lt_of_le_of_lt (h_abs x) hx
  · unfold h
    exact continuousAt_id.mul
      (Real.continuous_cos.continuousAt.comp (continuousAt_const.div continuousAt_id hs))

lemma Fh_lip {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    |F (h s) - F (h t)| ≤ (2 + 2 * Real.pi) * |s - t| := by
  have hpi := Real.pi_pos
  rcases hs.1.lt_or_eq with hs0 | hs0
  · have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
    have hcos : |Real.cos (Real.pi / s) - Real.cos (Real.pi / t)| ≤
        Real.pi * (t - s) / (s * t) := by
      refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg]
      · field_simp
      · rw [sub_nonneg]
        exact div_le_div_of_nonneg_left hpi.le hs0 hst
    have hdiff : |h s - h t| ≤ (t - s) + Real.pi * (t - s) / t := by
      unfold h
      have e1 : s * Real.cos (Real.pi / s) - t * Real.cos (Real.pi / t) =
          s * (Real.cos (Real.pi / s) - Real.cos (Real.pi / t)) +
            (s - t) * Real.cos (Real.pi / t) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hs0, abs_sub_comm s t,
        abs_of_nonneg (show (0 : ℝ) ≤ t - s by linarith)]
      have h1 : s * |Real.cos (Real.pi / s) - Real.cos (Real.pi / t)| ≤
          Real.pi * (t - s) / t := by
        calc s * |Real.cos (Real.pi / s) - Real.cos (Real.pi / t)|
            ≤ s * (Real.pi * (t - s) / (s * t)) := mul_le_mul_of_nonneg_left hcos hs0.le
          _ = Real.pi * (t - s) / t := by field_simp
      have h2 : (t - s) * |Real.cos (Real.pi / t)| ≤ t - s :=
        mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one _)
      linarith
    have hsum : |h s| + |h t| ≤ 2 * t := by
      have := h_abs s; have := h_abs t
      rw [abs_of_pos hs0] at *; rw [abs_of_pos ht0] at *
      linarith
    calc |F (h s) - F (h t)| ≤ (|h s| + |h t|) * |h s - h t| := F_lip _ _
      _ ≤ (2 * t) * ((t - s) + Real.pi * (t - s) / t) :=
          mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      _ = 2 * t * (t - s) + 2 * Real.pi * (t - s) := by field_simp
      _ ≤ 2 * (t - s) + 2 * Real.pi * (t - s) := by nlinarith [ht.2]
      _ = (2 + 2 * Real.pi) * |s - t| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
  · subst hs0
    have h0 : h 0 = 0 := by simp [h]
    rw [h0, show F 0 = 0 by simp [F], zero_sub, abs_neg, zero_sub, abs_neg]
    have ht' := h_abs t
    rw [abs_of_nonneg ht.1] at ht' ⊢
    unfold F
    rw [abs_mul, abs_abs]
    have : |h t| * |h t| ≤ t := by nlinarith [abs_nonneg (h t), ht.2]
    nlinarith

lemma Fh_var : eVariationOn (fun s => F (h s)) (Icc 0 1) ≠ ⊤ := by
  have hlip : LipschitzOnWith (Real.toNNReal (2 + 2 * Real.pi)) (fun s => F (h s)) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    rcases le_total s t with hst | hst
    · exact Fh_lip hs ht hst
    · rw [abs_sub_comm (F (h s)), abs_sub_comm s]
      exact Fh_lip ht hs hst
  have h1 := hlip.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_id _)
  have h2 : eVariationOn (id : ℝ → ℝ) (Icc 0 1) ≠ ⊤ := by
    have := var_le id zero_le_one (Or.inl (monotone_id.monotoneOn _))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h2) h1

lemma h_inv_nat (k : ℕ) (hk : 0 < k) : h (1 / (k : ℝ)) = (-1) ^ k / k := by
  unfold h
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show Real.pi / (1 / (k : ℝ)) = (k : ℝ) * Real.pi by field_simp, Real.cos_nat_mul_pi]
  field_simp

lemma h_var : eVariationOn h (Icc 0 1) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun B => ?_
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (B : ℝ))).exists
  set u : ℕ → ℝ := fun i => 1 / ((N + 1 - min i N : ℕ) : ℝ) with hu
  have hpos : ∀ i, (0 : ℝ) < ((N + 1 - min i N : ℕ) : ℝ) := fun i => by
    have : 0 < N + 1 - min i N := by omega
    exact_mod_cast this
  have humono : Monotone u := by
    intro i j hij
    simp only [hu]
    apply one_div_le_one_div_of_le (hpos j)
    have : N + 1 - min j N ≤ N + 1 - min i N := by
      have := min_le_min_right N hij
      omega
    exact_mod_cast this
  have humem : ∀ i, u i ∈ Icc (0 : ℝ) 1 := fun i => by
    simp only [hu]
    refine ⟨(one_div_pos.mpr (hpos i)).le, ?_⟩
    rw [div_le_one (hpos i)]
    have : 1 ≤ N + 1 - min i N := by omega
    exact_mod_cast this
  have hsum := eVariationOn.sum_le (f := h) (n := N) humono humem
  refine le_trans ?_ hsum
  have hterm : ∀ i ∈ Finset.range N,
      ENNReal.ofReal (1 / ((N - i : ℕ) : ℝ)) ≤ edist (h (u (i + 1))) (h (u i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hk : 0 < N - i := by omega
    have e1 : u (i + 1) = 1 / ((N - i : ℕ) : ℝ) := by
      simp only [hu, show N + 1 - min (i + 1) N = N - i by omega]
    have e2 : u i = 1 / (((N - i + 1 : ℕ)) : ℝ) := by
      simp only [hu, show N + 1 - min i N = N - i + 1 by omega]
    rw [e1, e2, h_inv_nat _ hk, h_inv_nat _ (by omega), edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    set k := N - i
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [pow_succ]
    rcases neg_one_pow_eq_or ℝ k with h1 | h1 <;> rw [h1]
    · push_cast
      rw [abs_of_pos (by
        have : (0 : ℝ) < 1 / k + 1 / (k + 1) := by positivity
        calc (0 : ℝ) < 1 / k + 1 / (k + 1) := this
          _ = 1 / k - 1 * -1 / (k + 1) := by ring)]
      have : (0 : ℝ) < 1 / (k + 1) := by positivity
      calc 1 / (k : ℝ) ≤ 1 / k + 1 / (k + 1) := by linarith
        _ = 1 / k - 1 * -1 / (k + 1) := by ring
    · push_cast
      rw [abs_of_neg (by
        have : (0 : ℝ) < 1 / k + 1 / (k + 1) := by positivity
        calc -1 / (k : ℝ) - -1 * -1 / (k + 1) = -(1 / k + 1 / (k + 1)) := by ring
          _ < 0 := by linarith)]
      have : (0 : ℝ) < 1 / (k + 1) := by positivity
      calc 1 / (k : ℝ) ≤ 1 / k + 1 / (k + 1) := by linarith
        _ = -(-1 / k - -1 * -1 / (k + 1)) := by ring
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  have hrefl : ∑ i ∈ Finset.range N, 1 / ((N - i : ℕ) : ℝ) =
      ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    rw [show N - (N - 1 - i) = i + 1 by omega]
    push_cast; ring
  rw [hrefl, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hN

/-- The curve in `M`. -/
noncomputable def c (s : ℝ) : E1 := e.symm (h s)

lemma e_c (s : ℝ) : e (c s) = h s := by simp [c]

end OMA.P496236

open OMA.P496236 in
theorem OMA.solution : type_of% @OMA.S_mo_496236.main := by
  refine ⟨1, E1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    met (OrderIso.refl ℝ), met Fo, clen (met Fo), compat _, fun x y => pathDist_eq _ _ x y,
    lengthStructure, fun x y => pathDist_eq _ _ x y, compat _, c, ?_, ?_⟩
  · refine ⟨zero_le_one, (e.symm.continuous.comp h_cont).continuousOn, ?_⟩
    rw [clen_eq]
    simpa only [e_c, Fo_apply] using Fh_var
  · rintro ⟨-, -, hfin⟩
    rw [clen0] at hfin
    simp only [e_c] at hfin
    exact hfin h_var
