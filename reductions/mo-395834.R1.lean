import OMAStatements.S_mo_395834

-- Credit: @para1lel

namespace OMA.R_mo_395834_R1

open Set Filter MeasureTheory OMA.S_mo_395834
open scoped ENNReal Topology Pointwise

private theorem solid_compact (K : Vessel) : IsCompact (solid K.vertices) :=
  K.vertices.finite_toSet.isCompact_convexHull ℝ

private theorem lid_nontrivial (K : Vessel) : K.lid.Nontrivial := by
  obtain ⟨p, hp⟩ := K.lidHasArea
  have hq : ∃ q ∈ interior (flat ⁻¹' solid K.vertices), q ≠ p := by
    by_contra! h
    have he : interior (flat ⁻¹' solid K.vertices) = {p} :=
      Set.Subset.antisymm (fun q hq ↦ by simpa using h q hq) (by simpa using hp)
    exact not_isOpen_singleton p (he ▸ isOpen_interior)
  obtain ⟨q, hq, hn⟩ := hq
  have hflat : Function.Injective flat := by
    intro a b hab
    ext i
    fin_cases i
    · exact congrArg (fun x : Space ↦ x 0) hab
    · exact congrArg (fun x : Space ↦ x 1) hab
  exact ⟨flat q, ⟨(interior_subset hq : q ∈ flat ⁻¹' solid K.vertices), rfl⟩,
    flat p, ⟨(interior_subset hp : p ∈ flat ⁻¹' solid K.vertices), rfl⟩,
    fun h ↦ hn (hflat h)⟩

private theorem intrinsic_lid_not_extreme (K : Vessel) {x : Space}
    (hx : x ∈ intrinsicInterior ℝ K.lid) : x ∉ (solid K.vertices).extremePoints ℝ := by
  intro he
  obtain ⟨u, hu, rfl⟩ := mem_intrinsicInterior.mp hx
  let A := affineSpan ℝ K.lid
  obtain ⟨a, ha, b, hb, hab⟩ := lid_nontrivial K
  obtain ⟨y, hy, hyu⟩ : ∃ y ∈ K.lid, y ≠ (u : Space) := by
    by_cases h : a = (u : Space)
    · exact ⟨b, hb, fun h' ↦ hab (h.trans h'.symm)⟩
    · exact ⟨a, ha, h⟩
  have hUi : (u : Space) ∈ A := u.property
  have hYi : y ∈ A := subset_affineSpan ℝ K.lid hy
  let g (t : ℝ) : A := ⟨AffineMap.lineMap (u : Space) y t, AffineMap.lineMap_mem t hUi hYi⟩
  have hg : Continuous g := by
    have h : Continuous (fun t : ℝ ↦ AffineMap.lineMap (u : Space) y t) := by
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    exact h.subtype_mk _
  have hg0 : g 0 = u := by ext; simp [g]
  have hU : (fun z : A ↦ (z : Space)) ⁻¹' K.lid ∈ 𝓝 u := mem_interior_iff_mem_nhds.mp hu
  have hG := (hg.tendsto' 0 u hg0).eventually hU
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp hG
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htp : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith
  have htn : -t ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq] using htp
  have hMinus : ((g (-t) : A) : Space) ∈ solid K.vertices := (hsmall htn).1
  have hPlus : ((g t : A) : Space) ∈ solid K.vertices := (hsmall htp).1
  have hseg : (u : Space) ∈ openSegment ℝ ((g (-t) : A) : Space) ((g t : A) : Space) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [g, AffineMap.lineMap_apply_module]
    module
  have hEq := he.2 hMinus hPlus hseg
  have hEq' : (-t) • (y - (u : Space)) = 0 := by
    change AffineMap.lineMap (u : Space) y (-t) = (u : Space) at hEq
    rw [AffineMap.lineMap_apply_module] at hEq
    calc
      (-t) • (y - (u : Space)) = ((1 - -t) • (u : Space) + (-t) • y) - (u : Space) := by module
      _ = 0 := by rw [hEq, sub_self]
  exact hyu (sub_eq_zero.mp ((smul_eq_zero.mp hEq').resolve_left (neg_ne_zero.mpr ht.ne')))

private theorem solid_shell (K : Vessel) : closure (convexHull ℝ K.shell) = solid K.vertices := by
  have hK := solid_compact K
  have hc : Convex ℝ (solid K.vertices) := convex_convexHull ℝ _
  have hfront : frontier (solid K.vertices) ⊆ solid K.vertices :=
    frontier_subset_closure.trans hK.isClosed.closure_subset
  have he : (solid K.vertices).extremePoints ℝ ⊆ K.shell := by
    intro x hx
    refine ⟨?_, fun hl ↦ intrinsic_lid_not_extreme K hl hx⟩
    rw [frontier, hK.isClosed.closure_eq]
    exact ⟨hx.1, fun hi ↦ Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hx⟩
  exact (closure_minimal (convexHull_min (fun _ hx ↦ hfront hx.1) hc) hK.isClosed).antisymm
    (by rw [← closure_convexHull_extremePoints hK hc]; exact closure_mono (convexHull_mono he))

private theorem solid_mono_of_shell {K : Vessel} {U : Set Space} (hU : IsClosed U)
    (hc : Convex ℝ U) (hs : K.shell ⊆ U) : solid K.vertices ⊆ U := by
  rw [← solid_shell K]
  exact closure_minimal (convexHull_min hs hc) hU

private theorem capacity_bound {P : Blank} (D : ℝ) (hDn : 0 ≤ D)
    (hD : ∀ p q : P.region, ∃ γ : C(Time, P.region), γ 0 = p ∧ γ 1 = q ∧
      eVariationOn (fun t ↦ (γ t).val) univ ≤ ENNReal.ofReal D) (w : Wrapping P) :
    w.vessel.capacity ≤ volume (Metric.closedBall (0 : Space) D) := by
  obtain ⟨p₀, hp₀⟩ := P.hasInterior
  let p : P.region := ⟨p₀, interior_subset hp₀⟩
  let c := w.motion (1, p)
  have hs : w.vessel.shell ⊆ Metric.closedBall c D := by
    intro z hz
    rw [← w.coversExactly] at hz
    obtain ⟨q, rfl⟩ := hz
    obtain ⟨γ, h0, h1, hLen⟩ := hD q p
    have hVar := eVariationOn.edist_le (fun t ↦ w.motion (1, γ t)) (mem_univ (0 : Time))
      (mem_univ (1 : Time))
    rw [w.inextensible 1 γ, h0, h1] at hVar
    have hDist := hVar.trans hLen
    exact Metric.mem_closedBall.mpr (by
      simpa [c, edist_dist, ENNReal.ofReal_le_ofReal_iff hDn] using hDist)
  rw [← Measure.addHaar_closedBall_center volume c D]
  exact measure_mono (solid_mono_of_shell Metric.isClosed_closedBall (convex_closedBall _ _) hs)

private theorem translate_volume (a : Space) (S : Set Space) : volume (a +ᵥ S) = volume S := by
  have h : a +ᵥ S = (fun x : Space ↦ -a + x) ⁻¹' S := by
    ext x
    change (∃ z ∈ S, a + z = x) ↔ -a + x ∈ S
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [← add_assoc, neg_add_cancel, zero_add] using hz
    · intro hx
      exact ⟨-a + x, hx, by simp⟩
  rw [h, measure_preimage_add]

private theorem capacity_le_thickening (K L : Vessel) (a : Space) (r : ℝ)
    (h : a +ᵥ K.shell ⊆ Metric.cthickening r (solid L.vertices)) :
    K.capacity ≤ volume (Metric.cthickening r (solid L.vertices)) := by
  let U := Metric.cthickening r (solid L.vertices)
  have hU : Convex ℝ U := (convex_convexHull ℝ _).cthickening r
  have hClosed : IsClosed U := Metric.isClosed_cthickening
  have hS : K.shell ⊆ (fun x : Space ↦ a + x) ⁻¹' U :=
    fun x hx ↦ h ⟨x, hx, rfl⟩
  have hpre : Convex ℝ ((fun x : Space ↦ a + x) ⁻¹' U) := by
    have he : (fun x : Space ↦ a + x) ⁻¹' U = -a +ᵥ U := by
      ext x
      change a + x ∈ U ↔ ∃ z ∈ U, -a + z = x
      constructor
      · intro hx
        exact ⟨a + x, hx, by simp⟩
      · rintro ⟨z, hz, rfl⟩
        simpa only [← add_assoc, add_neg_cancel, zero_add] using hz
    rw [he]
    exact hU.vadd (-a)
  have hsolid := solid_mono_of_shell (hClosed.preimage (continuous_const.add continuous_id)) hpre hS
  rw [Vessel.capacity, ← translate_volume a (solid K.vertices)]
  apply measure_mono
  rintro y ⟨x, hx, he⟩
  change a + x = y at he
  rw [← he]
  exact hsolid hx

/-- Every polygonal blank has at least one admissible wrapping. -/
def H1 : Prop := ∀ P : Blank, Nonempty (Wrapping P)

/-- There is a common finite arclength bound for paths joining any two material points. -/
def H2 : Prop := ∀ P : Blank, ∃ D : ℝ, 0 ≤ D ∧
  ∀ p q : P.region, ∃ γ : C(Time, P.region), γ 0 = p ∧ γ 1 = q ∧
    eVariationOn (fun t ↦ (γ t).val) univ ≤ ENNReal.ofReal D

/-- Sequences of increasing capacities have a reachable outer limit for their shells,
up to translations and passage to a subsequence. -/
def H3 : Prop := ∀ (P : Blank) (w : ℕ → Wrapping P),
  Monotone (fun n ↦ (w n).vessel.capacity) →
  (∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ n, (w n).vessel.capacity ≤ B) →
  ∃ (v : Wrapping P) (k : ℕ → ℕ) (a : ℕ → Space), StrictMono k ∧
    ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      a n +ᵥ (w (k n)).vessel.shell ⊆ Metric.cthickening r (solid v.vessel.vertices)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_395834.main := by
  intro hExists hLengths hLimit P
  obtain ⟨v₀⟩ := hExists P
  obtain ⟨D, hDn, hD⟩ := hLengths P
  have hne : (attainable P).Nonempty := ⟨_, mem_range_self v₀⟩
  have hbound : BddAbove (attainable P) :=
    ⟨volume (Metric.closedBall (0 : Space) D), by rintro _ ⟨w, rfl⟩; exact capacity_bound D hDn hD w⟩
  obtain ⟨u, hMono, hT, hMem⟩ := exists_seq_tendsto_sSup hne hbound
  choose w hw using hMem
  have hEq (n : ℕ) : (w n).vessel.capacity = u n := hw n
  have huMono : Monotone (fun n ↦ (w n).vessel.capacity) := by simpa only [hEq] using hMono
  have hFinite : volume (Metric.closedBall (0 : Space) D) < ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top
  obtain ⟨v, k, a, hk, hv⟩ := hLimit P w huMono
    ⟨_, hFinite, fun n ↦ capacity_bound D hDn hD (w n)⟩
  have hTk := hT.comp hk.tendsto_atTop
  have hR (r : ℝ) (hr : 0 < r) : sSup (attainable P) ≤
      volume (Metric.cthickening r (solid v.vessel.vertices)) := by
    apply le_of_tendsto hTk
    filter_upwards [hv r hr] with n hn
    rw [Function.comp_apply, ← hEq]
    exact capacity_le_thickening (w (k n)).vessel v.vessel (a n) r hn
  have ht : Tendsto (fun r ↦ volume (Metric.cthickening r (solid v.vessel.vertices)))
      (𝓝[>] (0 : ℝ)) (𝓝 v.vessel.capacity) :=
    (tendsto_measure_cthickening_of_isCompact (solid_compact v.vessel)).mono_left nhdsWithin_le_nhds
  have hFinal : sSup (attainable P) ≤ v.vessel.capacity := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hR r hr
  refine ⟨v, mem_range_self v, fun x hx ↦ ?_⟩
  exact (le_sSup hx).trans hFinal

end OMA.R_mo_395834_R1
