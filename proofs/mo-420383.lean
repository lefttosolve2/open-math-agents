import OMAStatements.S_mo_420383

/- DerivedGauge.lean -/
section

open Set Filter
open scoped Pointwise Topology

namespace DS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point a fraction `t` of the way along the directed line from `y` to `z`. -/
def radialPoint (y z : E) (t : ℝ) : E :=
  y + t • (z - y)

theorem radialPoint_eq_combo (y z : E) (t : ℝ) :
    radialPoint y z t = (1 - t) • y + t • z := by
  simp [radialPoint, sub_smul, smul_sub]
  abel

@[simp] theorem radialPoint_zero (y z : E) : radialPoint y z 0 = y := by
  simp [radialPoint]

@[simp] theorem radialPoint_one (y z : E) : radialPoint y z 1 = z := by
  simp [radialPoint]

/-- The exit parameter of the ray from an interior point in the direction of an exterior point. -/
noncomputable def exitTime (U : Set E) (y z : E) : ℝ :=
  (gauge ((-y) +ᵥ U) (z - y))⁻¹

omit [NormedSpace ℝ E] in
private theorem gauge_translate_nhds {U : Set E} (ho : IsOpen U) {y : E} (hy : y ∈ U) :
    (-y) +ᵥ U ∈ 𝓝 0 := by
  have heq : (-y) +ᵥ U = (fun x : E => y + x) ⁻¹' U := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [heq]
  exact (ho.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hy)

private theorem gauge_translate_ge_one {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {y z : E} (hy : y ∈ U) (hz : z ∉ U) :
    1 ≤ gauge ((-y) +ᵥ U) (z - y) := by
  have heq : (-y) +ᵥ U = (fun x : E => y + x) ⁻¹' U := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hopen : IsOpen ((-y) +ᵥ U) := by
    rw [heq]
    exact ho.preimage (continuous_const.add continuous_id)
  rw [← not_lt, gauge_lt_one_iff_mem_interior ((convex_vadd (-y)).2 hc)
    (gauge_translate_nhds ho hy), hopen.interior_eq]
  rw [heq]
  simpa [add_comm (z - y) y] using hz

theorem exitTime_pos {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {y z : E} (hy : y ∈ U) (hz : z ∉ U) :
    0 < exitTime U y z :=
  inv_pos.mpr (zero_lt_one.trans_le (gauge_translate_ge_one ho hc hy hz))

theorem exitTime_le_one {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {y z : E} (hy : y ∈ U) (hz : z ∉ U) :
    exitTime U y z ≤ 1 :=
  inv_le_one_of_one_le₀ (gauge_translate_ge_one ho hc hy hz)

theorem radialPoint_mem_iff {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {y z : E} (hy : y ∈ U) (hz : z ∉ U) {t : ℝ} (ht : 0 ≤ t) :
    radialPoint y z t ∈ U ↔ t < exitTime U y z := by
  have heq : (-y) +ᵥ U = (fun x : E => y + x) ⁻¹' U := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hopen : IsOpen ((-y) +ᵥ U) := by
    rw [heq]
    exact ho.preimage (continuous_const.add continuous_id)
  have hpos := zero_lt_one.trans_le (gauge_translate_ge_one ho hc hy hz)
  have hmem : radialPoint y z t ∈ U ↔ t • (z - y) ∈ (-y) +ᵥ U := by
    rw [heq]
    rfl
  rw [hmem, ← hopen.interior_eq, ← gauge_lt_one_iff_mem_interior ((convex_vadd (-y)).2 hc)
    (gauge_translate_nhds ho hy), gauge_smul_of_nonneg ht, smul_eq_mul, exitTime]
  rw [← one_div]
  exact (lt_div_iff₀ hpos).symm

theorem radialPoint_closure_iff {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {y z : E} (hy : y ∈ U) (hz : z ∉ U) {t : ℝ} (ht : 0 ≤ t) :
    radialPoint y z t ∈ closure U ↔ t ≤ exitTime U y z := by
  have hpos := zero_lt_one.trans_le (gauge_translate_ge_one ho hc hy hz)
  have hmem : radialPoint y z t ∈ closure U ↔ t • (z - y) ∈ closure ((-y) +ᵥ U) := by
    rw [closure_vadd, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    rfl
  rw [hmem, ← gauge_le_one_iff_mem_closure ((convex_vadd (-y)).2 hc)
    (gauge_translate_nhds ho hy), gauge_smul_of_nonneg ht, smul_eq_mul, exitTime]
  rw [← one_div]
  exact (le_div_iff₀ hpos).symm

theorem continuous_radialPoint_pair (t : ℝ) :
    Continuous (fun p : E × E => radialPoint p.1 p.2 t) :=
  continuous_fst.add (continuous_const.smul (continuous_snd.sub continuous_fst))

theorem continuousOn_exitTime {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U) :
    ContinuousOn (fun p : E × E => exitTime U p.1 p.2) (U ×ˢ Uᶜ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro p
  have hy : p.val.1 ∈ U := p.prop.1
  have hz : p.val.2 ∉ U := p.prop.2
  change Tendsto (fun q : ↥(U ×ˢ Uᶜ) => exitTime U q.val.1 q.val.2)
    (𝓝 p) (𝓝 (exitTime U p.val.1 p.val.2))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : 0 ≤ a
    · let O := (fun q : ↥(U ×ˢ Uᶜ) => radialPoint q.val.1 q.val.2 a) ⁻¹' U
      have hopen : IsOpen O :=
        ho.preimage ((continuous_radialPoint_pair a).comp continuous_subtype_val)
      have hp : p ∈ O := (radialPoint_mem_iff ho hc hy hz ha0).mpr ha
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact (radialPoint_mem_iff ho hc q.prop.1 q.prop.2 ha0).mp hq
    · exact Eventually.of_forall (fun q =>
        (lt_of_not_ge ha0).trans (exitTime_pos ho hc q.prop.1 q.prop.2))
  · intro b hb
    have hb0 : 0 ≤ b := (exitTime_pos ho hc hy hz).le.trans hb.le
    let O := (fun q : ↥(U ×ˢ Uᶜ) => radialPoint q.val.1 q.val.2 b) ⁻¹' (closure U)ᶜ
    have hopen : IsOpen O :=
      isClosed_closure.isOpen_compl.preimage
        ((continuous_radialPoint_pair b).comp continuous_subtype_val)
    have hp : p ∈ O := fun h => (not_le_of_gt hb) ((radialPoint_closure_iff ho hc hy hz hb0).mp h)
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact lt_of_not_ge (fun h => hq ((radialPoint_closure_iff ho hc q.prop.1 q.prop.2 hb0).mpr h))

theorem exists_exitTime_uniform_lower {U K P : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hP : IsCompact P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, ∀ z ∈ P, z ∉ U → ε ≤ exitTime U y z := by
  have hs : IsCompact (K ×ˢ (P ∩ Uᶜ)) := hK.prod (hP.inter_right ho.isClosed_compl)
  have hsub : K ×ˢ (P ∩ Uᶜ) ⊆ U ×ˢ Uᶜ :=
    fun _ hp => ⟨hKU hp.1, hp.2.2⟩
  obtain ⟨ε, hε, hbound⟩ := hs.exists_forall_le'
    ((continuousOn_exitTime ho hc).mono hsub)
    (fun _ hp => exitTime_pos ho hc (hKU hp.1) hp.2.2)
  exact ⟨ε, hε, fun y hy z hz hzu => hbound (y, z) ⟨hy, hz, hzu⟩⟩

/-- The Minkowski gauge of the translate of `U` based at `y`. -/
noncomputable def movingGauge (U : Set E) (y v : E) : ℝ :=
  gauge ((-y) +ᵥ U) v

theorem movingGauge_nonneg (U : Set E) (y v : E) :
    0 ≤ movingGauge U y v :=
  gauge_nonneg _

@[simp] theorem movingGauge_zero (U : Set E) (y : E) : movingGauge U y 0 = 0 :=
  gauge_zero

theorem movingGauge_smul_of_nonneg (U : Set E) (y v : E) {t : ℝ} (ht : 0 ≤ t) :
    movingGauge U y (t • v) = t * movingGauge U y v :=
  gauge_smul_of_nonneg ht v

theorem add_mem_iff_movingGauge_lt_one {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {y : E} (hy : y ∈ U) {v : E} :
    y + v ∈ U ↔ movingGauge U y v < 1 := by
  have heq : (-y) +ᵥ U = (fun x : E => y + x) ⁻¹' U := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hopen : IsOpen ((-y) +ᵥ U) := by
    rw [heq]
    exact ho.preimage (continuous_const.add continuous_id)
  rw [movingGauge, gauge_lt_one_iff_mem_interior ((convex_vadd (-y)).2 hc)
    (gauge_translate_nhds ho hy), hopen.interior_eq, heq]
  rfl

theorem add_mem_closure_iff_movingGauge_le_one {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {y : E} (hy : y ∈ U) {v : E} :
    y + v ∈ closure U ↔ movingGauge U y v ≤ 1 := by
  rw [movingGauge, gauge_le_one_iff_mem_closure ((convex_vadd (-y)).2 hc)
    (gauge_translate_nhds ho hy), closure_vadd, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]

theorem add_scaled_mem_iff_movingGauge_lt {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {y : E} (hy : y ∈ U) {v : E} {a : ℝ} (ha : 0 < a) :
    y + a⁻¹ • v ∈ U ↔ movingGauge U y v < a := by
  rw [add_mem_iff_movingGauge_lt_one ho hc hy, movingGauge_smul_of_nonneg _ _ _ (inv_nonneg.mpr ha.le),
    mul_comm, ← div_eq_mul_inv, div_lt_iff₀ ha, one_mul]

theorem add_scaled_mem_closure_iff_movingGauge_le {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {y : E} (hy : y ∈ U) {v : E} {a : ℝ} (ha : 0 < a) :
    y + a⁻¹ • v ∈ closure U ↔ movingGauge U y v ≤ a := by
  rw [add_mem_closure_iff_movingGauge_le_one ho hc hy,
    movingGauge_smul_of_nonneg _ _ _ (inv_nonneg.mpr ha.le),
    mul_comm, ← div_eq_mul_inv, div_le_iff₀ ha, one_mul]

theorem continuousOn_movingGauge {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U) :
    ContinuousOn (fun p : E × E => movingGauge U p.1 p.2) (U ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro p
  have hy : p.val.1 ∈ U := p.prop.1
  change Tendsto (fun q : ↥(U ×ˢ univ) => movingGauge U q.val.1 q.val.2)
    (𝓝 p) (𝓝 (movingGauge U p.val.1 p.val.2))
  have hsegment (a : ℝ) : Continuous (fun q : ↥(U ×ˢ univ) =>
      q.val.1 + a⁻¹ • q.val.2) :=
    (continuous_fst.add (continuous_const.smul continuous_snd)).comp continuous_subtype_val
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall (fun q => ha0.trans_le (movingGauge_nonneg U q.val.1 q.val.2))
    · obtain ⟨b, hab, hbp⟩ := exists_between ha
      have hb : 0 < b := (le_of_not_gt ha0).trans_lt hab
      let O := (fun q : ↥(U ×ˢ univ) => q.val.1 + b⁻¹ • q.val.2) ⁻¹' (closure U)ᶜ
      have hopen : IsOpen O := isClosed_closure.isOpen_compl.preimage (hsegment b)
      have hp : p ∈ O := fun h =>
        (not_le_of_gt hbp) ((add_scaled_mem_closure_iff_movingGauge_le ho hc hy hb).mp h)
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact hab.trans (lt_of_not_ge (fun h =>
        hq ((add_scaled_mem_closure_iff_movingGauge_le ho hc q.prop.1 hb).mpr h)))
  · intro b hb
    have hb0 : 0 < b := (movingGauge_nonneg U p.val.1 p.val.2).trans_lt hb
    let O := (fun q : ↥(U ×ˢ univ) => q.val.1 + b⁻¹ • q.val.2) ⁻¹' U
    have hopen : IsOpen O := ho.preimage (hsegment b)
    have hp : p ∈ O := (add_scaled_mem_iff_movingGauge_lt ho hc hy hb0).mpr hb
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (add_scaled_mem_iff_movingGauge_lt ho hc q.prop.1 hb0).mp hq

end DS

end

/- DerivedConeWeights.lean -/
section

open scoped BigOperators
open Set

namespace DS

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]

noncomputable def coneAtom (q : I) : I → ℝ := by
  classical exact Pi.single q 1

noncomputable def coneBlend (q : I) (s : ℝ) (w : I → ℝ) : I → ℝ :=
  (1 - s) • coneAtom q + s • w

noncomputable def coneTrim (q : I) (w : I → ℝ) : I → ℝ :=
  (1 - w q)⁻¹ • (w - w q • coneAtom q)

noncomputable def coneSum (center : I → E) (w : I → ℝ) : E :=
  ∑ i, w i • center i

omit [Fintype I] in
@[simp] theorem coneAtom_same (q : I) : coneAtom q q = 1 := by
  classical simp [coneAtom]

omit [Fintype I] in
theorem coneAtom_other {q i : I} (hi : i ≠ q) : coneAtom q i = 0 := by
  classical simp [coneAtom, hi]

theorem coneAtom_mem (q : I) : coneAtom q ∈ stdSimplex ℝ I := by
  classical exact single_mem_stdSimplex ℝ q

@[simp] theorem coneSum_atom (center : I → E) (q : I) :
    coneSum center (coneAtom q) = center q := by
  classical
  simp [coneSum, coneAtom, Pi.single_apply]

theorem coneSum_blend (center : I → E) (q : I) (s : ℝ) (w : I → ℝ) :
    coneSum center (coneBlend q s w) = (1 - s) • center q + s • coneSum center w := by
  simp only [coneSum, coneBlend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [← coneSum, coneSum_atom]

theorem coneBlend_mem {q : I} {s : ℝ} {w : I → ℝ} (hs : s ∈ Icc 0 1)
    (hw : w ∈ stdSimplex ℝ I) : coneBlend q s w ∈ stdSimplex ℝ I := by
  apply convex_stdSimplex ℝ I (coneAtom_mem q) hw (sub_nonneg.mpr hs.2) hs.1
  ring

@[simp] theorem coneTrim_same (q : I) (w : I → ℝ) : coneTrim q w q = 0 := by
  simp [coneTrim]

theorem coneTrim_other {q i : I} (hi : i ≠ q) (w : I → ℝ) :
    coneTrim q w i = (1 - w q)⁻¹ * w i := by
  simp [coneTrim, coneAtom_other hi]

theorem coneTrim_mem {q : I} {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I)
    (hq : w q < 1) : coneTrim q w ∈ stdSimplex ℝ I := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i = q
    · simp [hi]
    · rw [coneTrim_other hi]
      exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq.le)) (hw.1 i)
  · have hsum : ∑ i, coneAtom q i = 1 := (coneAtom_mem q).2
    change (∑ i, coneTrim q w i) = 1
    simp only [coneTrim, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2, hsum, mul_one]
    exact inv_mul_cancel₀ (sub_pos.mpr hq).ne'

theorem coneTrim_nonzero {q i : I} {w : I → ℝ} (hi : coneTrim q w i ≠ 0) :
    i ≠ q ∧ w i ≠ 0 := by
  have hne : i ≠ q := fun h => hi (h ▸ coneTrim_same q w)
  exact ⟨hne, fun h => hi (by simp [coneTrim_other hne, h])⟩

theorem coneBlend_trim (q : I) {w : I → ℝ} (hq : w q < 1) :
    coneBlend q (1 - w q) (coneTrim q w) = w := by
  funext i
  have hn : 1 - w q ≠ 0 := (sub_pos.mpr hq).ne'
  simp only [coneBlend, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = q
  · subst i
    simp
  · rw [coneAtom_other hi, coneTrim_other hi]
    field_simp
    simp

theorem coneAtom_eq_of_one {q : I} {w : I → ℝ}
    (hw : w ∈ stdSimplex ℝ I) (hq : w q = 1) : w = coneAtom q := by
  classical
  funext i
  by_cases hi : i = q
  · simpa [hi] using hq
  · have hsum : (∑ j ∈ Finset.univ.erase q, w j) = 0 := by
      have he := Finset.sum_erase_add (s := Finset.univ) w (Finset.mem_univ q)
      rw [hw.2, hq] at he
      linarith
    have hle : w i ≤ ∑ j ∈ Finset.univ.erase q, w j :=
      Finset.single_le_sum (fun j _ => hw.1 j) (by simp [hi])
    rw [hsum] at hle
    rw [coneAtom_other hi]
    exact le_antisymm hle (hw.1 i)

variable [PartialOrder I]

def coneChain (w : I → ℝ) : Prop :=
  ∀ i j, w i ≠ 0 → w j ≠ 0 → i ≤ j ∨ j ≤ i

def coneTop (w : I → ℝ) (q : I) : Prop :=
  w q ≠ 0 ∧ ∀ i, w i ≠ 0 → i ≤ q

omit [Fintype I] in
theorem coneTop_unique {w : I → ℝ} {q r : I} (hq : coneTop w q) (hr : coneTop w r) :
    q = r :=
  le_antisymm (hr.2 q hq.1) (hq.2 r hr.1)

theorem coneTop_exists {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) (hc : coneChain w) :
    ∃ q, coneTop w q := by
  classical
  have hne : (Finset.univ.filter fun i => w i ≠ 0).Nonempty := by
    by_contra he
    have hz : ∀ i, w i = 0 := by
      intro i
      by_contra h
      exact he ⟨i, by simp [h]⟩
    have := hw.2
    simp [hz] at this
  obtain ⟨q, hq, hmax⟩ := Finset.exists_maximal hne
  have hq' : w q ≠ 0 := (Finset.mem_filter.mp hq).2
  refine ⟨q, hq', fun i hi => ?_⟩
  rcases hc i q hi hq' with h | h
  · exact h
  · exact hmax (by simp [hi]) h

theorem coneAtom_top (q : I) : coneTop (coneAtom q) q := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases h : i = q
  · exact h.le
  · exact (hi (coneAtom_other h)).elim

theorem coneAtom_chain (q : I) : coneChain (coneAtom q) := by
  intro i j hi hj
  have hi' : i = q := by
    by_contra h
    exact hi (coneAtom_other h)
  have hj' : j = q := by
    by_contra h
    exact hj (coneAtom_other h)
  simp [hi', hj']

theorem coneTrim_chain {q : I} {w : I → ℝ} (hc : coneChain w) :
    coneChain (coneTrim q w) :=
  fun i j hi hj => hc i j (coneTrim_nonzero hi).2 (coneTrim_nonzero hj).2

theorem coneTrim_lt {q r : I} {w : I → ℝ}
    (hq : coneTop w q) (hr : coneTop (coneTrim q w) r) : r < q := by
  obtain ⟨hne, hn⟩ := coneTrim_nonzero hr.1
  exact lt_of_le_of_ne (hq.2 r hn) hne

omit [PartialOrder I] in
theorem coneBlend_nonzero {q i : I} {s : ℝ} {w : I → ℝ}
    (hi : coneBlend q s w i ≠ 0) : i = q ∨ w i ≠ 0 := by
  by_cases h : i = q
  · exact Or.inl h
  · exact Or.inr fun hz => hi (by simp [coneBlend, coneAtom_other h, hz])

theorem coneBlend_of_lt {q r : I} {s : ℝ} {w : I → ℝ} (hqr : r < q)
    (hs : s < 1) (ht : coneTop w r) (hc : coneChain w) :
    coneTop (coneBlend q s w) q ∧ coneChain (coneBlend q s w) := by
  have hz : w q = 0 := by
    by_contra hn
    exact (not_le_of_gt hqr) (ht.2 q hn)
  have hupper (i : I) (hi : w i ≠ 0) : i ≤ q :=
    (ht.2 i hi).trans hqr.le
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [coneBlend, hz] using (sub_pos.mpr hs).ne'
  · intro i hi
    rcases coneBlend_nonzero hi with rfl | hi
    · exact le_rfl
    · exact hupper i hi
  · intro i j hi hj
    rcases coneBlend_nonzero hi with hi | hi
    · rcases coneBlend_nonzero hj with hj | hj
      · exact Or.inl (hi.trans hj.symm).le
      · exact Or.inr (hi ▸ hupper j hj)
    · rcases coneBlend_nonzero hj with hj | hj
      · exact Or.inl (hj ▸ hupper i hi)
      · exact hc i j hi hj

end DS

end

/- DerivedCone.lean -/
section

open scoped BigOperators
open Set

namespace DS

variable {I E : Type*}
variable [Fintype I] [PartialOrder I] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

structure ConeCells (cell : I → Set E) (center : I → E) : Prop where
  monotone_cells : Monotone cell
  convex_cell : ∀ q, Convex ℝ (cell q)
  center_in : ∀ q, center q ∈ intrinsicInterior ℝ (cell q)
  inner_injective : ∀ {q r x}, x ∈ intrinsicInterior ℝ (cell q) →
    x ∈ intrinsicInterior ℝ (cell r) → q = r
  mix_in : ∀ {q : I} {y : E} {s : ℝ}, y ∈ cell q → 0 ≤ s → s < 1 →
    (1 - s) • center q + s • y ∈ intrinsicInterior ℝ (cell q)
  radial_exists : ∀ {q x}, x ∈ intrinsicInterior ℝ (cell q) → x ≠ center q →
    ∃ r < q, ∃ y ∈ intrinsicInterior ℝ (cell r), ∃ s ∈ Ioo (0 : ℝ) 1,
      x = (1 - s) • center q + s • y
  radial_unique : ∀ {q j k : I} {y z : E} {s t : ℝ}, j < q → k < q →
    y ∈ intrinsicInterior ℝ (cell j) → z ∈ intrinsicInterior ℝ (cell k) →
    0 < s → 0 < t →
    (1 - s) • center q + s • y = (1 - t) • center q + t • z → s = t ∧ y = z

omit [PartialOrder I] [TopologicalSpace E] in
theorem coneSum_mem {S : Set E} (hS : Convex ℝ S) {center : I → E} {w : I → ℝ}
    (hw : w ∈ stdSimplex ℝ I) (h : ∀ i, w i ≠ 0 → center i ∈ S) :
    coneSum center w ∈ S := by
  classical
  let A := Finset.univ.filter (fun i => w i ≠ 0)
  have hA : A ⊆ Finset.univ := Finset.subset_univ _
  have hwA : ∑ i ∈ A, w i = 1 := by
    rw [Finset.sum_subset hA, hw.2]
    intro i _ hi
    by_contra hz
    exact hi (by simpa [A] using hz)
  have hsum : coneSum center w = ∑ i ∈ A, w i • center i := by
    unfold coneSum
    symm
    apply Finset.sum_subset hA
    intro i _ hi
    have hz : w i = 0 := by
      by_contra hz
      exact hi (by simpa [A] using hz)
    simp [hz]
  rw [hsum]
  exact hS.sum_mem (fun i _ => hw.1 i) hwA
    (fun i hi => h i (Finset.mem_filter.mp hi).2)

variable {cell : I → Set E} {center : I → E}

theorem coneSum_mem_cell (C : ConeCells cell center) {w : I → ℝ} {q : I}
    (hw : w ∈ stdSimplex ℝ I) (hq : coneTop w q) :
    coneSum center w ∈ cell q :=
  coneSum_mem (C.convex_cell q) hw (fun i hi =>
    C.monotone_cells (hq.2 i hi) (intrinsicInterior_subset (C.center_in i)))

theorem coneSum_mem_ri (C : ConeCells cell center) {w : I → ℝ} {q : I}
    (hw : w ∈ stdSimplex ℝ I) (hq : coneTop w q) :
    coneSum center w ∈ intrinsicInterior ℝ (cell q) := by
  by_cases h1 : w q = 1
  · rw [coneAtom_eq_of_one hw h1, coneSum_atom]
    exact C.center_in q
  · have ht : w q < 1 := (mem_Icc_of_mem_stdSimplex hw q).2.lt_of_ne h1
    have hs : 0 < w q := lt_of_le_of_ne (hw.1 q) hq.1.symm
    have hmem : coneSum center (coneTrim q w) ∈ cell q :=
      coneSum_mem (C.convex_cell q) (coneTrim_mem hw ht) (fun i hi =>
        C.monotone_cells (hq.2 i (coneTrim_nonzero hi).2)
          (intrinsicInterior_subset (C.center_in i)))
    rw [← coneBlend_trim q ht, coneSum_blend]
    exact C.mix_in hmem (sub_nonneg.mpr ht.le) (sub_lt_self (1 : ℝ) hs)

theorem cone_exists_of_ri (C : ConeCells cell center) (q : I) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (cell q)) :
    ∃ w : I → ℝ, w ∈ stdSimplex ℝ I ∧ coneChain w ∧ coneTop w q ∧ coneSum center w = x := by
  have : WellFoundedLT I := ⟨Finite.wellFounded_of_trans_of_irrefl (· < ·)⟩
  induction q using WellFoundedLT.induction generalizing x with
  | ind q ih =>
    by_cases hxc : x = center q
    · exact ⟨coneAtom q, coneAtom_mem q, coneAtom_chain q, coneAtom_top q,
        (coneSum_atom center q).trans hxc.symm⟩
    · obtain ⟨r, hr, y, hy, s, hs, hxy⟩ := C.radial_exists hx hxc
      obtain ⟨v, hv, hvc, hvr, hvy⟩ := ih r hr hy
      obtain ⟨ht, hch⟩ := coneBlend_of_lt hr hs.2 hvr hvc
      refine ⟨coneBlend q s v, coneBlend_mem ⟨hs.1.le, hs.2.le⟩ hv, hch, ht, ?_⟩
      rw [coneSum_blend, hvy, hxy]

omit [Fintype I] [PartialOrder I] [TopologicalSpace E] in
private theorem cone_mix_ne_center {c y : E} {s : ℝ} (hs : 0 < s) (hy : y ≠ c) :
    (1 - s) • c + s • y ≠ c := by
  intro h
  have hmix : c + s • (y - c) = (1 - s) • c + s • y := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hz : s • (y - c) = 0 :=
    add_left_cancel ((hmix.trans h).trans (add_zero c).symm)
  exact hy (sub_eq_zero.mp ((smul_eq_zero_iff_right hs.ne').mp hz))

omit [PartialOrder I] [TopologicalSpace E] in
theorem coneSum_trim_eq (center : I → E) {q : I} {w : I → ℝ} (hq : w q < 1) :
    coneSum center w = (1 - (1 - w q)) • center q +
      (1 - w q) • coneSum center (coneTrim q w) := by
  conv_lhs => rw [← coneBlend_trim q hq]
  exact coneSum_blend center q (1 - w q) (coneTrim q w)

private theorem coneSum_ne_center (C : ConeCells cell center) {q : I} {w : I → ℝ}
    (hw : w ∈ stdSimplex ℝ I) (hc : coneChain w) (hq : coneTop w q) (hlt : w q < 1) :
    coneSum center w ≠ center q := by
  obtain ⟨r, hr⟩ := coneTop_exists (coneTrim_mem hw hlt) (coneTrim_chain (q := q) hc)
  have hrq := coneTrim_lt hq hr
  have hy := coneSum_mem_ri C (coneTrim_mem hw hlt) hr
  have hyne : coneSum center (coneTrim q w) ≠ center q := by
    intro he
    have hqr := C.inner_injective (he ▸ hy) (C.center_in q)
    exact hrq.ne hqr
  rw [coneSum_trim_eq center hlt]
  exact cone_mix_ne_center (sub_pos.mpr hlt) hyne

theorem cone_unique_of_top (C : ConeCells cell center) (q : I) {w v : I → ℝ}
    (hw : w ∈ stdSimplex ℝ I) (hv : v ∈ stdSimplex ℝ I)
    (hwc : coneChain w) (hvc : coneChain v) (hwq : coneTop w q) (hvq : coneTop v q)
    (heq : coneSum center w = coneSum center v) : w = v := by
  have : WellFoundedLT I := ⟨Finite.wellFounded_of_trans_of_irrefl (· < ·)⟩
  induction q using WellFoundedLT.induction generalizing w v with
  | ind q ih =>
    rcases (mem_Icc_of_mem_stdSimplex hw q).2.lt_or_eq with hwlt | hwe
    · rcases (mem_Icc_of_mem_stdSimplex hv q).2.lt_or_eq with hvlt | hve
      · have hw' := coneTrim_mem hw hwlt
        have hv' := coneTrim_mem hv hvlt
        have hwc' := coneTrim_chain (q := q) hwc
        have hvc' := coneTrim_chain (q := q) hvc
        obtain ⟨j, hj⟩ := coneTop_exists hw' hwc'
        obtain ⟨k, hk⟩ := coneTop_exists hv' hvc'
        have hjq := coneTrim_lt hwq hj
        have hkq := coneTrim_lt hvq hk
        have hyj := coneSum_mem_ri C hw' hj
        have hyk := coneSum_mem_ri C hv' hk
        rw [coneSum_trim_eq center hwlt, coneSum_trim_eq center hvlt] at heq
        obtain ⟨heqS, heqY⟩ := C.radial_unique hjq hkq hyj hyk
          (sub_pos.mpr hwlt) (sub_pos.mpr hvlt) heq
        have hjk : j = k := C.inner_injective (heqY ▸ hyj) hyk
        subst k
        have htrim : coneTrim q w = coneTrim q v :=
          ih j hjq hw' hv' hwc' hvc' hj hk heqY
        calc
          w = coneBlend q (1 - w q) (coneTrim q w) := (coneBlend_trim q hwlt).symm
          _ = coneBlend q (1 - v q) (coneTrim q v) := by rw [heqS, htrim]
          _ = v := coneBlend_trim q hvlt
      · rw [coneAtom_eq_of_one hv hve, coneSum_atom] at heq
        exact ((coneSum_ne_center C hw hwc hwq hwlt) heq).elim
    · rcases (mem_Icc_of_mem_stdSimplex hv q).2.lt_or_eq with hvlt | hve
      · rw [coneAtom_eq_of_one hw hwe, coneSum_atom] at heq
        exact ((coneSum_ne_center C hv hvc hvq hvlt) heq.symm).elim
      · exact (coneAtom_eq_of_one hw hwe).trans (coneAtom_eq_of_one hv hve).symm

theorem coneSum_injective (C : ConeCells cell center) {w v : I → ℝ}
    (hw : w ∈ stdSimplex ℝ I) (hv : v ∈ stdSimplex ℝ I) (hwc : coneChain w)
    (hvc : coneChain v) (heq : coneSum center w = coneSum center v) : w = v := by
  obtain ⟨q, hq⟩ := coneTop_exists hw hwc
  obtain ⟨r, hr⟩ := coneTop_exists hv hvc
  have hqr : q = r := C.inner_injective (heq ▸ coneSum_mem_ri C hw hq)
    (coneSum_mem_ri C hv hr)
  subst r
  exact cone_unique_of_top C q hw hv hwc hvc hq hr heq

theorem coneSum_image (C : ConeCells cell center) :
    coneSum center '' (stdSimplex ℝ I ∩ {w | coneChain w}) = ⋃ q, intrinsicInterior ℝ (cell q) := by
  ext x
  constructor
  · rintro ⟨w, ⟨hw, hc⟩, rfl⟩
    obtain ⟨q, hq⟩ := coneTop_exists hw hc
    exact mem_iUnion.mpr ⟨q, coneSum_mem_ri C hw hq⟩
  · intro hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    obtain ⟨w, hw, hc, _, heq⟩ := cone_exists_of_ri C q hq
    exact ⟨w, ⟨hw, hc⟩, heq⟩

end DS

end

/- DerivedShift.lean -/
section

open Set
open scoped BigOperators
namespace DS
noncomputable section
variable {I E : Type*} [Fintype I] [DecidableEq I] [PartialOrder I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def gMass (G : Finset I) (w : I → ℝ) : ℝ := ∑ i ∈ G, w i
def bMass (G : Finset I) (w : I → ℝ) : ℝ := 1 - gMass G w
def normalizedGood (G : Finset I) (w : I → ℝ) (i : I) : ℝ :=
  if i ∈ G then w i / gMass G w else 0
def shift (G : Finset I) (w : I → ℝ) (k : ℝ) (i : I) : ℝ :=
  if i ∈ G then ((1-k*bMass G w) / gMass G w) * w i else k * w i

theorem gMass_nonneg {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) (G : Finset I) : 0 ≤ gMass G w :=
  Finset.sum_nonneg fun i _ => hw.1 i
theorem bMass_nonneg {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) (G : Finset I) : 0 ≤ bMass G w := by
  apply sub_nonneg.mpr
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
    (fun i _ _ => hw.1 i)).trans_eq hw.2

theorem normalizedGood_simplex {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) {G : Finset I}
    (hg : 0 < gMass G w) : normalizedGood G w ∈ stdSimplex ℝ I := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ G <;> simp [normalizedGood, hi, div_nonneg (hw.1 i) hg.le]
  · simp [normalizedGood, ← Finset.sum_div]
    exact div_self hg.ne'

theorem shift_affine {G : Finset I} {w : I → ℝ} (hg : 0 < gMass G w) (k : ℝ) (i : I) :
    shift G w k i = (1-k) * normalizedGood G w i + k * w i := by
  by_cases hi : i ∈ G
  · simp only [shift, hi, if_true, normalizedGood, bMass]
    field_simp [hg.ne']; ring
  · simp [shift, normalizedGood, hi]

theorem gMass_shift {G : Finset I} {w : I → ℝ} (hg : 0 < gMass G w) (k : ℝ) :
    gMass G (shift G w k) = 1-k*bMass G w := by
  unfold gMass
  calc
    _ = ∑ i ∈ G, ((1-k*bMass G w) / gMass G w) * w i := by
      apply Finset.sum_congr rfl; intro i hi; simp [shift, hi]
    _ = _ := by rw [← Finset.mul_sum]; change _ / gMass G w * gMass G w = _; field_simp

theorem bMass_shift {G : Finset I} {w : I → ℝ} (hg : 0 < gMass G w) (k : ℝ) :
    bMass G (shift G w k) = k*bMass G w := by
  unfold bMass at *; rw [gMass_shift hg]; simp [bMass]

theorem shift_simplex {G : Finset I} {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I)
    (hg : 0 < gMass G w) {k : ℝ} (hk : 0 ≤ k) (hb : k*bMass G w ≤ 1) :
    shift G w k ∈ stdSimplex ℝ I := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ G
    · simpa [shift, hi] using mul_nonneg (div_nonneg (sub_nonneg.mpr hb) hg.le) (hw.1 i)
    · simpa [shift, hi] using mul_nonneg hk (hw.1 i)
  · simp_rw [shift_affine hg]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (normalizedGood_simplex hw hg).2, hw.2]
    ring

theorem shift_chain {w : I → ℝ} (hw : coneChain w) (G : Finset I) (k : ℝ) :
    coneChain (shift G w k) := by
  intro i j hi hj
  exact hw i j (fun h => hi (by simp [shift, h])) (fun h => hj (by simp [shift, h]))

theorem normalizedGood_shift {G : Finset I} {w : I → ℝ} (hg : 0 < gMass G w)
    {k : ℝ} (hb : k*bMass G w < 1) :
    normalizedGood G (shift G w k) = normalizedGood G w := by
  funext i
  by_cases hi : i ∈ G
  · simp only [normalizedGood, hi, if_true, gMass_shift hg, shift]
    field_simp [hg.ne', (sub_pos.mpr hb).ne']
  · simp [normalizedGood, hi]

theorem shift_shift_inv {G : Finset I} {w : I → ℝ} (hg : 0 < gMass G w)
    {k : ℝ} (hk : 0 < k) (hb : k*bMass G w < 1) :
    shift G (shift G w k) k⁻¹ = w := by
  funext i
  rw [shift_affine (by rw [gMass_shift hg]; linarith : 0 < gMass G (shift G w k)) k⁻¹,
    normalizedGood_shift hg hb, shift_affine hg k]
  field_simp [hk.ne']; ring

theorem coneSum_shift (c : I → E) {G : Finset I} {w : I → ℝ} (hg : 0 < gMass G w) (k : ℝ) :
    coneSum c (shift G w k) = coneSum c (normalizedGood G w) +
      k • (coneSum c w - coneSum c (normalizedGood G w)) := by
  simp only [coneSum, shift_affine hg, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rw [sub_smul, one_smul, smul_sub]
  abel

end
end DS

end

/- DerivedTopology.lean -/
section

open Set
open scoped BigOperators

namespace DS

variable {I E : Type*} [Fintype I] [PartialOrder I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The simplex coordinates supported on an ordered chain of cells. -/
def weightSet (I : Type*) [Fintype I] [PartialOrder I] : Set (I → ℝ) :=
  stdSimplex ℝ I ∩ {w | coneChain w}

theorem isClosed_coneChain (I : Type*) [Fintype I] [PartialOrder I] :
    IsClosed {w : I → ℝ | coneChain w} := by
  classical
  let Z (i : I) : Set (I → ℝ) := {w | w i = 0}
  have hZ (i : I) : IsClosed (Z i) := isClosed_eq (continuous_apply i) continuous_const
  have heq : {w : I → ℝ | coneChain w} =
      ⋂ i : I, ⋂ j : {j : I // ¬ (i ≤ j ∨ j ≤ i)}, Z i ∪ Z j.val := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, mem_union, Z]
    constructor
    · intro hw i j
      by_contra h
      exact j.prop (hw i j.val (fun hz => h (Or.inl hz)) (fun hz => h (Or.inr hz)))
    · intro hw i j hi hj
      by_contra h
      exact (hw i ⟨j, h⟩).elim hi hj
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => (hZ i).union (hZ j.val)

theorem isCompact_weightSet (I : Type*) [Fintype I] [PartialOrder I] :
    IsCompact (weightSet I) :=
  (isCompact_stdSimplex ℝ I).inter_right (isClosed_coneChain I)

omit [PartialOrder I] in
theorem continuous_coneSum (center : I → E) :
    Continuous (coneSum center) := by
  unfold coneSum
  exact continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i).smul continuous_const

/-- Restrict a homeomorphism between ambient subsets to two corresponding subsets. -/
def restrictHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S S' : Set X} {T T' : Set Y} (e : S ≃ₜ T) (hS : S' ⊆ S) (hT : T' ⊆ T)
    (hiff : ∀ x : S, x.val ∈ S' ↔ (e x).val ∈ T') : S' ≃ₜ T' where
  toFun x := ⟨(e ⟨x.val, hS x.prop⟩).val, (hiff ⟨x.val, hS x.prop⟩).mp x.prop⟩
  invFun y := ⟨(e.symm ⟨y.val, hT y.prop⟩).val,
    (hiff (e.symm ⟨y.val, hT y.prop⟩)).mpr (by simp)⟩
  left_inv x := by
    apply Subtype.ext
    change (e.symm (e ⟨x.val, hS x.prop⟩)).val = x.val
    simp
  right_inv y := by
    apply Subtype.ext
    change (e (e.symm ⟨y.val, hT y.prop⟩)).val = y.val
    simp
  continuous_toFun := (continuous_subtype_val.comp
    (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

@[simp]
theorem restrictHomeomorph_apply_val {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S S' : Set X} {T T' : Set Y} (e : S ≃ₜ T) (hS : S' ⊆ S) (hT : T' ⊆ T)
    (hiff : ∀ x : S, x.val ∈ S' ↔ (e x).val ∈ T') (x : S') :
    (restrictHomeomorph e hS hT hiff x).val = (e ⟨x.val, hS x.prop⟩).val := rfl

/-- A bijective cell-coordinate realization is a homeomorphism by compactness. -/
noncomputable def coordHomeo (center : I → E) {P : Set E}
    (hcover : coneSum center '' weightSet I = P)
    (hinj : InjOn (coneSum center) (weightSet I)) : weightSet I ≃ₜ P := by
  letI : CompactSpace ↥(weightSet I) := isCompact_iff_compactSpace.mp (isCompact_weightSet I)
  let f (w : weightSet I) : P := ⟨coneSum center w.val, hcover ▸ mem_image_of_mem _ w.prop⟩
  have hf : Function.Bijective f := by
    constructor
    · intro w v h
      exact Subtype.ext (hinj w.prop v.prop (congrArg Subtype.val h))
    · intro x
      have hx : x.val ∈ coneSum center '' weightSet I := hcover.symm ▸ x.prop
      obtain ⟨w, hw, heq⟩ := hx
      exact ⟨⟨w, hw⟩, Subtype.ext heq⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (((continuous_coneSum center).comp continuous_subtype_val).subtype_mk _)

@[simp]
theorem coordHomeo_apply_val (center : I → E) {P : Set E}
    (hcover : coneSum center '' weightSet I = P)
    (hinj : InjOn (coneSum center) (weightSet I)) (w : weightSet I) :
    (coordHomeo center hcover hinj w).val = coneSum center w.val := rfl

/-- Transport a predicate on cell coordinates to the corresponding geometric subset. -/
noncomputable def coordHomeoPred (center : I → E) {P A : Set E}
    (hcover : coneSum center '' weightSet I = P)
    (hinj : InjOn (coneSum center) (weightSet I))
    (hAP : A ⊆ P) (pred : (I → ℝ) → Prop)
    (hpred : ∀ w ∈ weightSet I, pred w ↔ coneSum center w ∈ A) :
    ↥(weightSet I ∩ {w | pred w}) ≃ₜ A :=
  restrictHomeomorph (coordHomeo center hcover hinj) inter_subset_left hAP
    (fun w => by simpa only [mem_inter_iff, w.prop, true_and, mem_ofPred_eq, coordHomeo_apply_val]
      using hpred w.val w.prop)

@[simp]
theorem coordHomeoPred_apply_val (center : I → E) {P A : Set E}
    (hcover : coneSum center '' weightSet I = P)
    (hinj : InjOn (coneSum center) (weightSet I))
    (hAP : A ⊆ P) (pred : (I → ℝ) → Prop)
    (hpred : ∀ w ∈ weightSet I, pred w ↔ coneSum center w ∈ A)
    (w : ↥(weightSet I ∩ {w | pred w})) :
    (coordHomeoPred center hcover hinj hAP pred hpred w).val = coneSum center w.val := rfl

/-- A nonempty bounded open convex subset of a real normed space is an open unit ball up to homeomorphism. -/
noncomputable def homeoOpenConvexUnitBall {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    (hne : U.Nonempty) (hb : Bornology.IsBounded U) :
    U ≃ₜ Metric.ball (0 : E) 1 := by
  obtain ⟨e, h, _⟩ := Classical.indefiniteDescription _
    (exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
      (by rwa [ho.interior_eq]) hb)
  rw [ho.interior_eq] at h
  exact (e.image U).trans (Homeomorph.setCongr h)

end DS

end

/- DerivedProjectiveBounds.lean -/
section

open scoped BigOperators
open Set

namespace DS

variable {I E : Type*} [Fintype I] [DecidableEq I] [PartialOrder I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def eta (U : Set E) (c : I → E) (G : Finset I) (w : I → ℝ) : ℝ :=
  movingGauge U (coneSum c (normalizedGood G w))
    (coneSum c w - coneSum c (normalizedGood G w))

theorem normalizedGood_center_in {U : Set E} (hc : Convex ℝ U) {c : I → E}
    {G : Finset I} (hgood : ∀ i ∈ G, c i ∈ U) {w : I → ℝ}
    (hw : w ∈ stdSimplex ℝ I) (hg : 0 < gMass G w) :
    coneSum c (normalizedGood G w) ∈ U := by
  apply coneSum_mem hc (normalizedGood_simplex hw hg)
  intro i hi
  apply hgood i
  by_contra h
  exact hi (by simp [normalizedGood, h])

theorem coneSum_mem_iff_eta_lt_one {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {c : I → E} {G : Finset I} (hgood : ∀ i ∈ G, c i ∈ U) {w : I → ℝ}
    (hw : w ∈ stdSimplex ℝ I) (hg : 0 < gMass G w) :
    coneSum c w ∈ U ↔ eta U c G w < 1 := by
  have hy := normalizedGood_center_in hc hgood hw hg
  rw [eta, ← add_mem_iff_movingGauge_lt_one ho hc hy]
  simp

omit [PartialOrder I] in
theorem eta_nonneg (U : Set E) (c : I → E) (G : Finset I) (w : I → ℝ) :
    0 ≤ eta U c G w :=
  movingGauge_nonneg _ _ _

theorem bMass_le_eta {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U)
    {c : I → E} {G : Finset I} (hgood : ∀ i ∈ G, c i ∈ U)
    (hbad : ∀ w ∈ weightSet I, gMass G w = 0 → coneSum c w ∉ U)
    {w : I → ℝ} (hw : w ∈ weightSet I) (hg : 0 < gMass G w) :
    bMass G w ≤ eta U c G w := by
  by_cases hb : bMass G w = 0
  · rw [hb]
    exact eta_nonneg _ _ _ _
  · have hb' : 0 < bMass G w := lt_of_le_of_ne (bMass_nonneg hw.1 G) (Ne.symm hb)
    have hscale : (bMass G w)⁻¹ * bMass G w = 1 := inv_mul_cancel₀ hb
    have hsum : shift G w (bMass G w)⁻¹ ∈ stdSimplex ℝ I :=
      shift_simplex hw.1 hg (inv_nonneg.mpr hb'.le) hscale.le
    have hch := shift_chain hw.2 G (bMass G w)⁻¹
    have hzero : gMass G (shift G w (bMass G w)⁻¹) = 0 := by
      rw [gMass_shift hg, hscale, sub_self]
    have hnot := hbad _ ⟨hsum, hch⟩ hzero
    rw [coneSum_shift c hg] at hnot
    exact le_of_not_gt (fun h =>
      hnot ((add_scaled_mem_iff_movingGauge_lt ho hc
        (normalizedGood_center_in hc hgood hw.1 hg) hb').2 h))

theorem eta_shift (U : Set E) (c : I → E) {G : Finset I} {w : I → ℝ}
    (hg : 0 < gMass G w) {k : ℝ} (hk : 0 ≤ k) (hb : k * bMass G w < 1) :
    eta U c G (shift G w k) = k * eta U c G w := by
  simp only [eta, normalizedGood_shift hg hb, coneSum_shift c hg, add_sub_cancel_left,
    movingGauge_smul_of_nonneg _ _ _ hk]

end DS

end

/- DerivedProjectiveCont.lean -/
section

open Set
open scoped Topology

namespace DS

variable {I E T : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T]

omit [Fintype I] [DecidableEq I] in
theorem continuous_gMass (G : Finset I) : Continuous (gMass G) := by
  unfold gMass
  exact continuous_finsetSum G (fun i _ => continuous_apply i)

omit [Fintype I] [DecidableEq I] in
theorem continuous_bMass (G : Finset I) : Continuous (bMass G) :=
  continuous_const.sub (continuous_gMass G)

omit [Fintype I] in
theorem continuous_normalizedGood (G : Finset I) {w : T → I → ℝ}
    (hw : Continuous w) (hg : ∀ x, 0 < gMass G (w x)) :
    Continuous (fun x => normalizedGood G (w x)) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ G
  · simpa only [normalizedGood, if_pos hi, Pi.div_def, Function.comp_apply] using
      ((continuous_apply i).comp hw).div ((continuous_gMass G).comp hw) (fun x => (hg x).ne')
  · simpa only [normalizedGood, if_neg hi] using (continuous_const : Continuous (fun _ : T => (0 : ℝ)))

omit [Fintype I] in
theorem continuous_shift (G : Finset I) {w : T → I → ℝ} {k : T → ℝ}
    (hw : Continuous w) (hk : Continuous k) (hg : ∀ x, 0 < gMass G (w x)) :
    Continuous (fun x => shift G (w x) (k x)) := by
  apply continuous_pi
  intro i
  have hwi := (continuous_apply i).comp hw
  by_cases hi : i ∈ G
  · simpa only [shift, if_pos hi, Pi.mul_def, Pi.div_def, Pi.sub_def, Function.comp_apply] using
      ((continuous_const.sub (hk.mul ((continuous_bMass G).comp hw))).div
        ((continuous_gMass G).comp hw) (fun x => (hg x).ne')).mul hwi
  · simpa only [shift, if_neg hi, Pi.mul_def, Function.comp_apply] using hk.mul hwi

set_option maxHeartbeats 1500000 in
theorem continuous_projectiveGauge (c : I → E) (G : Finset I) {U : Set E}
    (ho : IsOpen U) (hc : Convex ℝ U) {w : T → I → ℝ}
    (hw : Continuous w) (hg : ∀ x, 0 < gMass G (w x))
    (hcent : ∀ x, coneSum c (normalizedGood G (w x)) ∈ U) :
    Continuous (fun x => movingGauge U (coneSum c (normalizedGood G (w x)))
      (coneSum c (w x) - coneSum c (normalizedGood G (w x)))) := by
  let y (x : T) := coneSum c (normalizedGood G (w x))
  let v (x : T) := coneSum c (w x) - y x
  have hy : Continuous y := (continuous_coneSum c).comp (continuous_normalizedGood G hw hg)
  have hv : Continuous v := ((continuous_coneSum c).comp hw).sub hy
  let f : T → E × E := fun x => (y x, v x)
  have hf : Continuous f := hy.prodMk hv
  have hmem : ∀ x, f x ∈ U ×ˢ (univ : Set E) := fun x => ⟨hcent x, trivial⟩
  change Continuous ((fun p : E × E => movingGauge U p.1 p.2) ∘ f)
  exact (continuousOn_movingGauge ho hc).comp_continuous hf hmem

end DS

end

/- DerivedProjective.lean -/
section

open Set
namespace DS
noncomputable section
variable {I E : Type*} [Fintype I] [DecidableEq I] [PartialOrder I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
private def kForward (e b : ℝ) := (1 + e - b)⁻¹
private def kInverse (e b : ℝ) := (1 - e + b)⁻¹
private theorem forward_facts {e b : ℝ} (hb : b < 1) (hbe : b ≤ e) :
    0 < kForward e b ∧ kForward e b * b < 1 ∧ kForward e b * e < 1 := by
  have hd : 0 < 1+e-b := by linarith
  simp only [kForward, inv_pos, inv_mul_eq_div, div_lt_one hd]
  exact ⟨hd, by linarith, by linarith⟩
private theorem inverse_facts {e b : ℝ} (he : e < 1) (hb : 0 ≤ b) :
    0 < kInverse e b ∧ kInverse e b * b < 1 := by
  have hd : 0 < 1-e+b := by linarith
  simp only [kInverse, inv_pos, inv_mul_eq_div, div_lt_one hd]
  exact ⟨hd, by linarith⟩

private theorem reverse_forward {e b : ℝ} (hd : 0 < 1+e-b) :
    kInverse (kForward e b * e) (kForward e b * b) = (kForward e b)⁻¹ := by
  unfold kForward kInverse
  congr 1
  field_simp [hd.ne']; ring
private theorem forward_reverse {e b : ℝ} (hd : 0 < 1-e+b) :
    kForward (kInverse e b * e) (kInverse e b * b) = (kInverse e b)⁻¹ := by
  unfold kForward kInverse
  congr 1
  field_simp [hd.ne']; ring

def projectiveHomeo {U : Set E} (c : I → E) (G : Finset I)
    (ho : IsOpen U) (hc : Convex ℝ U) (good : ∀ i ∈ G, c i ∈ U)
    (bad : ∀ w ∈ weightSet I, gMass G w = 0 → coneSum c w ∉ U) :
    ↥(weightSet I ∩ {w | 0 < gMass G w}) ≃ₜ ↥(weightSet I ∩ {w | coneSum c w ∈ U}) := by
  let S := weightSet I ∩ {w | 0 < gMass G w}
  let T := weightSet I ∩ {w | coneSum c w ∈ U}
  let e := eta U c G
  let b := bMass G
  let k w := kForward (e w) (b w)
  let l w := kInverse (e w) (b w)
  have slower {w} (h : w ∈ S) : b w ≤ e w := bMass_le_eta ho hc good bad h.1 h.2
  have sone {w} (h : w ∈ S) : b w < 1 := sub_lt_self _ h.2
  have tpos {w} (h : w ∈ T) : 0 < gMass G w := by
    refine lt_of_le_of_ne (gMass_nonneg h.1.1 G) ?_
    exact fun hz => bad w h.1 hz.symm h.2
  have tone {w} (h : w ∈ T) : e w < 1 :=
    (coneSum_mem_iff_eta_lt_one ho hc good h.1.1 (tpos h)).mp h.2
  have fbd {w} (h : w ∈ S) : 0 < k w ∧ k w * b w < 1 ∧ k w * e w < 1 :=
    forward_facts (sone h) (slower h)
  have ibd {w} (h : w ∈ T) : 0 < l w ∧ l w * b w < 1 :=
    inverse_facts (tone h) (bMass_nonneg h.1.1 G)
  have forward {w} (h : w ∈ S) : shift G w (k w) ∈ T := by
    obtain ⟨hk, hb, he⟩ := fbd h
    have hs := shift_simplex h.1.1 h.2 hk.le hb.le
    have hg : 0 < gMass G (shift G w (k w)) := by rw [gMass_shift h.2]; exact sub_pos.mpr hb
    refine ⟨⟨hs, shift_chain h.1.2 G _⟩, (coneSum_mem_iff_eta_lt_one ho hc good hs hg).mpr ?_⟩
    rw [eta_shift U c h.2 hk.le hb]
    exact he
  have inverse {w} (h : w ∈ T) : shift G w (l w) ∈ S := by
    obtain ⟨hl, hb⟩ := ibd h
    refine ⟨⟨shift_simplex h.1.1 (tpos h) hl.le hb.le, shift_chain h.1.2 G _⟩, ?_⟩
    change 0 < gMass G (shift G w (l w))
    rw [gMass_shift (tpos h)]; exact sub_pos.mpr hb
  refine { toFun := fun x => ⟨_, forward x.prop⟩, invFun := fun x => ⟨_, inverse x.prop⟩,
           left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro x
    apply Subtype.ext
    change shift G (shift G x.val (k x.val)) (l _) = x.val
    have hf := fbd x.prop
    have hl : l (shift G x.val (k x.val)) = (k x.val)⁻¹ := by
      change kInverse (eta U c G _) (bMass G _) = _
      rw [eta_shift U c x.prop.2 hf.1.le hf.2.1, bMass_shift x.prop.2]
      apply reverse_forward
      linarith [slower x.prop]
    rw [hl, shift_shift_inv x.prop.2 hf.1 hf.2.1]
  · intro x
    apply Subtype.ext
    change shift G (shift G x.val (l x.val)) (k _) = x.val
    have hi := ibd x.prop
    have hl : k (shift G x.val (l x.val)) = (l x.val)⁻¹ := by
      change kForward (eta U c G _) (bMass G _) = _
      rw [eta_shift U c (tpos x.prop) hi.1.le hi.2, bMass_shift (tpos x.prop)]
      apply forward_reverse
      linarith [tone x.prop, show 0 ≤ b x.val from bMass_nonneg x.prop.1.1 G]
    rw [hl, shift_shift_inv (tpos x.prop) hi.1 hi.2]
  · apply Continuous.subtype_mk
    have hg (x : S) : 0 < gMass G x.val := x.prop.2
    have he : Continuous (fun x : S => e x.val) := continuous_projectiveGauge c G ho hc
      continuous_subtype_val hg (fun x => normalizedGood_center_in hc good x.prop.1.1 (hg x))
    have hb : Continuous (fun x : S => b x.val) := (continuous_bMass G).comp continuous_subtype_val
    apply continuous_shift G continuous_subtype_val _ hg
    exact ((continuous_const.add he).sub hb).inv₀
      (fun x => ne_of_gt (by linarith [slower x.prop] : 0 < 1+e x.val-b x.val))
  · apply Continuous.subtype_mk
    have hg (x : T) : 0 < gMass G x.val := tpos x.prop
    have he : Continuous (fun x : T => e x.val) := continuous_projectiveGauge c G ho hc
      continuous_subtype_val hg (fun x => normalizedGood_center_in hc good x.prop.1.1 (hg x))
    have hb : Continuous (fun x : T => b x.val) := (continuous_bMass G).comp continuous_subtype_val
    apply continuous_shift G continuous_subtype_val _ hg
    exact ((continuous_const.sub he).add hb).inv₀ (fun x => ne_of_gt
      (by linarith [tone x.prop, show 0 ≤ b x.val from bMass_nonneg x.prop.1.1 G] :
        0 < 1-e x.val+b x.val))
end
end DS

end

/- DerivedFaces.lean -/
section

open Set

namespace MO420383

open OMA.S_mo_420383

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {Q R F P U : Set (E n)} {C : Finset (Set (E n))}

theorem polytope_convex (hQ : IsPolytope Q) : Convex ℝ Q := by
  obtain ⟨S, _, rfl⟩ := hQ
  exact convex_convexHull _ _

theorem polytope_nonempty (hQ : IsPolytope Q) : Q.Nonempty := by
  obtain ⟨S, hS, rfl⟩ := hQ
  obtain ⟨x, hx⟩ := hS
  refine ⟨x, ?_⟩
  exact subset_convexHull ℝ (S : Set (E n)) (Finset.mem_coe.mpr hx)

theorem polytope_compact (hQ : IsPolytope Q) : IsCompact Q := by
  obtain ⟨S, _, rfl⟩ := hQ
  exact S.finite_toSet.isCompact_convexHull ℝ

noncomputable def cellCoord (Q : Set (E n)) (c : E n) (hc : c ∈ Q) [Nonempty (affineSpan ℝ Q)] :
    (affineSpan ℝ Q).direction ≃ᵃⁱ[ℝ] affineSpan ℝ Q :=
  AffineIsometryEquiv.vaddConst ℝ ⟨c, subset_affineSpan ℝ Q hc⟩

@[simp] theorem cellCoord_coe {c : E n} (hc : c ∈ Q) [Nonempty (affineSpan ℝ Q)] (u : (affineSpan ℝ Q).direction) :
    ((cellCoord Q c hc u : affineSpan ℝ Q) : E n) = (u : E n) + c := rfl

def coordinateSet (Q : Set (E n)) (c : E n) : Set (affineSpan ℝ Q).direction :=
  {u | (u : E n) + c ∈ Q}

theorem coordinateSet_convex {c : E n} (hQ : Convex ℝ Q) (hc : c ∈ Q) :
    Convex ℝ (coordinateSet Q c) := by
  let : Nonempty (affineSpan ℝ Q) := ⟨⟨c, subset_affineSpan ℝ Q hc⟩⟩
  exact Convex.affine_preimage ((affineSpan ℝ Q).subtype.comp (cellCoord Q c hc).toAffineEquiv.toAffineMap) hQ

theorem mem_coordinateInterior {c : E n} (hc : c ∈ Q) (u : (affineSpan ℝ Q).direction) :
    u ∈ interior (coordinateSet Q c) ↔ (u : E n) + c ∈ intrinsicInterior ℝ Q := by
  let : Nonempty (affineSpan ℝ Q) := ⟨⟨c, subset_affineSpan ℝ Q hc⟩⟩
  let e := (cellCoord Q c hc).toHomeomorph
  have he : coordinateSet Q c = e ⁻¹' (Subtype.val ⁻¹' Q) := rfl
  rw [he, ← e.preimage_interior, mem_preimage, mem_intrinsicInterior]
  refine ⟨fun hu => ⟨e u, hu, rfl⟩, ?_⟩
  rintro ⟨v, hv, huv⟩
  have h : v = e u := Subtype.ext huv
  rwa [← h]

theorem translated_point {c x : E n} (hc : c ∈ Q) (hx : x ∈ Q) :
    ∃ u : (affineSpan ℝ Q).direction, (u : E n) + c = x := by
  exact ⟨⟨x - c, AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Q hx)
    (subset_affineSpan ℝ Q hc)⟩, sub_add_cancel x c⟩

theorem blend_mem_intrinsicInterior {c y : E n} (hQ : Convex ℝ Q)
    (hc : c ∈ intrinsicInterior ℝ Q) (hy : y ∈ Q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1-t) • c + t • y ∈ intrinsicInterior ℝ Q := by
  have hcQ := intrinsicInterior_subset hc
  obtain ⟨v, hv⟩ := translated_point hcQ hy
  have h0 : (0 : (affineSpan ℝ Q).direction) ∈ interior (coordinateSet Q c) :=
    (mem_coordinateInterior hcQ 0).2 (by simpa using hc)
  have hV : v ∈ coordinateSet Q c := by simpa [coordinateSet, hv] using hy
  have hs : t • v ∈ openSegment ℝ (0 : (affineSpan ℝ Q).direction) v :=
    ⟨1-t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, by simp⟩
  have h := (mem_coordinateInterior hcQ (t • v)).1
    ((coordinateSet_convex hQ hcQ).openSegment_interior_self_subset_interior h0 hV hs)
  convert h using 1
  rw [← hv, smul_add, sub_smul, one_smul, Submodule.coe_smul]
  abel

theorem ri_meets_open {u : E n} (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    (hU : IsOpen U) (hu : u ∈ Q ∩ U) :
    (intrinsicInterior ℝ Q ∩ U).Nonempty := by
  obtain ⟨c, hc⟩ := hQne.intrinsicInterior hQ
  let f : ℝ → E n := fun t => (1-t) • c + t • u
  have hf : Continuous f := (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)
  have h1 : (1 : ℝ) ∈ f ⁻¹' U := by simpa [f] using hu.2
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((hU.preimage hf).mem_nhds h1)
  obtain ⟨t, ht, ht'⟩ := exists_between (show max a 0 < (1 : ℝ) by exact max_lt ha zero_lt_one)
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have hta : a < t := lt_of_le_of_lt (le_max_left _ _) ht
  exact ⟨f t, blend_mem_intrinsicInterior hQ hc hu.1 ⟨ht0, ht'⟩, hsub ⟨hta, ht'.trans hb⟩⟩

theorem exposed_eq_of_mem_ri (hQ : Convex ℝ Q) (hF : IsExposed ℝ Q F)
    {c : E n} (hc : c ∈ intrinsicInterior ℝ Q) (hcF : c ∈ F) : F = Q := by
  apply Subset.antisymm hF.subset
  intro y hy
  have hcQ := intrinsicInterior_subset hc
  obtain ⟨v, hv⟩ := translated_point hcQ hy
  have h0 : (0 : (affineSpan ℝ Q).direction) ∈ interior (coordinateSet Q c) :=
    (mem_coordinateInterior hcQ 0).2 (by simpa using hc)
  have hcont : Continuous (fun t : ℝ => (-(t • v) : (affineSpan ℝ Q).direction)) :=
    (continuous_id.smul continuous_const).neg
  have h0' : (0 : ℝ) ∈ (fun t : ℝ => -(t • v)) ⁻¹' interior (coordinateSet Q c) := by
    simpa using h0
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.preimage hcont).mem_nhds h0')
  obtain ⟨t, ht, htb⟩ := exists_between hb
  have htQ := intrinsicInterior_subset ((mem_coordinateInterior hcQ (-(t • v))).1
    (hsub ⟨ha.trans ht, htb⟩))
  let z : E n := -(t • (v : E n)) + c
  have hz : z ∈ Q := by simpa only [z, Submodule.coe_neg, Submodule.coe_smul] using htQ
  have hpos : 0 < 1+t := by linarith
  have htdiv : 0 < t / (1+t) := div_pos ht hpos
  have hidiv : 0 < 1 / (1+t) := div_pos zero_lt_one hpos
  have hsum : 1 / (1+t) + t / (1+t) = 1 := by field_simp
  have hseg : c ∈ openSegment ℝ z y := by
    refine ⟨1 / (1+t), t / (1+t), hidiv, htdiv, hsum, ?_⟩
    rw [show y = (v : E n)+c from hv.symm]
    simp only [z, smul_add, smul_neg, smul_smul]
    have hi : 1 / (1+t) * t = t / (1+t) := by ring
    rw [hi]
    rw [show -((t/(1+t)) • (v : E n)) + (1/(1+t)) • c +
      ((t/(1+t)) • (v : E n) + (t/(1+t)) • c) =
      ((1/(1+t)) • c + (t/(1+t)) • c) by abel, ← add_smul, hsum, one_smul]
  exact hF.isExtreme.right_mem_of_mem_openSegment hz hy hcF hseg

end MO420383

end

/- DerivedFacesBoundary.lean -/
section

open Set

namespace MO420383

open OMA.S_mo_420383

variable {n : ℕ} {Q R F P U : Set (E n)} {C : Finset (Set (E n))}

theorem proper_exposed_of_boundary (hQ : Convex ℝ Q) {x : E n} (hx : x ∈ Q)
    (hxi : x ∉ intrinsicInterior ℝ Q) : ∃ F, x ∈ F ∧ F ⊂ Q ∧ IsExposed ℝ Q F := by
  let D := (affineSpan ℝ Q).direction
  let S := coordinateSet Q x
  have hS : Convex ℝ S := coordinateSet_convex hQ hx
  have h0 : (0 : D) ∉ interior S := fun h => hxi (by
    simpa using (mem_coordinateInterior hx 0).1 h)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS.interior isOpen_interior h0
  have hf' : ∀ u ∈ interior S, f u < 0 := by simpa using hf
  obtain ⟨c, hc⟩ := (show Q.Nonempty from ⟨x, hx⟩).intrinsicInterior hQ
  obtain ⟨w, hw⟩ := translated_point hx (intrinsicInterior_subset hc)
  have hwi : w ∈ interior S := (mem_coordinateInterior hx w).2 (by simpa [hw] using hc)
  have hw0 : f w < 0 := hf' w hwi
  have hfall : ∀ u ∈ S, f u ≤ 0 := by
    intro u hu
    have hsub : closure (interior S) ⊆ f ⁻¹' Iic 0 :=
      closure_minimal (fun v hv => (hf' v hv).le) (isClosed_Iic.preimage f.continuous)
    rw [hS.closure_interior_eq_closure_of_nonempty_interior ⟨w, hwi⟩] at hsub
    exact hsub (subset_closure hu)
  let l : E n →L[ℝ] ℝ := f.comp D.orthogonalProjectionOnto
  have hl : ∀ u : D, l ((u : E n) + x) = f u + l x := by
    intro u
    rw [map_add]
    congr 1
    change f (D.orthogonalProjectionOnto (u : E n)) = f u
    rw [D.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hmax : x ∈ l.toExposed Q := by
    refine ⟨hx, fun y hy => ?_⟩
    obtain ⟨u, hu⟩ := translated_point hx hy
    have huS : u ∈ S := show (u : E n) + x ∈ Q by rwa [hu]
    rw [← hu, hl]
    linarith [hfall u huS]
  have hExp : IsExposed ℝ Q (l.toExposed Q) := fun _ => ⟨l, rfl⟩
  refine ⟨l.toExposed Q, hmax, ?_, hExp⟩
  have hsub := hExp.subset
  refine ⟨hsub, ?_⟩
  intro hreverse
  have hcF := hreverse (intrinsicInterior_subset hc)
  have hcx := hcF.2 x hx
  rw [← hw, hl] at hcx
  linarith

theorem strict_subcell_of_boundary (hC : IsSubdivision P C) (hQC : Q ∈ C)
    {x : E n} (hx : x ∈ Q) (hxi : x ∉ intrinsicInterior ℝ Q) :
    ∃ F ∈ C, F ⊂ Q ∧ x ∈ F := by
  obtain ⟨F, hxF, hFQ, hF⟩ := proper_exposed_of_boundary (polytope_convex (hC.1 Q hQC)) hx hxi
  exact ⟨F, hC.2.2.2 Q hQC F ⟨x, hxF⟩ hF, hFQ, hxF⟩

theorem ri_mem_cell_subset (hC : IsSubdivision P C) (hQC : Q ∈ C) (hRC : R ∈ C)
    {x : E n} (hx : x ∈ intrinsicInterior ℝ Q) (hxR : x ∈ R) : Q ⊆ R := by
  have hxQR : x ∈ Q ∩ R := ⟨intrinsicInterior_subset hx, hxR⟩
  have he := (hC.2.2.1 Q hQC R hRC ⟨x, hxQR⟩).1
  have hQR := exposed_eq_of_mem_ri (polytope_convex (hC.1 Q hQC)) he hx hxQR
  exact fun y hy => (show y ∈ Q ∩ R by rwa [hQR]).2

theorem ri_cells_eq (hC : IsSubdivision P C) (hQC : Q ∈ C) (hRC : R ∈ C)
    {x : E n} (hx : x ∈ intrinsicInterior ℝ Q) (hy : x ∈ intrinsicInterior ℝ R) : Q = R :=
  Subset.antisymm (ri_mem_cell_subset hC hQC hRC hx (intrinsicInterior_subset hy))
    (ri_mem_cell_subset hC hRC hQC hy (intrinsicInterior_subset hx))

theorem ri_cell_carrier (hC : IsSubdivision P C) (hQC : Q ∈ C) {x : E n} (hx : x ∈ Q) :
    ∃ F ∈ C, F ⊆ Q ∧ x ∈ intrinsicInterior ℝ F := by
  classical
  let S : Set (Set (E n)) := (↑C : Set (Set (E n))) ∩ {F | F ⊆ Q ∧ x ∈ F}
  have hfinite : S.Finite := C.finite_toSet.subset inter_subset_left
  obtain ⟨F, hF⟩ := hfinite.exists_minimal (show S.Nonempty from ⟨Q, hQC, Subset.rfl, hx⟩)
  have hFC : F ∈ C := hF.1.1
  have hFQ : F ⊆ Q := hF.1.2.1
  have hxF : x ∈ F := hF.1.2.2
  refine ⟨F, hFC, hFQ, ?_⟩
  by_contra hxi
  obtain ⟨G, hGC, hGF, hxG⟩ := strict_subcell_of_boundary hC hFC hxF hxi
  exact (not_le_of_gt hGF) (hF.2 (show G ∈ S from ⟨hGC, hGF.subset.trans hFQ, hxG⟩) hGF.subset)

theorem ri_carrier_in_P (hC : IsSubdivision P C) {x : E n} (hx : x ∈ P) :
    ∃! Q, Q ∈ C ∧ x ∈ intrinsicInterior ℝ Q := by
  rw [← hC.2.1] at hx
  simp only [mem_iUnion] at hx
  obtain ⟨Q, hQC, hxQ⟩ := hx
  obtain ⟨F, hFC, _, hxF⟩ := ri_cell_carrier hC hQC hxQ
  exact ⟨F, ⟨hFC, hxF⟩, fun R ⟨hRC, hxR⟩ => ri_cells_eq hC hRC hFC hxR hxF⟩

theorem center_exists (hC : IsSubdivision P C) (hQC : Q ∈ C) (hU : IsOpen U) :
    ∃ c ∈ intrinsicInterior ℝ Q, (Q ∩ U).Nonempty → c ∈ U := by
  have hQ := hC.1 Q hQC
  by_cases h : (Q ∩ U).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨c, hci, hcU⟩ := ri_meets_open (polytope_convex hQ) (polytope_nonempty hQ) hU hx
    exact ⟨c, hci, fun _ => hcU⟩
  · obtain ⟨c, hc⟩ := (polytope_nonempty hQ).intrinsicInterior (polytope_convex hQ)
    exact ⟨c, hc, fun ht => (h ht).elim⟩

end MO420383

end

/- DerivedFacesRadial.lean -/
section

open Set

namespace MO420383

open OMA.S_mo_420383

variable {n : ℕ} {Q J K P : Set (E n)} {C : Finset (Set (E n))}

theorem radial_to_boundary (hQ : IsPolytope Q) {c x : E n}
    (hc : c ∈ intrinsicInterior ℝ Q) (hx : x ∈ intrinsicInterior ℝ Q) (hne : x ≠ c) :
    ∃ y ∈ Q, y ∉ intrinsicInterior ℝ Q ∧ ∃ s ∈ Ioo (0 : ℝ) 1,
      x = (1-s) • c + s • y := by
  have hcQ := intrinsicInterior_subset hc
  obtain ⟨v, hv⟩ := translated_point hcQ (intrinsicInterior_subset hx)
  let g : ℝ → E n := fun t => t • (v : E n) + c
  let T : Set ℝ := g ⁻¹' Q
  have hvpos : 0 < ‖(v : E n)‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    exact hne (by simpa [hzero] using hv.symm)
  have hg : Continuous g := (continuous_id.smul continuous_const).add continuous_const
  have hcT : IsClosed T := (polytope_compact hQ).isClosed.preimage hg
  have h1T : (1 : ℝ) ∈ T := by simpa [T, g, hv] using intrinsicInterior_subset hx
  obtain ⟨B, hB⟩ := (polytope_compact hQ).isBounded.exists_norm_le
  have hTB : BddAbove T := by
    refine ⟨(B + ‖c‖) / ‖(v : E n)‖, fun t ht => ?_⟩
    have htQ : g t ∈ Q := ht
    have htLe : ‖g t‖ + ‖c‖ ≤ B + ‖c‖ := by gcongr; exact hB (g t) htQ
    have htNorm := (norm_sub_le (g t) c).trans htLe
    rw [show g t - c = t • (v : E n) by simp [g], norm_smul, Real.norm_eq_abs] at htNorm
    exact (le_div_iff₀ hvpos).2 ((mul_le_mul_of_nonneg_right (le_abs_self t) hvpos.le).trans htNorm)
  let M := sSup T
  have hMT : M ∈ T := hcT.csSup_mem ⟨1, h1T⟩ hTB
  have hnext : ∀ t : ℝ, g t ∈ intrinsicInterior ℝ Q → ∃ t' ∈ T, t < t' := by
    intro t ht
    let A : Set ℝ := (fun u : ℝ => u • v) ⁻¹' interior (coordinateSet Q c)
    have hA : IsOpen A := isOpen_interior.preimage (continuous_id.smul continuous_const)
    have htA : t ∈ A := (mem_coordinateInterior hcQ (t • v)).2 (by simpa [g] using ht)
    obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds htA)
    obtain ⟨t', htt', ht'b⟩ := exists_between hb
    have hri := (mem_coordinateInterior hcQ (t' • v)).1 (hsub ⟨ha.trans htt', ht'b⟩)
    exact ⟨t', by simpa [T, g] using intrinsicInterior_subset hri, htt'⟩
  obtain ⟨t', ht'T, ht'⟩ := hnext 1 (by simpa [g, hv] using hx)
  have hM : 1 < M := ht'.trans_le (le_csSup hTB ht'T)
  have hfront : g M ∉ intrinsicInterior ℝ Q := by
    intro hri
    obtain ⟨t', ht'T, ht'⟩ := hnext M hri
    exact (not_lt_of_ge (le_csSup hTB ht'T)) ht'
  refine ⟨g M, hMT, hfront, M⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hM), inv_lt_one_of_one_lt₀ hM⟩, ?_⟩
  rw [← hv]
  dsimp only [g]
  rw [smul_add, sub_smul, one_smul, smul_smul, inv_mul_cancel₀ (zero_lt_one.trans hM).ne', one_smul]
  abel

theorem ri_radial_subcell (hC : IsSubdivision P C) (hQC : Q ∈ C) {c x : E n}
    (hc : c ∈ intrinsicInterior ℝ Q) (hx : x ∈ intrinsicInterior ℝ Q) (hne : x ≠ c) :
    ∃ J ∈ C, J ⊂ Q ∧ ∃ y ∈ intrinsicInterior ℝ J, ∃ s ∈ Ioo (0 : ℝ) 1,
      x = (1-s) • c + s • y := by
  obtain ⟨y, hy, hyi, s, hs, hxs⟩ := radial_to_boundary (hC.1 Q hQC) hc hx hne
  obtain ⟨J, hJC, hJQ, hyJ⟩ := ri_cell_carrier hC hQC hy
  refine ⟨J, hJC, ?_, y, hyJ, s, hs, hxs⟩
  exact Set.ssubset_iff_subset_ne.mpr ⟨hJQ, fun h => hyi (h ▸ hyJ)⟩

private theorem blend_sub_center (c y : E n) (s : ℝ) :
    ((1-s) • c + s • y) - c = s • (y-c) := by
  rw [sub_smul, one_smul, smul_sub]
  abel

private theorem blend_param_lt {c y z : E n} {s t : ℝ} (ht : 0 < t)
    (he : (1-s) • c + s • y = (1-t) • c + t • z) :
    z = (1-s/t) • c + (s/t) • y := by
  have he' : s • (y-c) = t • (z-c) := by
    simpa only [blend_sub_center] using congrArg (fun u => u-c) he
  have hz : z-c = (s/t) • (y-c) := calc
    z-c = t⁻¹ • (t • (z-c)) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    _ = (s/t) • (y-c) := by rw [← he', smul_smul, div_eq_mul_inv, mul_comm]
  have h := congrArg (fun w : E n => w+c) (hz.trans (blend_sub_center c y (s/t)).symm)
  simpa only [sub_add_cancel] using h

theorem radial_subcells_unique (hC : IsSubdivision P C) (hQC : Q ∈ C)
    (hJC : J ∈ C) (hKC : K ∈ C) (hJQ : J ⊂ Q) (hKQ : K ⊂ Q) {c y z : E n}
    (hc : c ∈ intrinsicInterior ℝ Q) (hy : y ∈ J) (hz : z ∈ K) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hEq : (1-s) • c+s • y = (1-t) • c+t • z) :
    s = t ∧ y = z := by
  have hys : y ∉ intrinsicInterior ℝ Q := fun h =>
    (not_le_of_gt hJQ) (ri_mem_cell_subset hC hQC hJC h hy)
  have hzs : z ∉ intrinsicInterior ℝ Q := fun h =>
    (not_le_of_gt hKQ) (ri_mem_cell_subset hC hQC hKC h hz)
  have hconv := polytope_convex (hC.1 Q hQC)
  have hst : s = t := by
    rcases lt_trichotomy s t with h | h | h
    · exact (hzs ((blend_param_lt ht hEq).symm ▸ blend_mem_intrinsicInterior hconv hc
        (hJQ.subset hy) ⟨div_pos hs ht, (div_lt_one ht).2 h⟩)).elim
    · exact h
    · exact (hys ((blend_param_lt hs hEq.symm).symm ▸ blend_mem_intrinsicInterior hconv hc
        (hKQ.subset hz) ⟨div_pos ht hs, (div_lt_one hs).2 h⟩)).elim
  subst t
  have hsmul : s • y = s • z := add_left_cancel hEq
  exact ⟨rfl, by simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using
    (congrArg (fun v : E n => s⁻¹ • v) hsmul)⟩

end MO420383

end

/- DerivedConeSubdivision.lean -/
section

open Set
open scoped BigOperators
open OMA.S_mo_420383

namespace MO420383

variable {n : ℕ} {P U : Set (E n)} {C : Finset (Set (E n))}

abbrev ConeIndex (C : Finset (Set (E n))) := {Q : Set (E n) // Q ∈ C}

abbrev coneCell (q : ConeIndex C) : Set (E n) := q.val

theorem exists_cone_centers (hC : IsSubdivision P C) (hU : IsOpen U) :
    ∃ center : ConeIndex C → E n, (∀ q, center q ∈ intrinsicInterior ℝ (coneCell q)) ∧
      ∀ q, (coneCell q ∩ U).Nonempty → center q ∈ U := by
  classical
  choose center hmem htouch using (fun q : ConeIndex C => center_exists hC q.property hU)
  exact ⟨center, hmem, htouch⟩

theorem coneCell_subset_P (hC : IsSubdivision P C) (q : ConeIndex C) : coneCell q ⊆ P := by
  intro x hx
  rw [← hC.2.1]
  exact mem_iUnion.mpr ⟨q.val, mem_iUnion.mpr ⟨q.property, hx⟩⟩

theorem union_coneCell_ri (hC : IsSubdivision P C) :
    (⋃ q : ConeIndex C, intrinsicInterior ℝ (coneCell q)) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    exact coneCell_subset_P hC q (intrinsicInterior_subset hq)
  · intro hx
    obtain ⟨Q, ⟨hQC, hxQ⟩, _⟩ := ri_carrier_in_P hC hx
    exact mem_iUnion.mpr ⟨⟨Q, hQC⟩, hxQ⟩

theorem mem_openStar_of_coneCell_ri (hC : IsSubdivision P C)
    {x : E n} {q : ConeIndex C} (hx : x ∈ intrinsicInterior ℝ (coneCell q)) :
    x ∈ openStar C U ↔ (coneCell q ∩ U).Nonempty := by
  constructor
  · intro h
    simp only [openStar, mem_iUnion] at h
    obtain ⟨R, hRC, ht, hxr⟩ := h
    have he := ri_cells_eq hC q.property hRC hx hxr
    simpa [he] using ht
  · intro h
    exact mem_iUnion.mpr ⟨q.val, mem_iUnion.mpr ⟨q.property, mem_iUnion.mpr ⟨h, hx⟩⟩⟩

theorem U_subset_openStar (hC : IsSubdivision P C) (hUP : U ⊆ P) : U ⊆ openStar C U := by
  intro x hx
  obtain ⟨Q, ⟨hQC, hxQ⟩, _⟩ := ri_carrier_in_P hC (hUP hx)
  exact (mem_openStar_of_coneCell_ri hC (q := ⟨Q, hQC⟩) hxQ).2
    ⟨x, intrinsicInterior_subset hxQ, hx⟩

theorem coneCells_of_subdivision (hC : IsSubdivision P C)
    {center : ConeIndex C → E n}
    (hc : ∀ q, center q ∈ intrinsicInterior ℝ (coneCell q)) :
    DS.ConeCells (coneCell (C := C)) center := by
  refine ⟨fun _ _ h => h, fun q => polytope_convex (hC.1 q.val q.property), hc,
    ?_, ?_, ?_, ?_⟩
  · intro q r x hx hy
    exact Subtype.ext (ri_cells_eq hC q.property r.property hx hy)
  · intro q y s hy hs hs'
    by_cases h : s = 0
    · simpa [h] using hc q
    · exact blend_mem_intrinsicInterior (polytope_convex (hC.1 q.val q.property))
        (hc q) hy ⟨lt_of_le_of_ne hs (Ne.symm h), hs'⟩
  · intro q x hx hne
    obtain ⟨J, hJC, hJQ, y, hy, s, hs, heq⟩ :=
      ri_radial_subcell hC q.property (hc q) hx hne
    exact ⟨⟨J, hJC⟩, hJQ, y, hy, s, hs, heq⟩
  · intro q j k y z s t hjq hkq hy hz hs ht heq
    exact radial_subcells_unique hC q.property j.property k.property hjq hkq (hc q)
      (intrinsicInterior_subset hy) (intrinsicInterior_subset hz) hs ht heq

noncomputable def coneGood (C : Finset (Set (E n))) (U : Set (E n)) :
    Finset (ConeIndex C) := by
  classical
  exact Finset.univ.filter (fun q => (coneCell q ∩ U).Nonempty)

theorem mem_coneGood {q : ConeIndex C} :
    q ∈ coneGood C U ↔ (coneCell q ∩ U).Nonempty := by
  classical
  simp [coneGood]

theorem coneGood_centers {center : ConeIndex C → E n}
    (hc : ∀ q, (coneCell q ∩ U).Nonempty → center q ∈ U) :
    ∀ q ∈ coneGood C U, center q ∈ U :=
  fun q hq => hc q (mem_coneGood.mp hq)

theorem coneGood_mass_pos_iff {w : ConeIndex C → ℝ} {q : ConeIndex C}
    (hw : w ∈ stdSimplex ℝ (ConeIndex C)) (hq : DS.coneTop w q) :
    0 < ∑ i ∈ coneGood C U, w i ↔ (coneCell q ∩ U).Nonempty := by
  constructor
  · intro hs
    by_contra ht
    have hall : ∀ i ∈ coneGood C U, w i = 0 := by
      intro i hi
      by_contra hn
      obtain ⟨x, hxQ, hxU⟩ := mem_coneGood.mp hi
      exact ht ⟨x, (hq.2 i hn) hxQ, hxU⟩
    have hz := Finset.sum_eq_zero hall
    exact hs.ne' hz
  · intro ht
    have hpos : 0 < w q := lt_of_le_of_ne (hw.1 q) hq.1.symm
    exact hpos.trans_le (Finset.single_le_sum (fun i _ => hw.1 i) (mem_coneGood.mpr ht))

theorem coneGood_zero_outside {center : ConeIndex C → E n}
    (cells : DS.ConeCells (coneCell (C := C)) center) {w : ConeIndex C → ℝ}
    (hw : w ∈ stdSimplex ℝ (ConeIndex C)) (hch : DS.coneChain w)
    (hz : (∑ i ∈ coneGood C U, w i) = 0) : DS.coneSum center w ∉ U := by
  intro hU
  obtain ⟨q, hq⟩ := DS.coneTop_exists hw hch
  have ht : (coneCell q ∩ U).Nonempty := ⟨_, DS.coneSum_mem_cell cells hw hq, hU⟩
  exact ((coneGood_mass_pos_iff hw hq).2 ht).ne' hz

theorem coneSum_image_P (hC : IsSubdivision P C) {center : ConeIndex C → E n}
    (cells : DS.ConeCells (coneCell (C := C)) center) :
    DS.coneSum center '' {w | w ∈ stdSimplex ℝ (ConeIndex C) ∧ DS.coneChain w} = P :=
  (DS.coneSum_image cells).trans (union_coneCell_ri hC)

theorem coneSum_mem_openStar_iff (hC : IsSubdivision P C)
    {center : ConeIndex C → E n} (cells : DS.ConeCells (coneCell (C := C)) center)
    {w : ConeIndex C → ℝ} (hw : w ∈ stdSimplex ℝ (ConeIndex C)) (hch : DS.coneChain w) :
    DS.coneSum center w ∈ openStar C U ↔ 0 < ∑ i ∈ coneGood C U, w i := by
  obtain ⟨q, hq⟩ := DS.coneTop_exists hw hch
  exact (mem_openStar_of_coneCell_ri hC (DS.coneSum_mem_ri cells hw hq)).trans
    (coneGood_mass_pos_iff hw hq).symm

theorem openStar_subset_P (hC : IsSubdivision P C) : openStar C U ⊆ P := by
  intro x hx
  simp only [openStar, mem_iUnion] at hx
  obtain ⟨Q, hQC, _, hxQ⟩ := hx
  exact coneCell_subset_P hC ⟨Q, hQC⟩ (intrinsicInterior_subset hxQ)

theorem coneSum_image_openStar (hC : IsSubdivision P C) {center : ConeIndex C → E n}
    (cells : DS.ConeCells (coneCell (C := C)) center) :
    DS.coneSum center '' {w | (w ∈ stdSimplex ℝ (ConeIndex C) ∧ DS.coneChain w) ∧
      0 < ∑ i ∈ coneGood C U, w i} = openStar C U := by
  ext x
  constructor
  · rintro ⟨w, ⟨⟨hw, hch⟩, hp⟩, rfl⟩
    obtain ⟨q, hq⟩ := DS.coneTop_exists hw hch
    exact (mem_openStar_of_coneCell_ri hC (DS.coneSum_mem_ri cells hw hq)).2
      ((coneGood_mass_pos_iff hw hq).1 hp)
  · intro hx
    simp only [openStar, mem_iUnion] at hx
    obtain ⟨Q, hQC, ht, hxQ⟩ := hx
    let q : ConeIndex C := ⟨Q, hQC⟩
    obtain ⟨w, hw, hch, hq, heq⟩ := DS.cone_exists_of_ri cells q hxQ
    exact ⟨w, ⟨⟨hw, hch⟩, (coneGood_mass_pos_iff hw hq).2 ht⟩, heq⟩

end MO420383

end

/- DerivedFinal.lean -/
section

open Set DS MO420383 OMA.S_mo_420383
namespace MO420383
theorem open_star_ball : type_of% @OMA.S_mo_420383.main := by
  classical
  intro n P C U hP _ hC ho hc hne hUP
  obtain ⟨c, hri, hg⟩ := exists_cone_centers hC ho
  let G := coneGood C U
  let cells := coneCells_of_subdivision hC hri
  have cover : coneSum c '' weightSet (ConeIndex C) = P := coneSum_image_P hC cells
  have inj : InjOn (coneSum c) (weightSet (ConeIndex C)) :=
    fun _ hw _ hv he => coneSum_injective cells hw.1 hv.1 hw.2 hv.2 he
  have hstar : openStar C U ⊆ P := openStar_subset_P hC
  have huP := hUP.trans interior_subset
  let star := coordHomeoPred c cover inj hstar (fun w => 0 < gMass G w)
    (fun _ hw => (coneSum_mem_openStar_iff hC cells hw.1 hw.2).symm)
  let target := coordHomeoPred c cover inj huP (fun w => coneSum c w ∈ U) (fun _ _ => Iff.rfl)
  let shrink := projectiveHomeo c G ho hc (coneGood_centers hg)
    (fun _ hw hz => coneGood_zero_outside cells hw.1 hw.2 hz)
  exact ⟨((star.symm.trans shrink).trans target).trans
    (homeoOpenConvexUnitBall ho hc hne ((polytope_compact hP).isBounded.subset huP))⟩
end MO420383

end

theorem OMA.solution : type_of% @OMA.S_mo_420383.main :=
  _root_.MO420383.open_star_ball
