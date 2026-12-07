import OMAStatements.S_arxiv_2206_03323

open Set Metric
open OMA.S_arxiv_2206_03323

namespace VennCounterexample

noncomputable section

private abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] :=
  ↥(Metric.sphere (0 : E) 1)

section Rays

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private theorem unit_norm (u : UnitSphere E) : ‖(u : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

omit [NormedSpace ℝ E] in
private theorem unit_ne_zero (u : UnitSphere E) : (u : E) ≠ 0 := by
  intro he
  have hu := unit_norm u
  rw [he, norm_zero] at hu
  norm_num at hu

private def normalized (x : E) : E := ‖x‖⁻¹ • x

private theorem normalized_norm {x : E} (hx : x ≠ 0) : ‖normalized x‖ = 1 := by
  rw [normalized, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem normalized_unit (u : UnitSphere E) : normalized (u : E) = (u : E) := by
  simp [normalized, unit_norm u]

private theorem normalized_smul (x : E) {t : ℝ} (ht : 0 < t) :
    normalized (t • x) = normalized x := by
  by_cases hx : x = 0
  · simp [hx, normalized]
  rw [normalized, normalized, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
  congr 1
  field_simp [ht.ne', norm_ne_zero_iff.mpr hx]

private def direction (x : E) (hx : x ≠ 0) : UnitSphere E :=
  ⟨normalized x, by simpa [Metric.mem_sphere, dist_zero_right] using normalized_norm hx⟩

private theorem norm_smul_normalized (x : E) : ‖x‖ • normalized x = x := by
  by_cases hx : x = 0
  · simp [hx, normalized]
  rw [normalized, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private theorem continuous_normalized {Y : Type*} [TopologicalSpace Y] {f : Y → E}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    Continuous (fun x => normalized (f x)) := by
  exact (hf.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hf

private def sphereEquiv (e : E ≃L[ℝ] F) : UnitSphere E ≃ₜ UnitSphere F where
  toFun u := direction (e u) (fun h => unit_ne_zero u (e.map_eq_zero_iff.mp h))
  invFun v := direction (e.symm v) (fun h => unit_ne_zero v (e.symm.map_eq_zero_iff.mp h))
  left_inv u := by
    apply Subtype.ext
    change normalized (e.symm (‖e u‖⁻¹ • e u)) = _
    rw [map_smul, e.symm_apply_apply, normalized_smul, normalized_unit]
    exact inv_pos.mpr (norm_pos_iff.mpr (fun h => unit_ne_zero u (e.map_eq_zero_iff.mp h)))
  right_inv v := by
    apply Subtype.ext
    change normalized (e (‖e.symm v‖⁻¹ • e.symm v)) = _
    rw [map_smul, e.apply_symm_apply, normalized_smul, normalized_unit]
    exact inv_pos.mpr (norm_pos_iff.mpr (fun h => unit_ne_zero v (e.symm.map_eq_zero_iff.mp h)))
  continuous_toFun :=
    (continuous_normalized (e.continuous.comp continuous_subtype_val)
      (fun u h => unit_ne_zero u (e.map_eq_zero_iff.mp h))).subtype_mk _
  continuous_invFun :=
    (continuous_normalized (e.symm.continuous.comp continuous_subtype_val)
      (fun u h => unit_ne_zero u (e.symm.map_eq_zero_iff.mp h))).subtype_mk _

private theorem continuous_radial (k g : E → ℝ) (hg : Continuous g)
    (hg0 : g 0 = 0) (hk : ∀ x ≠ 0, ContinuousAt k x)
    (hbound : ∀ x, ‖k x • x‖ ≤ g x) : Continuous (fun x => k x • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hh := hδg hy
    rw [hg0, dist_zero_right, Real.norm_eq_abs] at hh
    rw [smul_zero, dist_zero_right]
    exact (hbound y).trans_lt ((le_abs_self _).trans_lt hh)
  · exact (hk x hx).smul continuousAt_id

private structure Gauge (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E → ℝ
  cont : Continuous f
  bound : ∀ x, ‖x‖ ≤ f x
  mul : ∀ (t : ℝ), 0 ≤ t → ∀ x, f (t • x) = t * f x

private theorem Gauge.at_zero (g : Gauge E) : g.f 0 = 0 := by
  simpa using g.mul 0 le_rfl (0 : E)

private theorem Gauge.pos (g : Gauge E) {x : E} (hx : x ≠ 0) : 0 < g.f x :=
  (norm_pos_iff.mpr hx).trans_le (g.bound x)

private def Gauge.toRound (g : Gauge E) (x : E) : E := (g.f x / ‖x‖) • x

private def Gauge.fromRound (g : Gauge E) (x : E) : E := (‖x‖ / g.f x) • x

private theorem Gauge.norm_toRound (g : Gauge E) (x : E) :
    ‖g.toRound x‖ = g.f x := by
  by_cases hx : x = 0
  · simp [hx, Gauge.toRound, g.at_zero]
  rw [Gauge.toRound, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (g.pos hx) (norm_pos_iff.mpr hx)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

private def Gauge.round (g : Gauge E) : E ≃ₜ E where
  toFun := g.toRound
  invFun := g.fromRound
  left_inv x := by
    by_cases hx : x = 0
    · simp [hx, Gauge.toRound, Gauge.fromRound]
    have hn := norm_pos_iff.mpr hx
    have hp := g.pos hx
    conv_lhs => rw [Gauge.fromRound, g.norm_toRound]
    rw [Gauge.toRound, g.mul _ (by positivity), smul_smul]
    apply Eq.trans _ (one_smul ℝ x)
    congr 1
    field_simp [hn.ne', hp.ne']
  right_inv x := by
    by_cases hx : x = 0
    · simp [hx, Gauge.toRound, Gauge.fromRound]
    have hn := norm_pos_iff.mpr hx
    have hp := g.pos hx
    have hd : 0 < ‖x‖ / g.f x := div_pos hn hp
    rw [Gauge.toRound, Gauge.fromRound, g.mul _ hd.le, norm_smul, Real.norm_eq_abs,
      abs_of_pos hd, smul_smul]
    apply Eq.trans _ (one_smul ℝ x)
    congr 1
    field_simp [hn.ne', hp.ne']
  continuous_toFun :=
    continuous_radial _ g.f g.cont g.at_zero
      (fun x hx => g.cont.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx))
      (fun x => (g.norm_toRound x).le)
  continuous_invFun := by
    refine continuous_radial _ (fun x : E => ‖x‖) continuous_norm norm_zero
      (fun x hx => continuous_norm.continuousAt.div g.cont.continuousAt (g.pos hx).ne') ?_
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have h := g.pos hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one h).mpr (g.bound x))

private theorem Gauge.round_norm (g : Gauge E) (x : E) : ‖g.round x‖ = g.f x :=
  g.norm_toRound x

private def Gauge.radialSurface (g : Gauge E) : Set E := {x | g.f x = 1}

private def Gauge.side (g : Gauge E) : Bool → Set E
  | false => {x | g.f x < 1}
  | true => {x | 1 < g.f x}

end Rays

section Regions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def polar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    {x : E // x ≠ 0} ≃ₜ UnitSphere E × Ioi (0 : ℝ) where
  toFun x := (direction x x.property, ⟨‖(x : E)‖, norm_pos_iff.mpr x.property⟩)
  invFun p := ⟨(p.2 : ℝ) • (p.1 : E), smul_ne_zero (ne_of_gt p.2.property) (unit_ne_zero p.1)⟩
  left_inv x := Subtype.ext (norm_smul_normalized (x : E))
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact (normalized_smul _ p.2.property).trans (normalized_unit p.1)
    · apply Subtype.ext
      change ‖(p.2 : ℝ) • (p.1 : E)‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.property, unit_norm p.1, mul_one]
  continuous_toFun :=
    ((continuous_normalized continuous_subtype_val Subtype.property).subtype_mk _).prodMk
      (continuous_subtype_val.norm.subtype_mk _)
  continuous_invFun :=
    (((continuous_subtype_val.comp continuous_snd : Continuous (fun p : UnitSphere E × Ioi (0 : ℝ) =>
      (p.2 : ℝ))).smul (continuous_subtype_val.comp continuous_fst))).subtype_mk _

private def Gauge.surfaceChart (g : Gauge E) : ↥g.radialSurface ≃ₜ UnitSphere E :=
  g.round.subtype fun x => by
    simp [Gauge.radialSurface, g.round_norm]

private def Gauge.insideChart (g : Gauge E) : ↥(g.side false) ≃ₜ E :=
  (g.round.subtype (q := fun x => x ∈ ball (0 : E) 1) fun x => by
    simp [Gauge.side, Metric.mem_ball, dist_zero_right, g.round_norm]).trans Homeomorph.unitBall.symm

private def beyondBall (E : Type*) [NormedAddCommGroup E] : Set E := {x | 1 < ‖x‖}

private theorem beyondBall_connected (hrank : 1 < Module.rank ℝ E) :
    IsConnected (beyondBall E) := by
  let _ : ConnectedSpace (UnitSphere E) :=
    isConnected_iff_connectedSpace.mp
      (isPathConnected_sphere hrank (0 : E) zero_le_one).isConnected
  let _ : ConnectedSpace (Ioi (1 : ℝ)) :=
    isConnected_iff_connectedSpace.mp
      ((convex_Ioi (𝕜 := ℝ) (1 : ℝ)).isConnected ⟨2, by norm_num⟩)
  let f : UnitSphere E × Ioi (1 : ℝ) → E := fun p => (p.2 : ℝ) • (p.1 : E)
  have he : range f = beyondBall E := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      change 1 < ‖(p.2 : ℝ) • (p.1 : E)‖
      have hp : 1 < (p.2 : ℝ) := p.2.property
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hp),
        unit_norm p.1, mul_one]
      exact p.2.property
    · intro hx
      change 1 < ‖x‖ at hx
      have hnx : x ≠ 0 := by rintro rfl; norm_num at hx
      exact ⟨(direction x hnx, ⟨‖x‖, hx⟩), norm_smul_normalized x⟩
  rw [← he]
  exact isConnected_range ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst))

private theorem connected_from_chart {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ConnectedSpace Z] {S : Set Y} (e : ↥S ≃ₜ Z) : IsConnected S :=
  isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)

private theorem Gauge.twoSides (g : Gauge E) (hrank : 1 < Module.rank ℝ E) :
    TwoSides g.radialSurface (g.side false) (g.side true) := by
  refine ⟨isOpen_lt g.cont continuous_const, isOpen_lt continuous_const g.cont,
    connected_from_chart g.insideChart, ?_, ?_, ?_⟩
  · have h : g.side true = g.round ⁻¹' beyondBall E := by
      ext x
      simp [Gauge.side, beyondBall, g.round_norm]
    rw [h, Homeomorph.isConnected_preimage]
    exact beyondBall_connected hrank
  · refine Set.disjoint_left.mpr fun x hx hy => ?_
    change g.f x < 1 at hx
    change 1 < g.f x at hy
    exact lt_asymm hx hy
  · ext x
    change g.f x < 1 ∨ 1 < g.f x ↔ g.f x ≠ 1
    exact ne_iff_lt_or_gt.symm

private def intervalReal : ↥(Ioo (0 : ℝ) 1) ≃ₜ ℝ :=
  (show ↥(Ioo (0 : ℝ) 1) ≃ₜ ↥(ball (0 : ℝ) 1) from
    { toFun := fun x => ⟨2 * (x : ℝ) - 1, by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩
      invFun := fun y => ⟨((y : ℝ) + 1) / 2, by
        have hy := y.property
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      left_inv := fun x => Subtype.ext (by change (2 * (x : ℝ) - 1 + 1) / 2 = x; ring)
      right_inv := fun y => Subtype.ext (by change 2 * (((y : ℝ) + 1) / 2) - 1 = y; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  ).trans Homeomorph.unitBall.symm

private def stripChart {Y : Type*} [TopologicalSpace Y] (l u : Y → ℝ)
    (hl : Continuous l) (hu : Continuous u) :
    {p : Y × ℝ // l p.1 < p.2 ∧ p.2 < u p.1} ≃ₜ
      {y : Y // l y < u y} × Ioo (0 : ℝ) 1 where
  toFun p :=
    (⟨p.val.1, p.property.1.trans p.property.2⟩,
      ⟨(p.val.2 - l p.val.1) / (u p.val.1 - l p.val.1),
       div_pos (sub_pos.mpr p.property.1) (sub_pos.mpr (p.property.1.trans p.property.2)),
       (div_lt_one (sub_pos.mpr (p.property.1.trans p.property.2))).mpr
        (sub_lt_sub_right p.property.2 _)⟩)
  invFun q := ⟨(q.1.val, l q.1 + (q.2 : ℝ) * (u q.1 - l q.1)), by
    have hp : 0 < u q.1 - l q.1 := sub_pos.mpr q.1.property
    exact ⟨lt_add_of_pos_right _ (mul_pos q.2.property.1 hp),
      by linarith [mul_lt_mul_of_pos_right q.2.property.2 hp]⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change l p.val.1 + (p.val.2 - l p.val.1) / (u p.val.1 - l p.val.1) *
      (u p.val.1 - l p.val.1) = _
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (p.property.1.trans p.property.2).ne')]
    ring
  right_inv q := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change (l q.1 + (q.2 : ℝ) * (u q.1 - l q.1) - l q.1) / (u q.1 - l q.1) = q.2
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr q.1.property.ne')]
  continuous_toFun := by
    have cf := continuous_fst.comp (continuous_subtype_val :
      Continuous (fun p : {p : Y × ℝ // l p.1 < p.2 ∧ p.2 < u p.1} => p.val))
    have cs := continuous_snd.comp (continuous_subtype_val :
      Continuous (fun p : {p : Y × ℝ // l p.1 < p.2 ∧ p.2 < u p.1} => p.val))
    exact (cf.subtype_mk _).prodMk (((cs.sub (hl.comp cf)).div ((hu.comp cf).sub (hl.comp cf))
      fun p => sub_ne_zero.mpr (p.property.1.trans p.property.2).ne').subtype_mk _)
  continuous_invFun := by
    have cf := continuous_subtype_val.comp (continuous_fst :
      Continuous (fun q : {y : Y // l y < u y} × Ioo (0 : ℝ) 1 => q.1))
    have cs := continuous_subtype_val.comp (continuous_snd :
      Continuous (fun q : {y : Y // l y < u y} × Ioo (0 : ℝ) 1 => q.2))
    exact (cf.prodMk ((hl.comp cf).add (cs.mul ((hu.comp cf).sub (hl.comp cf))))).subtype_mk _

end Regions

section GaugeRegions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scale_min (t a b : ℝ) (ht : 0 ≤ t) :
    t * min a b = min (t * a) (t * b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h ht)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h ht)]

private theorem scale_max (t a b : ℝ) (ht : 0 ≤ t) :
    t * max a b = max (t * a) (t * b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ht)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ht)]

private def Gauge.inf (g h : Gauge E) : Gauge E where
  f x := min (g.f x) (h.f x)
  cont := g.cont.min h.cont
  bound x := le_min (g.bound x) (h.bound x)
  mul t ht x := by
    simp only [g.mul t ht x, h.mul t ht x, scale_min t _ _ ht]

private def Gauge.sup (g h : Gauge E) : Gauge E where
  f x := max (g.f x) (h.f x)
  cont := g.cont.max h.cont
  bound x := (g.bound x).trans (le_max_left _ _)
  mul t ht x := by
    simp only [g.mul t ht x, h.mul t ht x, scale_max t _ _ ht]

private def Gauge.normGauge (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Gauge E where
  f x := ‖x‖
  cont := continuous_norm
  bound _ := le_rfl
  mul t ht x := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

private def refineChart {Y : Type*} [TopologicalSpace Y] (p q : Y → Prop)
    (h : ∀ x, p x → q x) : Subtype p ≃ₜ {x : Subtype q // p x.val} where
  toFun x := ⟨⟨x.val, h x.val x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def positiveStripChart {Y : Type*} [TopologicalSpace Y] (l u : Y → ℝ)
    (hl : ∀ x, 0 < l x) :
    {p : Y × Ioi (0 : ℝ) // l p.1 < p.2.val ∧ p.2.val < u p.1} ≃ₜ
      {p : Y × ℝ // l p.1 < p.2 ∧ p.2 < u p.1} where
  toFun p := ⟨(p.val.1, p.val.2.val), p.property⟩
  invFun p := ⟨(p.val.1, ⟨p.val.2, (hl p.val.1).trans p.property.1⟩), p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def betweenGauges (g h : Gauge E) : Set E := {x | 1 < g.f x ∧ h.f x < 1}

private def Gauge.directions (g h : Gauge E) : Set (UnitSphere E) :=
  {u | h.f (u : E) < g.f (u : E)}

private def Gauge.mixedChart (g h : Gauge E) :
    ↥(betweenGauges g h) ≃ₜ ↥(g.directions h) × Ioo (0 : ℝ) 1 := by
  let l : UnitSphere E → ℝ := fun u => (g.f (u : E))⁻¹
  let v : UnitSphere E → ℝ := fun u => (h.f (u : E))⁻¹
  have hL (u : UnitSphere E) : 0 < g.f (u : E) := g.pos (unit_ne_zero u)
  have hV (u : UnitSphere E) : 0 < h.f (u : E) := h.pos (unit_ne_zero u)
  let p : UnitSphere E × Ioi (0 : ℝ) → Prop := fun z =>
    l z.1 < z.2.val ∧ z.2.val < v z.1
  let e := (polar E).symm.subtype (p := p)
    (q := fun x : {x : E // x ≠ 0} => x.val ∈ betweenGauges g h) (by
    intro z
    change (g.f (z.1 : E))⁻¹ < z.2.val ∧ z.2.val < (h.f (z.1 : E))⁻¹ ↔
      1 < g.f ((z.2 : ℝ) • (z.1 : E)) ∧ h.f ((z.2 : ℝ) • (z.1 : E)) < 1
    rw [g.mul _ z.2.property.le, h.mul _ z.2.property.le, ← one_div, ← one_div,
      div_lt_iff₀ (hL z.1), lt_div_iff₀ (hV z.1)])
  have hneq (x : E) (hx : x ∈ betweenGauges g h) : x ≠ 0 := by
    rintro rfl
    have he : 1 < g.f 0 := hx.1
    norm_num [g.at_zero] at he
  have hEq : {u : UnitSphere E | l u < v u} = g.directions h := by
    ext u
    change (g.f (u : E))⁻¹ < (h.f (u : E))⁻¹ ↔ h.f (u : E) < g.f (u : E)
    exact inv_lt_inv₀ (hL u) (hV u)
  exact (refineChart _ _ hneq).trans (e.symm.trans
    ((positiveStripChart l v (fun u => inv_pos.mpr (hL u))).trans
    ((stripChart l v ((g.cont.comp continuous_subtype_val).inv₀ fun u => (hL u).ne')
      ((h.cont.comp continuous_subtype_val).inv₀ fun u => (hV u).ne')).trans
      ((Homeomorph.setCongr hEq).prodCongr (Homeomorph.refl _)))))

end GaugeRegions

section Geometry

private abbrev X := ℝ × ℂ

private def realCoords : ℝ ≃L[ℝ] Euclidean 1 :=
  (LinearEquiv.ofFinrankEq ℝ (Euclidean 1)
    (by simp [Euclidean])).toContinuousLinearEquiv

private def complexCoords : ℂ ≃L[ℝ] Euclidean 2 :=
  (LinearEquiv.ofFinrankEq ℂ (Euclidean 2)
    (by simp [Euclidean, Complex.finrank_real_complex])).toContinuousLinearEquiv

private def ambientCoords : X ≃L[ℝ] Euclidean 3 :=
  (LinearEquiv.ofFinrankEq X (Euclidean 3)
    (by norm_num [X, Euclidean, Module.finrank_prod, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin])).toContinuousLinearEquiv

private theorem ambientRank : 1 < Module.rank ℝ X := by
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show 1 < Module.finrank ℝ X by
    norm_num [X, Module.finrank_prod, Complex.finrank_real_complex])

private def preimageChart {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (s : Set Z) : ↥(e ⁻¹' s) ≃ₜ ↥s :=
  e.subtype (fun _ => Iff.rfl)

private theorem preimageSurface {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) {m : ℕ} {s : Set Z} (hs : IsSurface m s) : IsSurface m (e ⁻¹' s) :=
  ⟨hs.1, ⟨(preimageChart e s).trans hs.2.some⟩⟩

private theorem preimageSides {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) {s u v : Set Z} (h : TwoSides s u v) :
    TwoSides (e ⁻¹' s) (e ⁻¹' u) (e ⁻¹' v) := by
  rcases h with ⟨ho, hp, hc, hd, hsep, hUnion⟩
  exact ⟨ho.preimage e.continuous, hp.preimage e.continuous, e.isConnected_preimage.mpr hc,
    e.isConnected_preimage.mpr hd, Set.disjoint_left.mpr (fun _ hu hv => Set.disjoint_left.mp hsep hu hv),
    by rw [← Set.preimage_union, hUnion, Set.preimage_compl]⟩

private theorem gaugeSurface (g : Gauge X) : IsSurface 3 g.radialSurface :=
  ⟨by decide, ⟨g.surfaceChart.trans (sphereEquiv ambientCoords)⟩⟩

private theorem sideRegionShape (g : Gauge X) (b : Bool) :
    IsRegionShape 3 (g.side b) := by
  let e := ambientCoords.toHomeomorph
  refine Or.inl ⟨e.symm ⁻¹' (g.side b), ?_, ⟨(preimageChart e.symm (g.side b)).symm⟩⟩
  refine ⟨e.symm ⁻¹' g.radialSurface, e.symm ⁻¹' (g.side (!b)),
    preimageSurface e.symm (gaugeSurface g), ?_⟩
  have hs := g.twoSides ambientRank
  apply preimageSides e.symm
  cases b
  · exact hs
  · rcases hs with ⟨ho, hp, hc, hd, hsep, he⟩
    exact ⟨hp, ho, hd, hc, hsep.symm, (union_comm _ _).trans he⟩

private theorem shape_from_chart {s : Set X} (e : ↥s ≃ₜ X) :
    IsConnected s ∧ IsRegionShape 3 s := by
  refine ⟨connected_from_chart e, ?_⟩
  obtain ⟨u, hu, ⟨f⟩⟩ | ⟨u, hu, ⟨f⟩⟩ := sideRegionShape (Gauge.normGauge X) false
  · exact Or.inl ⟨u, hu, ⟨e.trans (((Gauge.normGauge X).insideChart).symm.trans f)⟩⟩
  · exact Or.inr ⟨u, hu, ⟨e.trans (((Gauge.normGauge X).insideChart).symm.trans f)⟩⟩

end Geometry

section Angular

private structure Height where
  f : ℂ → ℝ
  cont : Continuous f
  bound : ∀ w, |f w| ≤ ‖w‖ / 2
  mul : ∀ (t : ℝ), 0 ≤ t → ∀ w, f (t • w) = t * f w

private def Height.neg (h : Height) : Height where
  f w := -h.f w
  cont := h.cont.neg
  bound w := by simpa only [abs_neg] using h.bound w
  mul t ht w := by rw [h.mul t ht w, mul_neg]

private theorem Height.bounds (h : Height) (w : ℂ) :
    -(‖w‖ / 2) ≤ h.f w ∧ h.f w ≤ ‖w‖ / 2 :=
  abs_le.mp (h.bound w)

private def sectionChart (g : X → ℝ) (hg : Continuous g)
    (hMul : ∀ (t : ℝ), 0 ≤ t → ∀ x, g (t • x) = t * g x) :
    {u : UnitSphere X // 0 < g (u.val : X)} ≃ₜ {x : X // g x = 1} := by
  have h0 : g 0 = 0 := by simpa using hMul 0 le_rfl (0 : X)
  have hn (x : {x : X // g x = 1}) : x.val ≠ 0 := by
    intro h
    have hx := x.property
    rw [h, h0] at hx
    norm_num at hx
  refine {
    toFun := fun u => ⟨(g (u.val : X))⁻¹ • (u.val : X), ?_⟩
    invFun := fun x => ⟨direction x.val (hn x), ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · rw [hMul _ (inv_pos.mpr u.property).le, inv_mul_cancel₀ u.property.ne']
  · change 0 < g ((‖x.val‖ : ℝ)⁻¹ • x.val)
    rw [hMul _ (by positivity), x.property, mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr (hn x))
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    exact (normalized_smul _ (inv_pos.mpr u.property)).trans (normalized_unit u.val)
  · intro x
    apply Subtype.ext
    change (g (normalized x.val))⁻¹ • normalized x.val = x.val
    rw [show g (normalized x.val) = ‖x.val‖⁻¹ by
      rw [normalized, hMul _ (by positivity), x.property, mul_one]]
    rw [inv_inv, norm_smul_normalized]
  · have cu : Continuous (fun u : {u : UnitSphere X // 0 < g (u.val : X)} => (u.val : X)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (((hg.comp cu).inv₀ fun u => u.property.ne').smul cu).subtype_mk _
  · exact ((continuous_normalized continuous_subtype_val hn).subtype_mk _).subtype_mk _

private def capChart (h : Height) (s : ℝ) (hs : s * s = 1) :
    {u : UnitSphere X // 0 < s * ((u.val : X).1 - h.f (u.val : X).2)} ≃ₜ ℂ := by
  let g : X → ℝ := fun x => s * (x.1 - h.f x.2)
  have hg : Continuous g := continuous_const.mul (continuous_fst.sub (h.cont.comp continuous_snd))
  have hMul (t : ℝ) (ht : 0 ≤ t) (x : X) : g (t • x) = t * g x := by
    change s * (t * x.1 - h.f (t • x.2)) = t * (s * (x.1 - h.f x.2))
    rw [h.mul t ht]
    ring
  have hsec (w : ℂ) : g (s + h.f w, w) = 1 := by
    change s * (s + h.f w - h.f w) = 1
    rw [add_sub_cancel_right, hs]
  refine (sectionChart g hg hMul).trans {
    toFun := fun x => x.val.2
    invFun := fun w => ⟨(s + h.f w, w), hsec w⟩
    left_inv := ?_
    right_inv := fun _ => rfl
    continuous_toFun := continuous_snd.comp continuous_subtype_val
    continuous_invFun := ((continuous_const.add h.cont).prodMk continuous_id).subtype_mk hsec }
  · intro x
    have hx : s * (x.val.1 - h.f x.val.2) = 1 := x.property
    have hprod := congrArg (s * ·) hx
    rw [← mul_assoc, hs, one_mul, mul_one] at hprod
    apply Subtype.ext
    exact Prod.ext (by linarith) rfl

private def graphChart (h : Height) :
    {u : UnitSphere X // (u.val : X).1 = h.f (u.val : X).2} ≃ₜ UnitSphere ℂ := by
  have hw (x : X) (he : x.1 = h.f x.2) : ‖x‖ = ‖x.2‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, he, max_eq_right]
    have hn := norm_nonneg x.2
    linarith [h.bound x.2]
  have hu (u : {u : UnitSphere X // (u.val : X).1 = h.f (u.val : X).2}) :
      u.val.val.2 ∈ sphere (0 : ℂ) 1 := by
    have hn := unit_norm u.val
    rw [hw _ u.property] at hn
    simpa using hn
  have hv (w : UnitSphere ℂ) : (h.f (w : ℂ), (w : ℂ)) ∈ sphere (0 : X) 1 := by
    have he := hw (h.f (w : ℂ), (w : ℂ)) rfl
    simpa only [Metric.mem_sphere, dist_zero_right, he] using unit_norm w
  refine {
    toFun := fun u => ⟨u.val.val.2, hu u⟩
    invFun := fun w => ⟨⟨(h.f (w : ℂ), (w : ℂ)), hv w⟩, rfl⟩
    left_inv := ?_
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hu
    continuous_invFun :=
      ((((h.cont.comp continuous_subtype_val).prodMk continuous_subtype_val).subtype_mk hv).subtype_mk
        fun _ => rfl) }
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext u.property.symm rfl

private def bandChart (l h : Height) :
    {u : UnitSphere X // l.f (u.val : X).2 < (u.val : X).1 ∧ (u.val : X).1 < h.f (u.val : X).2} ≃ₜ
      {w : UnitSphere ℂ // l.f (w : ℂ) < h.f (w : ℂ)} × Ioo (0 : ℝ) 1 := by
  have hw (x : X) (hl : l.f x.2 < x.1) (hh : x.1 < h.f x.2) : ‖x‖ = ‖x.2‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, max_eq_right]
    exact abs_le.mpr ⟨by linarith [(l.bounds x.2).1, norm_nonneg x.2],
      by linarith [(h.bounds x.2).2, norm_nonneg x.2]⟩
  let em :
    {u : UnitSphere X // l.f (u.val : X).2 < (u.val : X).1 ∧ (u.val : X).1 < h.f (u.val : X).2} ≃ₜ
      {p : UnitSphere ℂ × ℝ // l.f (p.1 : ℂ) < p.2 ∧ p.2 < h.f (p.1 : ℂ)} := {
    toFun := fun u => ⟨(⟨u.val.val.2, by
      have hn := unit_norm u.val
      rw [hw _ u.property.1 u.property.2] at hn
      simpa using hn⟩, u.val.val.1), u.property⟩
    invFun := fun p => ⟨⟨(p.val.2, (p.val.1 : ℂ)), by
      have he := hw (p.val.2, (p.val.1 : ℂ)) p.property.1 p.property.2
      simpa only [Metric.mem_sphere, dist_zero_right, he] using unit_norm p.val.1⟩, p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact em.trans (stripChart _ _ (l.cont.comp continuous_subtype_val) (h.cont.comp continuous_subtype_val))

private def upperHeight : Height where
  f w := ‖w‖ / 2
  cont := continuous_norm.div_const _
  bound w := by rw [abs_of_nonneg (by positivity)]
  mul t ht w := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    ring

private def midHeight : Height where
  f w := w.re / 2
  cont := Complex.continuous_re.div_const _
  bound w := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm w) (by norm_num)
  mul t _ w := by
    rw [Complex.smul_re]
    ring

private def crossHeight : Height where
  f w := max (2 * midHeight.f w - upperHeight.f w)
    ((2 * midHeight.f w - upperHeight.f w) / 3)
  cont := ((continuous_const.mul midHeight.cont).sub upperHeight.cont).max
    (((continuous_const.mul midHeight.cont).sub upperHeight.cont).div_const _)
  bound w := by
    have ht := midHeight.bounds w
    change |max (2 * midHeight.f w - ‖w‖ / 2) ((2 * midHeight.f w - ‖w‖ / 2) / 3)| ≤ _
    refine abs_le.mpr ⟨le_max_of_le_right (by linarith [ht.1]), max_le (by linarith [ht.2]) ?_⟩
    linarith [ht.2, norm_nonneg w]
  mul t ht w := by
    rw [midHeight.mul t ht w, upperHeight.mul t ht w, scale_max t _ _ ht]
    congr 1 <;> ring

private theorem cross_le_mid (w : ℂ) : crossHeight.f w ≤ midHeight.f w := by
  have ht := midHeight.bounds w
  change max (2 * midHeight.f w - ‖w‖ / 2) ((2 * midHeight.f w - ‖w‖ / 2) / 3) ≤ _
  exact max_le (by linarith [ht.2]) (by linarith [ht.1])

private theorem cross_lt_upper (w : UnitSphere ℂ) :
    crossHeight.f w < upperHeight.f w ↔ (w : ℂ).re < 1 := by
  change max (2 * ((w : ℂ).re / 2) - ‖(w : ℂ)‖ / 2) ((2 * ((w : ℂ).re / 2) - ‖(w : ℂ)‖ / 2) / 3) <
    ‖(w : ℂ)‖ / 2 ↔ (w : ℂ).re < 1
  rw [max_lt_iff, unit_norm w]
  constructor
  · exact fun h => by linarith [h.1]
  · exact fun h => ⟨by linarith, by linarith⟩

private theorem lower_lt_mid (w : UnitSphere ℂ) :
    upperHeight.neg.f w < midHeight.f w ↔ -1 < (w : ℂ).re := by
  change -(‖(w : ℂ)‖ / 2) < (w : ℂ).re / 2 ↔ -1 < (w : ℂ).re
  rw [unit_norm w]
  constructor <;> intro h <;> linarith

end Angular

section Diagram

private def polePos : UnitSphere ℂ := ⟨1, by simp⟩
private def poleNeg : UnitSphere ℂ := ⟨-1, by simp⟩

private theorem complex_im_zero_of_re (w : ℂ) (h : |w.re| = ‖w‖) : w.im = 0 := by
  have h₂ := Complex.normSq_eq_norm_sq w
  rw [Complex.normSq_apply, ← h, sq_abs] at h₂
  nlinarith

private theorem re_lt_iff (u : UnitSphere ℂ) : (u : ℂ).re < 1 ↔ u ≠ polePos := by
  have hle := (abs_le.mp (Complex.abs_re_le_norm (u : ℂ))).2
  rw [unit_norm u] at hle
  constructor
  · rintro h rfl
    norm_num [polePos] at h
  · intro h
    refine hle.lt_of_ne (fun hr => h ?_)
    have hi : (u : ℂ).im = 0 :=
      complex_im_zero_of_re _ (by rw [hr, unit_norm u, abs_one])
    exact Subtype.ext (Complex.ext (by simpa [polePos] using hr) (by simpa [polePos] using hi))

private theorem neg_lt_re_iff (u : UnitSphere ℂ) : -1 < (u : ℂ).re ↔ u ≠ poleNeg := by
  have hle := (abs_le.mp (Complex.abs_re_le_norm (u : ℂ))).1
  rw [unit_norm u] at hle
  constructor
  · rintro h rfl
    norm_num [poleNeg] at h
  · intro h
    refine hle.lt_of_ne (fun hr => h ?_)
    have hi : (u : ℂ).im = 0 :=
      complex_im_zero_of_re _ (by rw [← hr, unit_norm u, abs_neg, abs_one])
    exact Subtype.ext (Complex.ext (by simpa [poleNeg] using hr.symm) (by simpa [poleNeg] using hi))

private def punctureChart (p : UnitSphere ℂ) : {u : UnitSphere ℂ // u ≠ p} ≃ₜ ℝ := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  let e := stereographic' 1 p
  have hs : {u : UnitSphere ℂ | u ≠ p} = e.source := by
    ext u
    simp [e, stereographic'_source]
  have ht : e.target = (Set.univ : Set (Euclidean 1)) := stereographic'_target p
  let eu : ↥(Set.univ : Set (Euclidean 1)) ≃ₜ Euclidean 1 := {
    toFun := Subtype.val
    invFun := fun x => ⟨x, Set.mem_univ x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _ }
  exact (Homeomorph.setCongr hs).trans
    (e.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr ht).trans (eu.trans realCoords.symm.toHomeomorph)))

private theorem fst_bound (x : X) : |x.1| ≤ ‖x‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact le_max_left _ _

private theorem snd_bound (x : X) : ‖x.2‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  exact le_max_right _ _

private def gaugeA : Gauge X where
  f x := 4 * ‖x‖ - (|x.1| - upperHeight.f x.2)
  cont := (continuous_const.mul continuous_norm).sub
    (continuous_fst.abs.sub (upperHeight.cont.comp continuous_snd))
  bound x := by
    change ‖x‖ ≤ 4 * ‖x‖ - (|x.1| - ‖x.2‖ / 2)
    linarith [fst_bound x, norm_nonneg x, norm_nonneg x.2]
  mul t ht x := by
    change 4 * ‖t • x‖ - (|t * x.1| - upperHeight.f (t • x.2)) =
      t * (4 * ‖x‖ - (|x.1| - upperHeight.f x.2))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht, upperHeight.mul t ht]
    ring

private def gaugeB : Gauge X where
  f x := 4 * ‖x‖
  cont := continuous_const.mul continuous_norm
  bound x := by linarith [norm_nonneg x]
  mul t ht x := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]; ring

private def gaugeC : Gauge X where
  f x := 4 * ‖x‖ - 2 * (x.1 - midHeight.f x.2)
  cont := (continuous_const.mul continuous_norm).sub
    (continuous_const.mul (continuous_fst.sub (midHeight.cont.comp continuous_snd)))
  bound x := by
    have hz := (abs_le.mp (fst_bound x)).2
    have ht := (midHeight.bounds x.2).1
    linarith [snd_bound x]
  mul t ht x := by
    change 4 * ‖t • x‖ - 2 * (t * x.1 - midHeight.f (t • x.2)) =
      t * (4 * ‖x‖ - 2 * (x.1 - midHeight.f x.2))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, midHeight.mul t ht]
    ring

private theorem ab_lt (x : X) : gaugeA.f x < gaugeB.f x ↔ upperHeight.f x.2 < |x.1| := by
  dsimp [gaugeA, gaugeB]
  constructor <;> intro h <;> linarith

private theorem ba_lt (x : X) : gaugeB.f x < gaugeA.f x ↔ |x.1| < upperHeight.f x.2 := by
  dsimp [gaugeA, gaugeB]
  constructor <;> intro h <;> linarith

private theorem ab_eq (x : X) : gaugeA.f x = gaugeB.f x ↔ |x.1| = upperHeight.f x.2 := by
  dsimp [gaugeA, gaugeB]
  constructor <;> intro h <;> linarith

private theorem cb_lt (x : X) : gaugeC.f x < gaugeB.f x ↔ midHeight.f x.2 < x.1 := by
  dsimp [gaugeC, gaugeB]
  constructor <;> intro h <;> linarith

private theorem bc_lt (x : X) : gaugeB.f x < gaugeC.f x ↔ x.1 < midHeight.f x.2 := by
  dsimp [gaugeC, gaugeB]
  constructor <;> intro h <;> linarith

private theorem bc_eq (x : X) : gaugeB.f x = gaugeC.f x ↔ x.1 = midHeight.f x.2 := by
  dsimp [gaugeC, gaugeB]
  constructor <;> intro h <;> linarith

private theorem ca_lt (x : X) : gaugeC.f x < gaugeA.f x ↔ crossHeight.f x.2 < x.1 := by
  dsimp [gaugeA, gaugeC, crossHeight]
  rw [max_lt_iff]
  by_cases hz : 0 ≤ x.1
  · rw [abs_of_nonneg hz]
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩
  · rw [abs_of_neg (lt_of_not_ge hz)]
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩

private theorem ac_lt (x : X) : gaugeA.f x < gaugeC.f x ↔ x.1 < crossHeight.f x.2 := by
  dsimp [gaugeA, gaugeC, crossHeight]
  rw [lt_max_iff]
  by_cases hz : 0 ≤ x.1
  · rw [abs_of_nonneg hz]
    exact ⟨fun h => Or.inl (by linarith), fun h => by rcases h with h | h <;> linarith⟩
  · rw [abs_of_neg (lt_of_not_ge hz)]
    exact ⟨fun h => Or.inr (by linarith), fun h => by rcases h with h | h <;> linarith⟩

private theorem ac_eq (x : X) : gaugeA.f x = gaugeC.f x ↔ x.1 = crossHeight.f x.2 := by
  simp only [le_antisymm_iff, ← not_lt, ac_lt, ca_lt]

private def capUpper (h : Height) :
    {u : UnitSphere X // h.f (u.val : X).2 < (u.val : X).1} ≃ₜ ℂ :=
  (Homeomorph.setCongr (by
    ext u
    change h.f u.val.2 < u.val.1 ↔ 0 < 1 * (u.val.1 - h.f u.val.2)
    simp only [one_mul, sub_pos])).trans (capChart h 1 (by norm_num))

private def capLower (h : Height) :
    {u : UnitSphere X // (u.val : X).1 < h.f (u.val : X).2} ≃ₜ ℂ :=
  (Homeomorph.setCongr (by
    ext u
    change u.val.1 < h.f u.val.2 ↔ 0 < (-1) * (u.val.1 - h.f u.val.2)
    constructor <;> intro h' <;> linarith)).trans (capChart h (-1) (by norm_num))

private def wedgeUpper :
    {u : UnitSphere X // crossHeight.f (u.val : X).2 < (u.val : X).1 ∧
      (u.val : X).1 < upperHeight.f (u.val : X).2} ≃ₜ ℂ :=
  (bandChart crossHeight upperHeight).trans
    (((Homeomorph.setCongr (by ext u; exact (cross_lt_upper u).trans (re_lt_iff u))).prodCongr
      (Homeomorph.refl _)).trans
      (((punctureChart polePos).prodCongr intervalReal).trans
        (Complex.equivRealProdCLM.symm.toHomeomorph)))

private def wedgeLower :
    {u : UnitSphere X // upperHeight.neg.f (u.val : X).2 < (u.val : X).1 ∧
      (u.val : X).1 < midHeight.f (u.val : X).2} ≃ₜ ℂ :=
  (bandChart upperHeight.neg midHeight).trans
    (((Homeomorph.setCongr (by ext u; exact (lower_lt_mid u).trans (neg_lt_re_iff u))).prodCongr
      (Homeomorph.refl _)).trans
      (((punctureChart poleNeg).prodCongr intervalReal).trans (Complex.equivRealProdCLM.symm.toHomeomorph)))

end Diagram

section FullRegions

private theorem mixed_shape (g h : Gauge X) (e : ↥(g.directions h) ≃ₜ ℂ) :
    IsConnected (betweenGauges g h) ∧ IsRegionShape 3 (betweenGauges g h) :=
  shape_from_chart ((g.mixedChart h).trans ((e.prodCongr intervalReal).trans (Homeomorph.prodComm ℂ ℝ)))

private def dirOnlyA : ↥((gaugeB.inf gaugeC).directions gaugeA) ≃ₜ ℂ :=
  (Homeomorph.setCongr (by
    ext u
    let x : X := u.val
    change gaugeA.f x < min (gaugeB.f x) (gaugeC.f x) ↔ x.1 < upperHeight.neg.f x.2
    rw [lt_min_iff, ab_lt, ac_lt]
    have hl := crossHeight.bounds x.2
    have ha : 0 ≤ upperHeight.f x.2 := by change 0 ≤ ‖x.2‖ / 2; positivity
    change -(upperHeight.f x.2) ≤ crossHeight.f x.2 ∧ crossHeight.f x.2 ≤ upperHeight.f x.2 at hl
    change _ ↔ x.1 < -(upperHeight.f x.2)
    by_cases hz : 0 ≤ x.1
    · rw [abs_of_nonneg hz]
      constructor
      · rintro ⟨h₁,h₂⟩
        linarith [hl.2]
      · intro hn
        linarith
    · rw [abs_of_neg (lt_of_not_ge hz)]
      constructor
      · rintro ⟨h₁,_⟩
        linarith
      · intro h
        exact ⟨by linarith, h.trans_le hl.1⟩)).trans (capLower upperHeight.neg)

private def dirOutsideB : ↥(gaugeB.directions (gaugeA.sup gaugeC)) ≃ₜ ℂ :=
  (Homeomorph.setCongr (by
    ext u
    let x : X := u.val
    change max (gaugeA.f x) (gaugeC.f x) < gaugeB.f x ↔ upperHeight.f x.2 < x.1
    rw [max_lt_iff, ab_lt, cb_lt]
    have ht := midHeight.bounds x.2
    have ha : 0 ≤ upperHeight.f x.2 := by change 0 ≤ ‖x.2‖ / 2; positivity
    change -(upperHeight.f x.2) ≤ midHeight.f x.2 ∧ midHeight.f x.2 ≤ upperHeight.f x.2 at ht
    by_cases hz : 0 ≤ x.1
    · rw [abs_of_nonneg hz]
      exact ⟨And.left, fun h => ⟨h, ht.2.trans_lt h⟩⟩
    · rw [abs_of_neg (lt_of_not_ge hz)]
      constructor
      · rintro ⟨h₁,h₂⟩
        linarith [ht.1]
      · intro h
        linarith)).trans (capUpper upperHeight)

private def dirOnlyC : ↥((gaugeA.inf gaugeB).directions gaugeC) ≃ₜ ℂ :=
  (Homeomorph.setCongr (by
    ext u
    let x : X := u.val
    change gaugeC.f x < min (gaugeA.f x) (gaugeB.f x) ↔ midHeight.f x.2 < x.1
    rw [lt_min_iff, ca_lt, cb_lt]
    exact ⟨And.right, fun e => ⟨(cross_le_mid _).trans_lt e, e⟩⟩)).trans (capUpper midHeight)

private def dirOutsideC : ↥(gaugeC.directions (gaugeA.sup gaugeB)) ≃ₜ ℂ :=
  (Homeomorph.setCongr (by
    ext u
    let x : X := u.val
    change max (gaugeA.f x) (gaugeB.f x) < gaugeC.f x ↔ x.1 < crossHeight.f x.2
    rw [max_lt_iff, ac_lt, bc_lt]
    exact ⟨And.left, fun e => ⟨e, e.trans_le (cross_le_mid _)⟩⟩)).trans (capLower crossHeight)

private def dirOutsideA : ↥(gaugeA.directions (gaugeB.sup gaugeC)) ≃ₜ ℂ :=
  (Homeomorph.setCongr (by
    ext u
    let x : X := u.val
    change max (gaugeB.f x) (gaugeC.f x) < gaugeA.f x ↔
      crossHeight.f x.2 < x.1 ∧ x.1 < upperHeight.f x.2
    rw [max_lt_iff, ba_lt, ca_lt, abs_lt]
    have hl : -upperHeight.f x.2 ≤ crossHeight.f x.2 := (crossHeight.bounds x.2).1
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hl.trans_lt h.1, h.2⟩, h.1⟩⟩)).trans wedgeUpper

private def dirOnlyB : ↥((gaugeA.inf gaugeC).directions gaugeB) ≃ₜ ℂ :=
  (Homeomorph.setCongr (by
    ext u
    let x : X := u.val
    change gaugeB.f x < min (gaugeA.f x) (gaugeC.f x) ↔
      -(upperHeight.f x.2) < x.1 ∧ x.1 < midHeight.f x.2
    rw [lt_min_iff, ba_lt, bc_lt, abs_lt]
    have ht : midHeight.f x.2 ≤ upperHeight.f x.2 := (midHeight.bounds x.2).2
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le ht⟩, h.2⟩⟩)).trans wedgeLower

private def region (a b c : Bool) : Set X :=
  gaugeA.side a ∩ (gaugeB.side b ∩ gaugeC.side c)

private theorem regions (a b c : Bool) : IsConnected (region a b c) ∧ IsRegionShape 3 (region a b c) := by
  have he : region false false false = (gaugeA.sup (gaugeB.sup gaugeC)).side false := by
    ext x
    simp [region, Gauge.side, Gauge.sup]
  have hf : region true true true = (gaugeA.inf (gaugeB.inf gaugeC)).side true := by
    ext x
    simp [region, Gauge.side, Gauge.inf]
  · cases a <;> cases b <;> cases c
    · rw [he]
      exact ⟨((gaugeA.sup (gaugeB.sup gaugeC)).twoSides ambientRank).2.2.1, sideRegionShape _ _⟩
    · simpa only [region, Gauge.side, betweenGauges, Gauge.sup, max_lt_iff, Set.ofPred_and,
        inter_assoc, inter_comm, inter_left_comm] using mixed_shape _ _ dirOutsideC
    · simpa only [region, Gauge.side, betweenGauges, Gauge.sup, max_lt_iff, Set.ofPred_and,
        inter_assoc, inter_comm, inter_left_comm] using mixed_shape _ _ dirOutsideB
    · simpa only [region, Gauge.side, betweenGauges, Gauge.inf, lt_min_iff, Set.ofPred_and,
        inter_assoc, inter_comm, inter_left_comm] using mixed_shape _ _ dirOnlyA
    · simpa only [region, Gauge.side, betweenGauges, Gauge.sup, max_lt_iff, Set.ofPred_and,
        inter_assoc, inter_comm, inter_left_comm] using mixed_shape _ _ dirOutsideA
    · simpa only [region, Gauge.side, betweenGauges, Gauge.inf, lt_min_iff, Set.ofPred_and,
        inter_assoc, inter_comm, inter_left_comm] using mixed_shape _ _ dirOnlyB
    · simpa only [region, Gauge.side, betweenGauges, Gauge.inf, lt_min_iff, Set.ofPred_and,
        inter_assoc, inter_comm, inter_left_comm] using mixed_shape _ _ dirOnlyC
    · rw [hf]
      exact ⟨((gaugeA.inf (gaugeB.inf gaugeC)).twoSides ambientRank).2.2.2.1, sideRegionShape _ _⟩

end FullRegions

section Intersections

private def levelHeight (g : Gauge X) (h : Height) : Set X :=
  {x | g.f x = 1 ∧ x.1 = h.f x.2}

private def levelHeightChart (g : Gauge X) (h : Height) :
    ↥(levelHeight g h) ≃ₜ UnitSphere ℂ := by
  let e : ↥(levelHeight g h) ≃ₜ {x : ↥g.radialSurface // x.val.1 = h.f x.val.2} := {
    toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
    invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  refine e.trans ((g.surfaceChart.subtype ?_).trans (graphChart h))
  intro x
  have hne : x.val ≠ 0 := by
    intro he
    have hx : g.f x.val = 1 := x.property
    rw [he, g.at_zero] at hx
    norm_num at hx
  let t := g.f x.val / ‖x.val‖
  have ht : 0 < t := div_pos (g.pos hne) (norm_pos_iff.mpr hne)
  change x.val.1 = h.f x.val.2 ↔ t * x.val.1 = h.f (t • x.val.2)
  rw [h.mul _ ht.le]
  exact ⟨congrArg (fun z => t * z), mul_left_cancel₀ ht.ne'⟩

private theorem latitudeSurface (g : Gauge X) (h : Height) :
    IsSurface 2 (levelHeight g h) :=
  ⟨by decide, ⟨(levelHeightChart g h).trans (sphereEquiv complexCoords)⟩⟩

private theorem pieces_one {m : ℕ} {s : Set X} (hs : IsSurface m s) :
    IsFiniteUnionOfSurfaces m s := by
  classical
  refine ⟨{s}, ?_, ?_⟩
  · simpa using hs
  · ext x
    simp

private theorem pieces_two {m : ℕ} {s t : Set X} (hs : IsSurface m s) (ht : IsSurface m t) :
    IsFiniteUnionOfSurfaces m (s ∪ t) := by
  classical
  refine ⟨{s,t}, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact hs
    · exact (Finset.mem_singleton.mp h) ▸ ht
  · ext x
    simp [Finset.mem_insert]

private theorem surface_ab : IsFiniteUnionOfSurfaces 2 (gaugeA.radialSurface ∩ gaugeB.radialSurface) := by
  have hEq : gaugeA.radialSurface ∩ gaugeB.radialSurface =
      levelHeight gaugeB upperHeight ∪ levelHeight gaugeB upperHeight.neg := by
    ext x
    change (gaugeA.f x = 1 ∧ gaugeB.f x = 1) ↔
      ((gaugeB.f x = 1 ∧ x.1 = upperHeight.f x.2) ∨ (gaugeB.f x = 1 ∧ x.1 = -upperHeight.f x.2))
    constructor
    · rintro ⟨hA,hB⟩
      have h := (ab_eq x).mp (hA.trans hB.symm)
      by_cases hx : 0 ≤ x.1
      · left
        exact ⟨hB, by simpa [abs_of_nonneg hx] using h⟩
      · right
        rw [abs_of_neg (lt_of_not_ge hx)] at h
        exact ⟨hB, by linarith⟩
    · rintro (⟨hB,hx⟩ | ⟨hB,hx⟩) <;> refine ⟨((ab_eq x).mpr ?_).trans hB, hB⟩
      · rw [hx, abs_of_nonneg (show 0 ≤ upperHeight.f x.2 by change 0 ≤ ‖x.2‖ / 2; positivity)]
      · rw [hx, abs_neg, abs_of_nonneg (show 0 ≤ upperHeight.f x.2 by change 0 ≤ ‖x.2‖ / 2; positivity)]
  rw [hEq]
  exact pieces_two (latitudeSurface _ _) (latitudeSurface _ _)

private theorem surface_ac : IsFiniteUnionOfSurfaces 2 (gaugeA.radialSurface ∩ gaugeC.radialSurface) := by
  have hEq : gaugeA.radialSurface ∩ gaugeC.radialSurface = levelHeight gaugeA crossHeight := by
    ext x
    change gaugeA.f x = 1 ∧ gaugeC.f x = 1 ↔ gaugeA.f x = 1 ∧ x.1 = crossHeight.f x.2
    exact ⟨fun ⟨hA,hC⟩ => ⟨hA, (ac_eq x).mp (hA.trans hC.symm)⟩,
      fun ⟨hA,he⟩ => ⟨hA, ((ac_eq x).mpr he).symm.trans hA⟩⟩
  rw [hEq]
  exact pieces_one (latitudeSurface _ _)

private theorem surface_bc : IsFiniteUnionOfSurfaces 2 (gaugeB.radialSurface ∩ gaugeC.radialSurface) := by
  have hEq : gaugeB.radialSurface ∩ gaugeC.radialSurface = levelHeight gaugeB midHeight := by
    ext x
    change gaugeB.f x = 1 ∧ gaugeC.f x = 1 ↔ gaugeB.f x = 1 ∧ x.1 = midHeight.f x.2
    exact ⟨fun ⟨hB,hC⟩ => ⟨hB, (bc_eq x).mp (hB.trans hC.symm)⟩,
      fun ⟨hB,he⟩ => ⟨hB, ((bc_eq x).mpr he).symm.trans hB⟩⟩
  rw [hEq]
  exact pieces_one (latitudeSurface _ _)

end Intersections

section TripleIntersection

private def pointAlong (r : ℝ) : X := (r / 8, ((r / 4 : ℝ) : ℂ))

private def twoPoints : Set X := {pointAlong (-1), pointAlong 1}

private theorem realSphere_mem (r : ℝ) :
    r ∈ sphere (0 : ℝ) 1 ↔ r = -1 ∨ r = 1 := by
  rw [Real.sphere_eq_pair 0 (by norm_num : (0 : ℝ) ≤ 1)]
  simp

private def pointsChart : ↥twoPoints ≃ₜ UnitSphere ℝ where
  toFun x := ⟨8 * x.val.1, by
    apply (realSphere_mem _).mpr
    rcases (show x.val = pointAlong (-1) ∨ x.val = pointAlong 1 by simpa [twoPoints] using x.property) with h | h
    · left
      norm_num [h, pointAlong]
    · right
      norm_num [h, pointAlong]⟩
  invFun r := ⟨pointAlong r, by
    rcases (realSphere_mem _).mp r.property with h | h <;> simp [twoPoints, h]⟩
  left_inv x := by
    apply Subtype.ext
    change pointAlong (8 * x.val.1) = x.val
    rcases (show x.val = pointAlong (-1) ∨ x.val = pointAlong 1 by simpa [twoPoints] using x.property) with h | h
    · rw [h]
      norm_num [pointAlong]
    · rw [h]
      norm_num [pointAlong]
  right_inv r := by
    apply Subtype.ext
    change 8 * ((r : ℝ) / 8) = (r : ℝ)
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold pointAlong; fun_prop

private theorem surface_abc :
    IsFiniteUnionOfSurfaces 1
      (gaugeA.radialSurface ∩ (gaugeB.radialSurface ∩ gaugeC.radialSurface)) := by
  have hEq : gaugeA.radialSurface ∩ (gaugeB.radialSurface ∩ gaugeC.radialSurface) = twoPoints := by
    ext x
    change (gaugeA.f x = 1 ∧ gaugeB.f x = 1 ∧ gaugeC.f x = 1) ↔ x ∈ twoPoints
    constructor
    · rintro ⟨hA,hB,hC⟩
      have hz : x.1 = x.2.re / 2 := (bc_eq x).mp (hB.trans hC.symm)
      have ha : |x.1| = ‖x.2‖ / 2 := (ab_eq x).mp (hA.trans hB.symm)
      have hr : ‖x.2‖ = 1 / 4 := by
        change 4 * ‖x‖ = 1 at hB
        rw [Prod.norm_def, Real.norm_eq_abs, ha, max_eq_right (by linarith [norm_nonneg x.2])] at hB
        linarith
      have hRe : |x.2.re| = ‖x.2‖ := by
        rw [hz, abs_div, show |(2 : ℝ)| = 2 by norm_num] at ha
        linarith
      have hi := complex_im_zero_of_re x.2 hRe
      rw [hr] at hRe
      have hrw : x.2.re = -(1 / 4) ∨ x.2.re = 1 / 4 := by
        by_cases h : 0 ≤ x.2.re
        · exact Or.inr (by simpa only [abs_of_nonneg h] using hRe)
        · exact Or.inl (by rw [abs_of_neg (lt_of_not_ge h)] at hRe; linarith)
      simp only [twoPoints, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hrw with h | h
      · left
        exact Prod.ext (by change x.1 = -1 / 8; linarith)
          (Complex.ext (by simp only [pointAlong, Complex.ofReal_re]; linarith)
            (by simpa [pointAlong] using hi))
      · right
        exact Prod.ext (by change x.1 = 1 / 8; linarith)
          (Complex.ext (by simp only [pointAlong, Complex.ofReal_re]; linarith)
            (by simpa [pointAlong] using hi))
    · simp only [twoPoints, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl) <;>
        norm_num [pointAlong, gaugeA, gaugeB, gaugeC, upperHeight, midHeight, Prod.norm_def, Real.norm_eq_abs, max_def]
  rw [hEq]
  exact pieces_one ⟨by decide, ⟨pointsChart.trans (sphereEquiv realCoords)⟩⟩

end TripleIntersection

section Final

private def gauges (i : Fin 3) : Gauge X :=
  if i = 0 then gaugeA else if i = 1 then gaugeB else gaugeC

private theorem gauge_zero : gauges 0 = gaugeA := rfl
private theorem gauge_one : gauges 1 = gaugeB := rfl
private theorem gauge_two : gauges 2 = gaugeC := rfl

private def surfaces (i : Fin 3) : Set X := (gauges i).radialSurface
private def sides (i : Fin 3) (b : Bool) : Set X := (gauges i).side b

private theorem diagram_ambient : IsAmbient 3 X :=
  Or.inl ⟨ambientCoords.toHomeomorph⟩

private theorem diagram_sides (i : Fin 3) :
    IsSurface 3 (surfaces i) ∧ TwoSides (surfaces i) (sides i false) (sides i true) :=
  ⟨gaugeSurface _, (gauges i).twoSides ambientRank⟩

private theorem inter_pair {Y : Type*} (f : Fin 3 → Set Y) (i j : Fin 3) :
    (⋂ k ∈ ({i,j} : Finset (Fin 3)), f k) = f i ∩ f j := by
  ext x
  simp [Finset.mem_insert]

private theorem inter_three {Y : Type*} (f : Fin 3 → Set Y) :
    (⋂ i ∈ (Finset.univ : Finset (Fin 3)), f i) = f 0 ∩ (f 1 ∩ f 2) := by
  ext x
  simp only [Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_inter_iff]
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0,h1,h2⟩ i
    fin_cases i <;> assumption

private theorem selected_intersections (s : Finset (Fin 3)) (hs : 2 ≤ s.card) :
    IsFiniteUnionOfSurfaces (3 + 1 - s.card) (⋂ i ∈ s, surfaces i) := by
  have en : ∀ t : Finset (Fin 3), 2 ≤ t.card →
      t = {0,1} ∨ t = {0,2} ∨ t = {1,2} ∨ t = Finset.univ := by decide
  rcases en s hs with rfl | rfl | rfl | rfl
  · rw [inter_pair, show 3 + 1 - ({0,1} : Finset (Fin 3)).card = 2 by decide]
    exact surface_ab
  · rw [inter_pair, show 3 + 1 - ({0,2} : Finset (Fin 3)).card = 2 by decide]
    exact surface_ac
  · rw [inter_pair, show 3 + 1 - ({1,2} : Finset (Fin 3)).card = 2 by decide]
    exact surface_bc
  · rw [inter_three, show 3 + 1 - (Finset.univ : Finset (Fin 3)).card = 1 by decide]
    exact surface_abc

private theorem all_regions : HasVennRegions 3 sides Finset.univ := by
  intro signs
  rw [inter_three]
  exact regions (signs 0) (signs 1) (signs 2)

private theorem bad_pair : ¬ IsConnected (sides 0 false ∩ sides 1 true) := by
  intro hc
  let U : Set X := {x | x.1 < 0}
  let V : Set X := {x | 0 < x.1}
  have cover : sides 0 false ∩ sides 1 true ⊆ U ∪ V := by
    intro x hx
    change gaugeA.f x < 1 ∧ 1 < gaugeB.f x at hx
    have h := (ab_lt x).mp (hx.1.trans hx.2)
    have ha : (0 : ℝ) ≤ upperHeight.f x.2 := by change 0 ≤ ‖x.2‖ / 2; positivity
    change x.1 < 0 ∨ 0 < x.1
    by_contra! he
    have heq := le_antisymm he.2 he.1
    rw [heq, abs_zero] at h
    exact (not_lt_of_ge ha) h
  have left_witness : ((sides 0 false ∩ sides 1 true) ∩ U).Nonempty := by
    refine ⟨(-2/7,0), ?_⟩
    change (gaugeA.f (-2/7, 0) < 1 ∧ 1 < gaugeB.f (-2/7, 0)) ∧ (-2/7 : ℝ) < 0
    norm_num [gaugeA, gaugeB, upperHeight, Prod.norm_def, Real.norm_eq_abs, max_def]
  have right_witness : ((sides 0 false ∩ sides 1 true) ∩ V).Nonempty := by
    refine ⟨(2/7,0), ?_⟩
    change (gaugeA.f (2/7, 0) < 1 ∧ 1 < gaugeB.f (2/7, 0)) ∧ 0 < (2/7 : ℝ)
    norm_num [gaugeA, gaugeB, upperHeight, Prod.norm_def, Real.norm_eq_abs, max_def]
  obtain ⟨x, _, hxU, hxV⟩ := hc.2 U V (isOpen_lt continuous_fst continuous_const)
    (isOpen_lt continuous_const continuous_fst) cover left_witness right_witness
  exact lt_asymm (show x.1 < 0 from hxU) (show 0 < x.1 from hxV)

private theorem preimage_intersections {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (s : Finset (Fin 3)) (f : Fin 3 → Set X) :
    (⋂ i ∈ s, e ⁻¹' f i) = e ⁻¹' (⋂ i ∈ s, f i) := by
  ext y
  simp [Set.mem_iInter]

private theorem preimage_pieces {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X)
    {m : ℕ} {s : Set X} (hs : IsFiniteUnionOfSurfaces m s) :
    IsFiniteUnionOfSurfaces m (e ⁻¹' s) := by
  classical
  obtain ⟨ps, hp, rfl⟩ := hs
  refine ⟨ps.image (Set.preimage e), ?_, ?_⟩
  · intro p h
    rcases Finset.mem_image.mp h with ⟨q,hq,rfl⟩
    exact preimageSurface e (hp q hq)
  · ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨p,hp,hy⟩
      exact ⟨e ⁻¹' p, ⟨p,hp,rfl⟩, hy⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,hy⟩
      exact ⟨p,hp,hy⟩

private theorem preimage_region_shape {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X)
    {m : ℕ} {r : Set X} (h : IsRegionShape m r) : IsRegionShape m (e ⁻¹' r) := by
  rcases h with ⟨u,hu,⟨j⟩⟩ | ⟨u,hu,⟨j⟩⟩
  · exact Or.inl ⟨u,hu,⟨(preimageChart e r).trans j⟩⟩
  · exact Or.inr ⟨u,hu,⟨(preimageChart e r).trans j⟩⟩

universe v

private theorem liftedDisproof : ¬ (type_of% @OMA.S_arxiv_2206_03323.main.{v}) := by
  intro h
  let Y := ULift.{v} X
  let _ : TopologicalSpace Y := TopologicalSpace.induced ULift.down inferInstance
  let e : Y ≃ₜ X := {
    toEquiv := Equiv.ulift
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }
  let liftedSurfaces : Fin 3 → Set Y := fun i => e ⁻¹' surfaces i
  let liftedSides : Fin 3 → Bool → Set Y := fun i b => e ⁻¹' sides i b
  have hAmbient : IsAmbient 3 Y := Or.inl ⟨e.trans ambientCoords.toHomeomorph⟩
  have hSides (i : Fin 3) :
      IsSurface 3 (liftedSurfaces i) ∧ TwoSides (liftedSurfaces i) (liftedSides i false) (liftedSides i true) :=
    ⟨preimageSurface e (diagram_sides i).1, preimageSides e (diagram_sides i).2⟩
  have hInter (s : Finset (Fin 3)) (hs : 2 ≤ s.card) :
      IsFiniteUnionOfSurfaces (3 + 1 - s.card) (⋂ i ∈ s, liftedSurfaces i) := by
    change IsFiniteUnionOfSurfaces _ (⋂ i ∈ s, e ⁻¹' surfaces i)
    rw [preimage_intersections]
    exact preimage_pieces e (selected_intersections s hs)
  have hAll : HasVennRegions 3 liftedSides Finset.univ := by
    intro signs
    change IsConnected (⋂ i ∈ (Finset.univ : Finset (Fin 3)), e ⁻¹' sides i (signs i)) ∧
      IsRegionShape 3 (⋂ i ∈ (Finset.univ : Finset (Fin 3)), e ⁻¹' sides i (signs i))
    simp only [preimage_intersections]
    exact ⟨e.isConnected_preimage.mpr (all_regions signs).1, preimage_region_shape e (all_regions signs).2⟩
  have hSome := h 3 3 Y liftedSurfaces liftedSides (by decide) (by decide) (by decide)
    hAmbient hSides hInter hAll {0,1} (by simp)
  let signs : Fin 3 → Bool := fun i => decide (i = 1)
  have hConn : IsConnected (⋂ i ∈ ({0,1} : Finset (Fin 3)), e ⁻¹' sides i (signs i)) := (hSome signs).1
  rw [preimage_intersections, e.isConnected_preimage, inter_pair] at hConn
  exact bad_pair hConn

end Final

end

end VennCounterexample

open VennCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_03323.main) :=
  liftedDisproof
