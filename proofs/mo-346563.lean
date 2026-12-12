import OMAStatements.S_mo_346563

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace KissingArc


private theorem arc_upper {f : ℝ → ℂ} {x y C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, dist (f u) (f v) ≤ C * dist u v) :
    (Measure.hausdorffMeasure 1) (f '' Icc x y) ≤ ENNReal.ofReal (C * (y-x)) := by
  let K : ℝ≥0 := ⟨C,hC⟩
  have hl : LipschitzOnWith K f (Icc x y) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv => h u hu v hv
  have hh := hl.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1)
  rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc,
    ← ENNReal.ofReal_coe_nnreal] at hh
  change (Measure.hausdorffMeasure 1) (f '' Icc x y) ≤ ENNReal.ofReal C * ENNReal.ofReal (y-x) at hh
  rwa [← ENNReal.ofReal_mul hC] at hh

private theorem arc_lower {f : ℝ → ℂ} {x y C : ℝ} (hC : 0 < C) (hxy : x ≤ y)
    (h : ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, C * dist u v ≤ dist (f u) (f v)) :
    ENNReal.ofReal (C * (y-x)) ≤ (Measure.hausdorffMeasure 1) (f '' Icc x y) := by
  let K : ℝ≥0 := ⟨C⁻¹, inv_nonneg.mpr hC.le⟩
  let g : Icc x y → ℂ := fun u => f u
  have hl : AntilipschitzWith K g := AntilipschitzWith.of_le_mul_dist fun u v => by
    change dist (u:ℝ) (v:ℝ) ≤ C⁻¹ * dist (f u) (f v)
    rw [inv_mul_eq_div, le_div_iff₀ hC, mul_comm]
    exact h u u.2 v v.2
  have hval : (Subtype.val : Icc x y → ℝ) '' univ = Icc x y := by ext; simp
  have himage : g '' univ = f '' Icc x y := calc
    g '' univ = f '' ((Subtype.val : Icc x y → ℝ) '' univ) := (image_image _ _ _).symm
    _ = f '' Icc x y := congrArg (fun s => f '' s) hval
  have hmeasure : (Measure.hausdorffMeasure 1) (univ : Set (Icc x y)) = ENNReal.ofReal (y-x) := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ) ≤ 1)),
      hval, hausdorffMeasure_real, Real.volume_Icc]
  have hb := hl.le_hausdorffMeasure_image (by norm_num : (0:ℝ) ≤ 1) univ
  rw [hmeasure, himage, ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal] at hb
  change ENNReal.ofReal (y-x) ≤ ENNReal.ofReal C⁻¹ * (Measure.hausdorffMeasure 1) (f '' Icc x y) at hb
  have hm : ENNReal.ofReal C * ENNReal.ofReal (y-x) ≤
      ENNReal.ofReal C * (ENNReal.ofReal C⁻¹ * (Measure.hausdorffMeasure 1) (f '' Icc x y)) := by gcongr
  have hh : ENNReal.ofReal C * ENNReal.ofReal C⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hC.le, mul_inv_cancel₀ hC.ne', ENNReal.ofReal_one]
  rw [← mul_assoc, hh, one_mul, ← ENNReal.ofReal_mul hC.le] at hm
  exact hm

set_option maxHeartbeats 700000 in
theorem length_eq_integral {f g : ℝ → ℂ} {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hLip : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist (f u) (f v) ≤ C * dist u v)
    (hinj : InjOn f (Icc a b)) :
    (Measure.hausdorffMeasure 1) (f '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖g t‖) := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  haveI : NullSingletonClass ((Measure.hausdorffMeasure 1) : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let L : ℝ → ℝ := fun x => ((Measure.hausdorffMeasure 1) (f '' Icc a x)).toReal
  have hfinite (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) : (Measure.hausdorffMeasure 1) (f '' Icc x y) ≠ ∞ := by
    have h := arc_upper hC (f := f) (x := x) (y := y) (fun u hu v hv =>
      hLip u ⟨hx.trans hu.1,hu.2.trans hy⟩ v ⟨hx.trans hv.1,hv.2.trans hy⟩)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hL (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      L y - L x = ((Measure.hausdorffMeasure 1) (f '' Icc x y)).toReal := by
    have hm : MeasurableSet (f '' Icc x y) := (isCompact_Icc.image hcont).measurableSet
    have hs : (f '' Icc a x ∩ f '' Icc x y).Subsingleton := by
      have hsub : f '' Icc a x ∩ f '' Icc x y ⊆ {f x} := by
        rintro z ⟨⟨u,hu,rfl⟩,⟨v,hv,he⟩⟩
        have hvu := hinj ⟨hx.trans hv.1,hv.2.trans hy⟩
          ⟨hu.1,hu.2.trans (hxy.trans hy)⟩ he
        have hux := le_antisymm hu.2 (hvu ▸ hv.1)
        simp [hux]
      exact subsingleton_singleton.anti hsub
    have hM : (Measure.hausdorffMeasure 1) (f '' Icc a y) = (Measure.hausdorffMeasure 1) (f '' Icc a x) + (Measure.hausdorffMeasure 1) (f '' Icc x y) := by
      rw [← Icc_union_Icc_eq_Icc hx hxy, image_union, measure_union₀ hm.nullMeasurableSet]
      exact hs.measure_zero _
    dsimp [L]
    rw [hM, ENNReal.toReal_add (hfinite a x le_rfl (hxy.trans hy)) (hfinite x y hx hy)]
    ring
  have hLipL : LipschitzOnWith (⟨C,hC⟩ : ℝ≥0) L (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    suffices ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → dist (L x) (L y) ≤ C * dist x y by
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · exact this x hx y hy hxy
      · rw [dist_comm (L x), dist_comm x]; exact this y hy x hx hyx
    intro x hx y hy hxy
    rw [dist_comm (L x), Real.dist_eq, hL x y hx.1 hxy hy.2,
      abs_of_nonneg ENNReal.toReal_nonneg, dist_comm x, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hm := arc_upper hC (f := f) (x := x) (y := y) (fun u hu v hv =>
      hLip u ⟨hx.1.trans hu.1,hu.2.trans hy.2⟩ v ⟨hx.1.trans hv.1,hv.2.trans hy.2⟩)
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC (sub_nonneg.mpr hxy))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hDL (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt L ‖g x‖ x := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (ε/2) (by positivity)
    let r := min δ (min (x-a) (b-x))
    have hr : 0 < r := lt_min hδ (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), self_mem_nhdsWithin] with y hy hyx
    have hyd : |y-x| < r := hy
    have hya : a ≤ y := by have := abs_lt.mp hyd; have := min_le_left (x-a) (b-x); dsimp [r] at *; linarith [min_le_right δ (min (x-a) (b-x))]
    have hyb : y ≤ b := by have := abs_lt.mp hyd; have := min_le_right (x-a) (b-x); dsimp [r] at *; linarith [min_le_right δ (min (x-a) (b-x))]
    let u := min x y
    let v := max x y
    have huv : u < v := min_lt_max.mpr (Ne.symm hyx)
    have hslope : slope L x y = ((Measure.hausdorffMeasure 1) (f '' Icc u v)).toReal / (v-u) := by
      rw [slope_fun_def_field]
      change (L y-L x)/(y-x) = _
      rcases le_total x y with hxy | hyx'
      · simpa only [u,v,min_eq_left hxy,max_eq_right hxy,hL x y hx.1.le hxy hyb]
      · rw [show L y - L x = -(L x - L y) by ring,
          show y-x = -(x-y) by ring, neg_div_neg_eq, hL y x hya hyx' hx.2.le,
          show u = y from min_eq_right hyx', show v = x from max_eq_left hyx']
    have hnear' (t : ℝ) (ht : t ∈ Icc u v) : ‖g t - g x‖ ≤ ε/2 := by
      apply le_of_lt
      rw [← dist_eq_norm]
      apply hnear
      have htd : |t-x| ≤ |y-x| := by
        rcases le_total x y with hxy | hyx'
        · have ht' : x ≤ t ∧ t ≤ y := by simpa [u,v,min_eq_left hxy,max_eq_right hxy] using ht
          rw [abs_of_nonneg (sub_nonneg.mpr ht'.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
          linarith [ht'.2]
        · have ht' : y ≤ t ∧ t ≤ x := by simpa [u,v,min_eq_right hyx',max_eq_left hyx'] using ht
          rw [abs_of_nonpos (sub_nonpos.mpr ht'.2), abs_of_nonpos (sub_nonpos.mpr hyx')]
          linarith [ht'.1]
      exact htd.trans_lt (hyd.trans_le (min_le_left _ _))
    have herr (p : ℝ) (hp : p ∈ Icc u v) (q : ℝ) (hq : q ∈ Icc u v) :
        ‖(f p-f q)-(p-q) • g x‖ ≤ ε/2 * dist p q := by
      have h := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun w => f w-w • g x)
        (fun t _ => ((hf t).sub ((hasDerivAt_id t).smul_const (g x))).hasDerivWithinAt)
        (fun t ht => by simpa only [one_smul] using hnear' t ht) hq hp
      have heq : (f p-p • g x)-(f q-q • g x) = (f p-f q)-(p-q) • g x := by
        rw [sub_smul]
        abel
      rwa [heq, ← dist_eq_norm p q] at h
    have hup (p : ℝ) (hp : p ∈ Icc u v) (q : ℝ) (hq : q ∈ Icc u v) :
        dist (f p) (f q) ≤ (‖g x‖+ε/2) * dist p q := by
      have h := norm_add_le ((f p-f q)-(p-q) • g x) ((p-q) • g x)
      rw [sub_add_cancel, norm_smul, ← dist_eq_norm p q] at h
      rw [dist_eq_norm (f p) (f q)]
      linarith [herr p hp q hq]
    have hlo (p : ℝ) (hp : p ∈ Icc u v) (q : ℝ) (hq : q ∈ Icc u v) :
        (‖g x‖-ε/2) * dist p q ≤ dist (f p) (f q) := by
      have h := norm_sub_le (f p-f q) ((f p-f q)-(p-q) • g x)
      rw [sub_sub_cancel, norm_smul, ← dist_eq_norm p q] at h
      rw [dist_eq_norm (f p) (f q)]
      linarith [herr p hp q hq]
    rw [hslope, Real.dist_eq, abs_lt]
    have hlen : 0 < v-u := sub_pos.mpr huv
    have hμ := hfinite u v (le_min hx.1.le hya) (max_le hx.2.le hyb)
    have upper : ((Measure.hausdorffMeasure 1) (f '' Icc u v)).toReal/(v-u) ≤ ‖g x‖+ε/2 := by
      apply (div_le_iff₀ hlen).mpr
      have hn : 0 ≤ ‖g x‖+ε/2 := by positivity
      simpa only [ENNReal.toReal_ofReal (mul_nonneg hn hlen.le)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (arc_upper hn hup)
    have lower : ‖g x‖-ε/2 ≤ ((Measure.hausdorffMeasure 1) (f '' Icc u v)).toReal/(v-u) := by
      by_cases hpos : 0 < ‖g x‖-ε/2
      · apply (le_div_iff₀ hlen).mpr
        simpa only [ENNReal.toReal_ofReal (mul_nonneg hpos.le hlen.le)] using
          ENNReal.toReal_mono hμ (arc_lower hpos huv.le hlo)
      · exact (le_of_not_gt hpos).trans (div_nonneg ENNReal.toReal_nonneg hlen.le)
    constructor <;> linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hLipL.continuousOn hDL
    (hg.norm.intervalIntegrable _ _)
  have hLa : L a = 0 := by simp [L, Icc_self]
  rw [hftc,hLa,sub_zero]
  exact (ENNReal.ofReal_toReal (hfinite a b le_rfl le_rfl)).symm


end KissingArc

namespace PackingBounds

structure Box where
  lo : ℚ
  hi : ℚ

namespace Box

def Has (B : Box) (x : ℝ) : Prop := (B.lo : ℝ) ≤ x ∧ x ≤ (B.hi : ℝ)

def point (q : ℚ) : Box := ⟨q, q⟩
def add (A B : Box) : Box := ⟨A.lo + B.lo, A.hi + B.hi⟩
def neg (A : Box) : Box := ⟨-A.hi, -A.lo⟩
def sub (A B : Box) : Box := add A (neg B)
def mul (A B : Box) : Box :=
  ⟨min (min (A.lo*B.lo) (A.lo*B.hi)) (min (A.hi*B.lo) (A.hi*B.hi)),
    max (max (A.lo*B.lo) (A.lo*B.hi)) (max (A.hi*B.lo) (A.hi*B.hi))⟩
def inv (A : Box) : Box := ⟨A.hi⁻¹, A.lo⁻¹⟩
def div (A B : Box) : Box := A.mul B.inv

private def rootGrid (q : ℚ) : ℕ := Nat.sqrt ⌊q * 1000000000000⌋₊
def sqrt (A : Box) : Box := ⟨(rootGrid A.lo : ℚ)/1000000, ((rootGrid A.hi : ℚ)+1)/1000000⟩

lemma point_has (q : ℚ) : (point q).Has q := ⟨le_rfl, le_rfl⟩

lemma add_has {A B : Box} {x y : ℝ} (hx : A.Has x) (hy : B.Has y) :
    (A.add B).Has (x+y) := by
  simpa only [Has, add, Rat.cast_add] using ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma neg_has {A : Box} {x : ℝ} (hx : A.Has x) : A.neg.Has (-x) := by
  simpa only [Has, neg, Rat.cast_neg] using ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

lemma sub_has {A B : Box} {x y : ℝ} (hx : A.Has x) (hy : B.Has y) :
    (A.sub B).Has (x-y) := by simpa only [sub, sub_eq_add_neg] using add_has hx (neg_has hy)

private lemma interval_scale {l x h : ℝ} (hl : l ≤ x) (hh : x ≤ h) (c : ℝ) :
    min (l*c) (h*c) ≤ x*c ∧ x*c ≤ max (l*c) (h*c) := by
  by_cases hc : 0 ≤ c
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hc),
      (mul_le_mul_of_nonneg_right hh hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hh (le_of_not_ge hc)),
      (mul_le_mul_of_nonpos_right hl (le_of_not_ge hc)).trans (le_max_left _ _)⟩

lemma mul_has {A B : Box} {x y : ℝ} (hx : A.Has x) (hy : B.Has y) :
    (A.mul B).Has (x*y) := by
  have hl := interval_scale hy.1 hy.2 (A.lo : ℝ)
  have hh := interval_scale hy.1 hy.2 (A.hi : ℝ)
  have hxy := interval_scale hx.1 hx.2 y
  rw [mul_comm y (A.lo : ℝ), mul_comm (B.lo : ℝ) (A.lo : ℝ),
    mul_comm (B.hi : ℝ) (A.lo : ℝ)] at hl
  rw [mul_comm y (A.hi : ℝ), mul_comm (B.lo : ℝ) (A.hi : ℝ),
    mul_comm (B.hi : ℝ) (A.hi : ℝ)] at hh
  simp only [Has, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨(min_le_min hl.1 hh.1).trans hxy.1, hxy.2.trans (max_le_max hl.2 hh.2)⟩

lemma inv_has {A : Box} {x : ℝ} (hx : A.Has x) (hp : 0 < A.lo) :
    A.inv.Has x⁻¹ := by
  have hp' : 0 < (A.lo : ℝ) := by exact_mod_cast hp
  simp only [Has, inv, Rat.cast_inv]
  exact ⟨inv_anti₀ (hp'.trans_le hx.1) hx.2, inv_anti₀ hp' hx.1⟩

lemma div_has {A B : Box} {x y : ℝ} (hx : A.Has x) (hy : B.Has y) (hp : 0 < B.lo) :
    (A.div B).Has (x/y) := by
  simpa only [div, div_eq_mul_inv] using mul_has hx (inv_has hy hp)

private theorem rootGrid_bounds (q : ℚ) (hq : 0 ≤ q) :
    ((rootGrid q : ℝ) / 1000000)^2 ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (((rootGrid q : ℝ) + 1) / 1000000)^2 := by
  let n : ℕ := ⌊q * 1000000000000⌋₊
  have hf : (n : ℚ) ≤ q * 1000000000000 := Nat.floor_le (by positivity)
  have hf' : q * 1000000000000 < (n : ℚ) + 1 := Nat.lt_floor_add_one _
  have h₁ : (rootGrid q)^2 ≤ n := Nat.sqrt_le' n
  have h₂ : n+1 ≤ (rootGrid q + 1)^2 := Nat.lt_succ_sqrt' n
  have hfr : (n : ℝ) ≤ (q : ℝ) * 1000000000000 := by exact_mod_cast hf
  have hfr' : (q : ℝ) * 1000000000000 < (n : ℝ) + 1 := by exact_mod_cast hf'
  have h₁r : (rootGrid q : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast h₁
  have h₂r : (n : ℝ)+1 ≤ ((rootGrid q : ℝ)+1)^2 := by exact_mod_cast h₂
  constructor <;> nlinarith

lemma sqrt_has {A : Box} {x : ℝ} (hx : A.Has x) (hp : 0 ≤ A.lo) :
    A.sqrt.Has (Real.sqrt x) := by
  have hp' : 0 ≤ (A.lo : ℝ) := by exact_mod_cast hp
  have hx' : 0 ≤ x := hp'.trans hx.1
  have hh : 0 ≤ A.hi := by exact_mod_cast (hx'.trans hx.2)
  simp only [Has, sqrt, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
  constructor
  · rw [Real.le_sqrt (by positivity) hx']
    exact (rootGrid_bounds A.lo hp).1.trans hx.1
  · rw [Real.sqrt_le_left (by positivity)]
    exact hx.2.trans (rootGrid_bounds A.hi hh).2

end Box

inductive Expr where
  | var
  | const (q : ℚ)
  | add (e f : Expr)
  | sub (e f : Expr)
  | mul (e f : Expr)
  | div (e f : Expr)
  | sqrt (e : Expr)

namespace Expr

noncomputable def eval (a : ℝ) : Expr → ℝ
  | .var => a
  | .const q => q
  | .add e f => e.eval a + f.eval a
  | .sub e f => e.eval a - f.eval a
  | .mul e f => e.eval a * f.eval a
  | .div e f => e.eval a / f.eval a
  | .sqrt e => Real.sqrt (e.eval a)

def enclose (A : Box) : Expr → Option Box
  | .var => some A
  | .const q => some (Box.point q)
  | .add e f => do return (← e.enclose A).add (← f.enclose A)
  | .sub e f => do return (← e.enclose A).sub (← f.enclose A)
  | .mul e f => do return (← e.enclose A).mul (← f.enclose A)
  | .div e f => do
    let E ← e.enclose A
    let F ← f.enclose A
    if 0 < F.lo then some (E.div F) else none
  | .sqrt e => do
    let E ← e.enclose A
    if 0 ≤ E.lo then some E.sqrt else none

theorem eval_mem {A B : Box} {a : ℝ} (ha : A.Has a) (e : Expr)
    (h : e.enclose A = some B) : B.Has (e.eval a) := by
  induction e generalizing B with
  | var =>
    simp only [enclose, Option.some.injEq] at h
    subst B
    exact ha
  | const q =>
    simp only [enclose, Option.some.injEq] at h
    subst B
    exact Box.point_has q
  | add e f he hf =>
    cases hE : e.enclose A with
    | none => simp [enclose, hE] at h
    | some E =>
      cases hF : f.enclose A with
      | none => simp [enclose, hE, hF] at h
      | some F => simp [enclose, hE, hF] at h; subst B; exact Box.add_has (he hE) (hf hF)
  | sub e f he hf =>
    cases hE : e.enclose A with
    | none => simp [enclose, hE] at h
    | some E =>
      cases hF : f.enclose A with
      | none => simp [enclose, hE, hF] at h
      | some F => simp [enclose, hE, hF] at h; subst B; exact Box.sub_has (he hE) (hf hF)
  | mul e f he hf =>
    cases hE : e.enclose A with
    | none => simp [enclose, hE] at h
    | some E =>
      cases hF : f.enclose A with
      | none => simp [enclose, hE, hF] at h
      | some F => simp [enclose, hE, hF] at h; subst B; exact Box.mul_has (he hE) (hf hF)
  | div e f he hf =>
    cases hE : e.enclose A with
    | none => simp [enclose, hE] at h
    | some E =>
      cases hF : f.enclose A with
      | none => simp [enclose, hE, hF] at h
      | some F =>
        by_cases hp : 0 < F.lo
        · simp [enclose, hE, hF, hp] at h; subst B; exact Box.div_has (he hE) (hf hF) hp
        · simp [enclose, hE, hF, hp] at h
  | sqrt e he =>
    cases hE : e.enclose A with
    | none => simp [enclose, hE] at h
    | some E =>
      by_cases hp : 0 ≤ E.lo
      · simp [enclose, hE, hp] at h; subst B; exact Box.sqrt_has (he hE) hp
      · simp [enclose, hE, hp] at h

def positive (e : Expr) (A : Box) : Bool :=
  match e.enclose A with
  | some B => decide (0 < B.lo)
  | none => false

theorem eval_pos {A : Box} {a : ℝ} (ha : A.Has a) (e : Expr)
    (h : e.positive A = true) : 0 < e.eval a := by
  cases hB : e.enclose A with
  | none => simp [positive, hB] at h
  | some B =>
    simp [positive, hB] at h
    exact (show 0 < (B.lo : ℝ) by exact_mod_cast h).trans_le (eval_mem ha e hB).1

end Expr

end PackingBounds

namespace KissingAudit

private theorem norms_close_of_angle (z w : ℂ) (hz : 2 ≤ ‖z‖)
    (hw : 2 ≤ ‖w‖) (hz' : ‖z‖ ≤ 11 / 5) (hw' : ‖w‖ ≤ 11 / 5)
    (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 2 * Real.pi / 7)
    (hc : Real.cos (z.arg - w.arg) = Real.cos d) : ‖z - w‖ < 2 := by
  have lhs : ‖z - w‖ ^ 2 =
      (‖z‖ - ‖w‖) ^ 2 + 2 * ‖z‖ * ‖w‖ * (1 - Real.cos d) := by
    rw [← hc, Real.cos_sub]
    calc
      ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z.re * w.re + z.im * w.im) := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      _ = _ := by
        rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_cos_arg w,
          ← Complex.norm_mul_sin_arg z, ← Complex.norm_mul_sin_arg w]
        ring
  have hd₉ : d ≤ 9 / 10 := by linarith [Real.pi_lt_d2]
  have hd_sq : d ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ hd hd₉ 2
  have hgap : (‖z‖ - ‖w‖) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
    rw [← sq_abs (‖z‖ - ‖w‖)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : ‖z‖ * ‖w‖ ≤ (11 / 5 : ℝ) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hz' hw' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 11 / 5)
  have hcos : 1 - Real.cos d ≤ (9 / 10 : ℝ) ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := d)]
  have hm := mul_le_mul hprod hcos (sub_nonneg.mpr (Real.cos_le_one d))
    (sq_nonneg (11 / 5 : ℝ))
  nlinarith [norm_nonneg (z - w)]

theorem seven_centers (v : Fin 7 → ℂ) (hv : ∀ i, 2 ≤ ‖v i‖)
    (hv' : ∀ i, ‖v i‖ ≤ 11 / 5) : ∃ i j, i ≠ j ∧ ‖v i - v j‖ < 2 := by
  let a : Fin 7 → ℝ := fun i => (v i).arg
  let e := Tuple.sort a
  let b : Fin 7 → ℝ := a ∘ e
  have hb : Monotone b := Tuple.monotone_sort a
  let c : ℝ := 2 * Real.pi / 7
  have near (i j : Fin 7) (hij : i < j) (h : b j - b i ≤ c) :
      ∃ p q, p ≠ q ∧ ‖v p - v q‖ < 2 := by
    refine ⟨e j, e i, fun heq => (ne_of_gt hij) (e.injective heq), ?_⟩
    exact norms_close_of_angle _ _ (hv _) (hv _) (hv' _) (hv' _)
      (b j - b i) (sub_nonneg.mpr (hb hij.le)) h rfl
  by_cases h01 : b 1 - b 0 ≤ c
  · exact near 0 1 (by decide) h01
  by_cases h12 : b 2 - b 1 ≤ c
  · exact near 1 2 (by decide) h12
  by_cases h23 : b 3 - b 2 ≤ c
  · exact near 2 3 (by decide) h23
  by_cases h34 : b 4 - b 3 ≤ c
  · exact near 3 4 (by decide) h34
  by_cases h45 : b 5 - b 4 ≤ c
  · exact near 4 5 (by decide) h45
  by_cases h56 : b 6 - b 5 ≤ c
  · exact near 5 6 (by decide) h56
  have hwrap : b 0 - b 6 + 2 * Real.pi ≤ c := by
    dsimp only [c] at *
    push Not at h01 h12 h23 h34 h45 h56
    linarith
  have hnonneg : 0 ≤ b 0 - b 6 + 2 * Real.pi := by
    have h1 : -Real.pi < b 0 := Complex.neg_pi_lt_arg _
    have h2 : b 6 ≤ Real.pi := Complex.arg_le_pi _
    linarith
  refine ⟨e 0, e 6, fun heq => (by decide : (0 : Fin 7) ≠ 6) (e.injective heq), ?_⟩
  exact norms_close_of_angle _ _ (hv _) (hv _) (hv' _) (hv' _)
    (b 0 - b 6 + 2 * Real.pi) hnonneg hwrap (Real.cos_add_two_pi _).symm

open OMA.S_mo_346563 (copy Kisses)

private theorem ball_in_copy {C : Set ℂ} (hi : Metric.ball 0 1 ⊆ C)
    (u v : ℂ) (hu : ‖u‖ = 1) : Metric.ball v 1 ⊆ copy C u v := by
  intro p hp
  rw [Metric.mem_ball, dist_eq_norm] at hp
  let q := (starRingEnd ℂ) u * (p - v)
  have hq : q ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa only [q, Complex.norm_mul, Complex.norm_conj, hu, one_mul] using hp
  have hu' : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hu]
    norm_num
  refine ⟨q, hi hq, ?_⟩
  change u * q + v = p
  rw [show u * q = (u * (starRingEnd ℂ) u) * (p - v) by simp only [q, mul_assoc],
    hu', one_mul, sub_add_cancel]

private theorem separation_of_balls {z w : ℂ}
    (h : Disjoint (Metric.ball z 1) (Metric.ball w 1)) : 2 ≤ ‖z - w‖ := by
  by_contra! hn
  let p : ℂ := (z + w) / 2
  have h₁ : p ∈ Metric.ball z 1 := by
    rw [Metric.mem_ball, dist_eq_norm, show p - z = (w - z) / 2 by dsimp [p]; ring]
    simpa only [norm_div, norm_sub_rev w z, Complex.norm_ofNat, div_lt_iff₀ (by norm_num : (0:ℝ)<2),
      one_mul] using hn
  have h₂ : p ∈ Metric.ball w 1 := by
    rw [Metric.mem_ball, dist_eq_norm, show p - w = (z - w) / 2 by dsimp [p]; ring]
    simpa only [norm_div, Complex.norm_ofNat, div_lt_iff₀ (by norm_num : (0:ℝ)<2),
      one_mul] using hn
  exact (Set.disjoint_left.mp h h₁) h₂

theorem no_seven_kisses {C : Set ℂ} (hin : Metric.ball 0 1 ⊆ C)
    (hout : C ⊆ Metric.closedBall 0 (11 / 10)) : ¬ Kisses C 7 := by
  rintro ⟨u, v, hu, ht, h0, hpair⟩
  have ho : Metric.ball 0 1 ⊆ interior C := by
    rw [← Metric.isOpen_ball.interior_eq]
    exact interior_mono hin
  have hb (i : Fin 7) : Metric.ball (v i) 1 ⊆ interior (copy C (u i) (v i)) := by
    rw [← Metric.isOpen_ball.interior_eq]
    exact interior_mono (ball_in_copy hin _ _ (hu i))
  have hl (i : Fin 7) : 2 ≤ ‖v i‖ := by
    simpa only [sub_zero] using separation_of_balls ((h0 i).mono (hb i) ho)
  have hr (i : Fin 7) : ‖v i‖ ≤ 11 / 5 := by
    obtain ⟨p, ⟨z, hz, rfl⟩, hp⟩ := ht i
    have hz' : ‖z‖ ≤ 11 / 10 := by simpa [Metric.mem_closedBall] using hout hz
    have hp' : ‖u i * z + v i‖ ≤ 11 / 10 := by simpa [Metric.mem_closedBall] using hout hp
    have hn := norm_sub_le (u i * z + v i) (u i * z)
    rw [add_sub_cancel_left, Complex.norm_mul, hu i, one_mul] at hn
    linarith
  obtain ⟨i, j, hij, hd⟩ := seven_centers v hl hr
  exact (not_lt_of_ge (separation_of_balls ((hpair hij).mono (hb i) (hb j)))) hd

private def octagon : Set ℂ :=
  {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ |z.re| + |z.im| ≤ Real.sqrt 2}

theorem octagon_ball_subset : Metric.ball (0 : ℂ) 1 ⊆ octagon := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  have hn := norm_nonneg z
  have hx := abs_nonneg z.re
  have hy := abs_nonneg z.im
  have hxs := sq_abs z.re
  have hys := sq_abs z.im
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs₀ := Real.sqrt_nonneg 2
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith
  change |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ |z.re| + |z.im| ≤ Real.sqrt 2
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hadd : (|z.re| + |z.im|) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (|z.re| - |z.im|)]
  nlinarith

theorem octagon_subset_ball : octagon ⊆ Metric.closedBall (0 : ℂ) (11 / 10) := by
  intro z hz
  rcases hz with ⟨hx, hy, hs⟩
  have hx0 := abs_nonneg z.re
  have hy0 := abs_nonneg z.im
  have hnorm := Complex.sq_norm z
  simp only [Complex.normSq_apply, ← pow_two, ← sq_abs z.re, ← sq_abs z.im] at hnorm
  have hn : ‖z‖ ^ 2 ≤ 1 + (Real.sqrt 2 - 1)^2 := by
    by_cases h : |z.re| + |z.im| ≤ 1
    · have hsum : (|z.re| + |z.im|) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (add_nonneg hx0 hy0) h 2
      nlinarith [mul_nonneg hx0 hy0, sq_nonneg (Real.sqrt 2 - 1)]
    · have hd : (|z.re| + |z.im| - 1)^2 ≤ (Real.sqrt 2 - 1)^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hs' : Real.sqrt 2 ≤ 10 / 7 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs'' : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hd' : (Real.sqrt 2 - 1)^2 ≤ (3/7 : ℝ)^2 := by
    apply pow_le_pow_left₀ <;> linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg z]

theorem no_seven_octagon : ¬ Kisses octagon 7 :=
  no_seven_kisses octagon_ball_subset octagon_subset_ball

private def ellipse (a : ℝ) : Set ℂ :=
  {z | (z.re / a)^2 + z.im^2 ≤ 1}

private def proj (w z : ℂ) : ℝ := w.re * z.re + w.im * z.im

private noncomputable def support (a : ℝ) (w : ℂ) : ℝ :=
  Real.sqrt ((a * w.re)^2 + w.im^2)

private noncomputable def touchingPoint (a : ℝ) (w : ℂ) : ℂ :=
  ⟨a^2 * w.re / support a w, w.im / support a w⟩

theorem ellipse_proj_le {a : ℝ} (ha : 0 < a) (w : ℂ) {z : ℂ} (hz : z ∈ ellipse a) :
    proj w z ≤ support a w := by
  set x := z.re / a with hx
  set y := z.im with hy
  set A := a * w.re with hA
  set B := w.im with hB
  have hz' : x^2 + y^2 ≤ 1 := hz
  have hp : proj w z = A * x + B * y := by
    simp only [proj, hA, hx, hy, hB]
    field_simp
  have hs : (support a w)^2 = A^2 + B^2 := by
    exact Real.sq_sqrt (by positivity)
  have hc : (A * x + B * y)^2 ≤ (A^2 + B^2) * (x^2 + y^2) := by
    nlinarith [sq_nonneg (A * y - B * x)]
  have hm : (A^2 + B^2) * (x^2 + y^2) ≤ A^2 + B^2 := by
    simpa using mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ A^2 + B^2)
  have hn : 0 ≤ support a w := Real.sqrt_nonneg _
  rw [hp]
  nlinarith

theorem ellipse_support_attained {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w ≠ 0) :
    touchingPoint a w ∈ ellipse a ∧ proj w (touchingPoint a w) = support a w := by
  have hrad : 0 < (a * w.re)^2 + w.im^2 := by
    by_contra! h
    have hr : a * w.re = 0 := by nlinarith [sq_nonneg w.im]
    have hi : w.im = 0 := by nlinarith [sq_nonneg (a * w.re)]
    exact hw (Complex.ext (by simpa [ha.ne'] using hr) (by simpa using hi))
  have hs : 0 < support a w := Real.sqrt_pos.mpr hrad
  have hsq : (support a w)^2 = (a * w.re)^2 + w.im^2 := Real.sq_sqrt hrad.le
  constructor
  · change ((a^2 * w.re / support a w) / a)^2 + (w.im / support a w)^2 ≤ 1
    have he : (a^2 * w.re / support a w) / a = (a * w.re) / support a w := by
      field_simp
    rw [he, div_pow, div_pow, ← add_div, ← hsq, div_self (by positivity)]
  · change w.re * (a^2 * w.re / support a w) + w.im * (w.im / support a w) = _
    field_simp
    nlinarith

theorem square_root_identity {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    Real.sqrt x = Real.sqrt m + (x - m) / (2 * Real.sqrt m) -
      (x - m)^2 / (2 * Real.sqrt m * (Real.sqrt x + Real.sqrt m)^2) := by
  have hy := Real.sq_sqrt hx
  have hz := Real.sq_sqrt hm.le
  have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hq : 0 < Real.sqrt x + Real.sqrt m := by positivity
  have hr : x - m = (Real.sqrt x - Real.sqrt m) * (Real.sqrt x + Real.sqrt m) := by
    nlinarith
  rw [hr]
  field_simp
  ring

theorem octagon_is_region : IsCompact octagon ∧ Convex ℝ octagon ∧ (interior octagon).Nonempty := by
  have hx : Continuous (fun z : ℂ => |z.re|) := Complex.continuous_re.abs
  have hy : Continuous (fun z : ℂ => |z.im|) := Complex.continuous_im.abs
  have hclosed : IsClosed octagon :=
    (isClosed_le hx continuous_const).inter
      ((isClosed_le hy continuous_const).inter (isClosed_le (hx.add hy) continuous_const))
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset hclosed octagon_subset_ball, ?_, ?_⟩
  · intro z hz w hw a b ha hb hab
    rcases hz with ⟨hzr, hzi, hzsum⟩
    rcases hw with ⟨hwr, hwi, hwsum⟩
    change |(a • z + b • w).re| ≤ 1 ∧ |(a • z + b • w).im| ≤ 1 ∧
      |(a • z + b • w).re| + |(a • z + b • w).im| ≤ Real.sqrt 2
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    have hr : |a * z.re + b * w.re| ≤ a * |z.re| + b * |w.re| := by
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * z.re) (b * w.re)
    have hi : |a * z.im + b * w.im| ≤ a * |z.im| + b * |w.im| := by
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * z.im) (b * w.im)
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hzr), mul_nonneg hb (sub_nonneg.mpr hwr)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hzi), mul_nonneg hb (sub_nonneg.mpr hwi)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hzsum), mul_nonneg hb (sub_nonneg.mpr hwsum),
        congrArg (fun t : ℝ => t * Real.sqrt 2) hab]
  · refine ⟨0, ?_⟩
    apply interior_mono octagon_ball_subset
    rw [Metric.isOpen_ball.interior_eq]
    simp

private theorem proj_add (m z w : ℂ) : proj m (z + w) = proj m z + proj m w := by
  simp only [proj, Complex.add_re, Complex.add_im]
  ring

private theorem proj_mul (m u z : ℂ) :
    proj m (u * z) = proj ((starRingEnd ℂ) u * m) z := by
  simp only [proj, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem proj_lower {a : ℝ} (ha : 0 < a) (m : ℂ) {z : ℂ} (hz : z ∈ ellipse a) :
    -support a m ≤ proj m z := by
  change (z.re / a)^2 + z.im^2 ≤ 1 at hz
  have hneg : -z ∈ ellipse a := by
    change ((-z).re / a)^2 + (-z).im^2 ≤ 1
    simpa only [Complex.neg_re, Complex.neg_im, neg_div, even_two.neg_pow] using hz
  have h := ellipse_proj_le ha m hneg
  simp only [proj, Complex.neg_re, Complex.neg_im] at h ⊢
  linarith

private theorem separated_interiors {s t : Set ℂ} {m : ℂ} (hm : m ≠ 0) {b : ℝ}
    (hs : ∀ z ∈ s, proj m z ≤ b) (ht : ∀ z ∈ t, b ≤ proj m z) :
    Disjoint (interior s) (interior t) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have hmeq : proj m z = b := le_antisymm (hs z (interior_subset hz)) (ht z (interior_subset hz'))
  obtain ⟨d, hd, hdsub⟩ := (Metric.isOpen_iff.mp isOpen_interior) z hz
  let ε : ℝ := d / (2 * (‖m‖ + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hball : z + ε • m ∈ Metric.ball z d := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg m, mul_nonneg hd.le (norm_nonneg m)]
  have hbound := hs _ (interior_subset (hdsub hball))
  have hpos : 0 < proj m (ε • m) := by
    simp only [proj, Complex.smul_re, Complex.smul_im]
    calc
      _ = ε * ‖m‖^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      _ > 0 := by positivity
  rw [proj_add, hmeq] at hbound
  linarith

theorem packing_of_separations {a : ℝ} (ha : 0 < a) {n : ℕ} (u : Fin n → ℂ)
    (hu : ∀ i, ‖u i‖ = 1)
    (gap : ∀ i j, i ≠ j → ∃ m : ℂ,
      let c := fun i => touchingPoint a (u i) + a • u i
      proj m (c i) + support a ((starRingEnd ℂ) (u i) * m) <
        proj m (c j) - support a ((starRingEnd ℂ) (u j) * m)) :
    Kisses (ellipse a) n := by
  let c : Fin n → ℂ := fun i => touchingPoint a (u i) + a • u i
  have hunit (i : Fin n) : u i ≠ 0 := by
    intro h
    simpa [h] using hu i
  have hconj (i : Fin n) : (starRingEnd ℂ) (u i) * u i = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hu]
    norm_num
  have hpoint (i : Fin n) := ellipse_support_attained ha (hunit i)
  have hproj (i : Fin n) : proj (u i) (a • u i) = a := by
    rw [show proj (u i) (a • u i) = a * ‖u i‖ ^ 2 by
      simp only [proj, Complex.smul_re, Complex.smul_im, Complex.sq_norm, Complex.normSq_apply]
      ring]
    simp [hu i]
  have hzsupport : support a 1 = a := by
    simp [support, Real.sqrt_sq, ha.le]
  have bound (i : Fin n) (m : ℂ) {p : ℂ} (hp : p ∈ copy (ellipse a) (u i) (c i)) :
      proj m (c i) - support a ((starRingEnd ℂ) (u i) * m) ≤ proj m p ∧
      proj m p ≤ proj m (c i) + support a ((starRingEnd ℂ) (u i) * m) := by
    rcases hp with ⟨z,hz,rfl⟩
    change _ ≤ proj m (u i * z + c i) ∧ proj m (u i * z + c i) ≤ _
    simp only [proj_add, proj_mul]
    constructor
    · linarith [proj_lower ha ((starRingEnd ℂ) (u i) * m) hz]
    · linarith [ellipse_proj_le ha ((starRingEnd ℂ) (u i) * m) hz]
  refine ⟨u, c, hu, ?_, ?_, ?_⟩
  · intro i
    refine ⟨touchingPoint a (u i), ?_, (hpoint i).1⟩
    refine ⟨-(a : ℂ), ?_, ?_⟩
    · change ((-(a : ℂ)).re / a)^2 + (-(a : ℂ)).im^2 ≤ 1
      simp [ha.ne']
    · change u i * -(a : ℂ) + c i = _
      simp only [c, Complex.real_smul]
      ring
  · intro i
    apply Disjoint.symm
    apply separated_interiors (hunit i) (b := support a (u i))
    · exact fun _ hz => ellipse_proj_le ha _ hz
    · intro p hp
      have h := (bound i (u i) hp).1
      rw [hconj, hzsupport] at h
      dsimp only [c] at h
      rw [proj_add, (hpoint i).2, hproj] at h
      linarith
  · intro i j hij
    obtain ⟨m, hm⟩ := gap i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hi := (bound i m (interior_subset hzi)).2
    have hj := (bound j m (interior_subset hzj)).1
    dsimp only at hm
    exact (not_lt_of_ge (hj.trans hi)) hm


open MeasureTheory Set
open scoped Pointwise ENNReal

private theorem copy_smul (r : ℝ) (C : Set ℂ) (u v : ℂ) :
    copy (r • C) u (r • v) = r • copy C u v := by
  ext w
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨u * z + v, ⟨z, hz, rfl⟩, ?_⟩
    simp only [Complex.real_smul]
    ring
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨r • z, ⟨z, hz, rfl⟩, ?_⟩
    simp only [Complex.real_smul]
    ring

private theorem homothety_homeo {r : ℝ} (hr : r ≠ 0) :
    IsHomeomorph (fun z : ℂ => r • z) := by
  exact (Homeomorph.smul (Units.mk0 r hr)).isHomeomorph

theorem kisses_smul {r : ℝ} (hr : r ≠ 0) {C : Set ℂ} {n : ℕ} (h : Kisses C n) :
    Kisses (r • C) n := by
  obtain ⟨u, v, hu, htouch, hsep, hpair⟩ := h
  have hhomeo := homothety_homeo hr
  have hinter (s : Set ℂ) : interior (r • s) = r • interior s :=
    (hhomeo.image_interior s).symm
  have hdisj {s t : Set ℂ} (hst : Disjoint s t) : Disjoint (r • s) (r • t) :=
    Set.disjoint_image_of_injective hhomeo.injective hst
  refine ⟨u, fun i => r • v i, hu, ?_, ?_, ?_⟩
  · intro i
    rw [copy_smul]
    obtain ⟨z, hz, hz'⟩ := htouch i
    exact ⟨r • z, ⟨z, hz, rfl⟩, ⟨z, hz', rfl⟩⟩
  · intro i
    rw [copy_smul, hinter, hinter]
    exact hdisj (hsep i)
  · intro i j hij
    rw [copy_smul, copy_smul, hinter, hinter]
    exact hdisj (hpair hij)

theorem smul_ellipse {r a : ℝ} (hr : r ≠ 0) (ha : a ≠ 0) :
    r • ellipse a = {z : ℂ | (z.re / (r*a))^2 + (z.im / r)^2 ≤ 1} := by
  have hval (z : ℂ) : ((r • z).re / (r*a))^2 + ((r • z).im / r)^2 =
      (z.re / a)^2 + z.im^2 := by
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    field_simp
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (y.re / a)^2 + y.im^2 ≤ 1 at hy
    simpa only [mem_ofPred_eq, hval] using hy
  · intro hz
    obtain ⟨y, rfl⟩ := (homothety_homeo hr).surjective z
    refine ⟨y, ?_, rfl⟩
    change (y.re / a)^2 + y.im^2 ≤ 1
    simpa only [mem_ofPred_eq, hval] using hz

theorem volume_smul_complex {r : ℝ} (hr : 0 ≤ r) (C : Set ℂ) :
    volume (r • C) = ENNReal.ofReal (r^2) * volume C := by
  rw [Measure.addHaar_smul_of_nonneg volume hr, Complex.finrank_real_complex]

theorem perimeter_smul_complex {r : ℝ} (hr : 0 < r) (C : Set ℂ) :
    Measure.hausdorffMeasure 1 (frontier (r • C)) =
      ENNReal.ofReal r * Measure.hausdorffMeasure 1 (frontier C) := by
  have hf : frontier (r • C) = r • frontier C :=
    ((homothety_homeo hr.ne').image_frontier C).symm
  rw [hf, Measure.hausdorffMeasure_smul₀ (by norm_num : (0 : ℝ) ≤ 1) hr.ne']
  have hnorm : (↑‖r‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hr]
  rw [NNReal.rpow_one, ENNReal.smul_def, hnorm, smul_eq_mul]


open MeasureTheory Set
open scoped ENNReal

theorem ellipse_area {a : ℝ} (ha : 0 < a) :
    volume (ellipse a) = ENNReal.ofReal a * (NNReal.pi : ℝ≥0∞) := by
  let D : Set (ℝ × ℝ) := {p | (p.1 / a)^2 + p.2^2 ≤ 1}
  have hD : MeasurableSet D := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hE : Complex.measurableEquivRealProd ⁻¹' D = ellipse a := rfl
  let f : ℝ → ℝ := fun x => a*x
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hmap : ENNReal.ofReal a • Measure.map (Prod.map f id) (volume : Measure (ℝ × ℝ)) =
      volume := by
    change ENNReal.ofReal a • Measure.map (Prod.map f id) (volume.prod volume) = volume.prod volume
    rw [← Measure.map_prod_map volume volume hf measurable_id, Measure.map_id,
      ← Measure.prod_smul_left]
    simpa only [f, abs_of_pos ha] using
      congrArg (fun μ : Measure ℝ => μ.prod volume) (Real.smul_map_volume_mul_left ha.ne')
  let B : Set (ℝ × ℝ) := Prod.map f id ⁻¹' D
  have hB : MeasurableSet B := (hf.prodMap measurable_id) hD
  have hb : Complex.measurableEquivRealProd ⁻¹' B = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    change ((a * z.re) / a)^2 + z.im^2 ≤ 1 ↔ z ∈ Metric.closedBall (0 : ℂ) 1
    rw [mul_div_cancel_left₀ _ ha.ne', Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖^2 = z.re^2 + z.im^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hsq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have hvolB : volume B = (NNReal.pi : ℝ≥0∞) := by
    rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hB.nullMeasurableSet, hb,
      Complex.volume_closedBall]
    norm_num
  rw [← hE, Complex.volume_preserving_equiv_real_prod.measure_preimage hD.nullMeasurableSet,
    ← hmap, Measure.smul_apply, Measure.map_apply (hf.prodMap measurable_id) hD, hvolB]
  rfl

theorem octagon_area : volume octagon = ENNReal.ofReal (8 * (Real.sqrt 2 - 1)) := by
  let s : ℝ := Real.sqrt 2 - 1
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hs' : s ≤ 1 := by dsimp [s]; nlinarith [Real.sqrt_nonneg 2]
  let D : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |p.1| + |p.2| ≤ Real.sqrt 2}
  have hD : MeasurableSet D := by
    apply IsClosed.measurableSet
    exact (isClosed_le (f := fun p : ℝ × ℝ => |p.1|) (by fun_prop) continuous_const).inter
      ((isClosed_le (f := fun p : ℝ × ℝ => |p.2|) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun p : ℝ × ℝ => |p.1| + |p.2|) (by fun_prop) continuous_const))
  have hD' : Complex.measurableEquivRealProd ⁻¹' D = octagon := rfl
  let g : ℝ → ℝ := fun x => 2 * min 1 (Real.sqrt 2 - |x|)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hslice (x : ℝ) : volume (Prod.mk x ⁻¹' D) =
      (Icc (-1 : ℝ) 1).indicator (fun x => ENNReal.ofReal (g x)) x := by
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hx]
      let m := min 1 (Real.sqrt 2 - |x|)
      have hm : 0 ≤ m := le_min (by norm_num) (sub_nonneg.mpr ((abs_le.mpr hx).trans hr.le))
      have he : Prod.mk x ⁻¹' D = Icc (-m) m := by
        ext y
        change |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x| + |y| ≤ Real.sqrt 2 ↔ -m ≤ y ∧ y ≤ m
        rw [← abs_le, show (|y| ≤ m) = (|y| ≤ 1 ∧ |y| ≤ Real.sqrt 2 - |x|) by
          simp only [m, le_min_iff], add_comm |x|, ← le_sub_iff_add_le]
        simp [(abs_le.mpr hx)]
      rw [he, Real.volume_Icc]
      congr 1
      change m - -m = 2*m
      ring
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' D = ∅ by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun y hy => hx (abs_le.mp hy.1), measure_empty]
  rw [← hD', Complex.volume_preserving_equiv_real_prod.measure_preimage hD.nullMeasurableSet]
  change (volume.prod volume) D = _
  rw [Measure.prod_apply hD]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (hg.continuousOn.integrableOn_compact isCompact_Icc)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx => by
      dsimp [g]
      exact mul_nonneg (by norm_num) (le_min (by norm_num)
        (sub_nonneg.mpr ((abs_le.mpr hx).trans hr.le))))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  congr 1
  have h₁ : (∫ x in (-1 : ℝ)..(-s), g x) = ∫ x in (-1 : ℝ)..(-s), 2 * (Real.sqrt 2 + x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : (-1 : ℝ) ≤ -s)]
    intro x hx
    rw [show g x = 2 * min 1 (Real.sqrt 2 - |x|) by rfl, abs_of_nonpos (by linarith [hx.2]),
      min_eq_right (by dsimp [s] at hx; linarith [hx.2])]
    ring
  have h₂ : (∫ x in (-s)..s, g x) = ∫ _ in (-s)..s, (2 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : -s ≤ s)]
    intro x hx
    have ha : |x| ≤ s := abs_le.mpr hx
    dsimp [g]
    rw [min_eq_left (by dsimp [s] at ha; linarith)]
    norm_num
  have h₃ : (∫ x in s..(1 : ℝ), g x) = ∫ x in s..(1 : ℝ), 2 * (Real.sqrt 2 - x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs']
    intro x hx
    rw [show g x = 2 * min 1 (Real.sqrt 2 - |x|) by rfl, abs_of_nonneg (hs.trans hx.1),
      min_eq_right (by have hh := hx.1; dsimp [s] at hh; linarith)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := -s)
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), h₁, h₂, h₃]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hadd : (∫ x in (-1 : ℝ)..(-s), Real.sqrt 2 + x) =
      (∫ _ in (-1 : ℝ)..(-s), Real.sqrt 2) + ∫ x in (-1 : ℝ)..(-s), x :=
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
  have hsub : (∫ x in s..(1 : ℝ), Real.sqrt 2 - x) =
      (∫ _ in s..(1 : ℝ), Real.sqrt 2) - ∫ x in s..(1 : ℝ), x :=
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
  rw [hadd, hsub]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
  dsimp [s]
  nlinarith


open Set MeasureTheory
open scoped ENNReal

private def octForm (z : ℂ) (i : Fin 8) : ℝ :=
  ![z.re, z.im, -z.re, -z.im, z.re+z.im, -z.re+z.im, -z.re-z.im, z.re-z.im] i

private noncomputable def octLevel (i : Fin 8) : ℝ := if i.val < 4 then 1 else Real.sqrt 2

private lemma octLevel_pos (i : Fin 8) : 0 < octLevel i := by
  unfold octLevel
  split <;> positivity

private theorem octagon_iff_forms (z : ℂ) : z ∈ octagon ↔ ∀ i, octForm z i ≤ octLevel i := by
  change |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ _ ↔ _
  constructor
  · rintro ⟨hx,hy,hxy⟩ i
    have hx' := le_abs_self z.re
    have hx'' := neg_le_abs z.re
    have hy' := le_abs_self z.im
    have hy'' := neg_le_abs z.im
    fin_cases i <;> norm_num [octForm, octLevel] <;> linarith
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    have h₄ := h 4
    have h₅ := h 5
    have h₆ := h 6
    have h₇ := h 7
    change -z.re ≤ 1 at h₂
    change -z.im ≤ 1 at h₃
    change z.re + z.im ≤ Real.sqrt 2 at h₄
    change -z.re + z.im ≤ Real.sqrt 2 at h₅
    change -z.re - z.im ≤ Real.sqrt 2 at h₆
    change z.re - z.im ≤ Real.sqrt 2 at h₇
    refine ⟨abs_le.mpr ⟨by linarith, h₀⟩, abs_le.mpr ⟨by linarith, h₁⟩, ?_⟩
    rcases le_total 0 z.re with hx | hx <;> rcases le_total 0 z.im with hy | hy
    · simpa [abs_of_nonneg hx, abs_of_nonneg hy] using h₄
    · simp only [abs_of_nonneg hx, abs_of_nonpos hy]; linarith
    · simpa [abs_of_nonpos hx, abs_of_nonneg hy] using h₅
    · simp only [abs_of_nonpos hx, abs_of_nonpos hy]; linarith

private theorem continuous_octForm (i : Fin 8) : Continuous (fun z => octForm z i) := by
  fin_cases i <;> simp only [octForm, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> fun_prop

private theorem octForm_smul (r : ℝ) (z : ℂ) (i : Fin 8) : octForm (r • z) i = r * octForm z i := by
  fin_cases i <;> simp [octForm,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

private def octFacet (i : Fin 8) : Set ℂ := {z | z ∈ octagon ∧ octForm z i = octLevel i}

private theorem octagon_frontier : frontier octagon = ⋃ i, octFacet i := by
  have hc := octagon_is_region.1.isClosed
  have hop : IsOpen {z | ∀ i, octForm z i < octLevel i} := by
    rw [show {z | ∀ i, octForm z i < octLevel i} = ⋂ i, {z | octForm z i < octLevel i} by
      ext; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_octForm i) continuous_const
  have hsub : {z | ∀ i, octForm z i < octLevel i} ⊆ octagon :=
    fun z hz => (octagon_iff_forms z).mpr fun i => (hz i).le
  rw [frontier, hc.closure_eq]
  ext z
  simp only [mem_diff, mem_iUnion, octFacet, mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hni⟩
    have hn : ¬ ∀ i, octForm z i < octLevel i := fun h =>
      hni (interior_mono hsub (by rw [hop.interior_eq]; exact h))
    push_neg at hn
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, hz, le_antisymm ((octagon_iff_forms z).mp hz i) hi⟩
  · rintro ⟨i,hz,hi⟩
    refine ⟨hz, fun hint => ?_⟩
    obtain ⟨d, hd, hball⟩ := (Metric.isOpen_iff.mp isOpen_interior) z hint
    let r := 1 + d/(2*(‖z‖+1))
    have hr : 1 < r := by dsimp [r]; linarith [show 0 < d/(2*(‖z‖+1)) by positivity]
    have hnear : r • z ∈ Metric.ball z d := by
      rw [Metric.mem_ball, dist_eq_norm, show r • z-z = (r-1) • z by rw [sub_smul, one_smul]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr)]
      have hcalc : (r-1) * ‖z‖ = d * ‖z‖ / (2*(‖z‖+1)) := by
        dsimp [r]; ring
      rw [hcalc, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hd.le (norm_nonneg z)]
    have hb := (octagon_iff_forms _).mp (interior_subset (hball hnear)) i
    rw [octForm_smul, hi] at hb
    nlinarith [mul_pos (sub_pos.mpr hr) (octLevel_pos i)]

private theorem octFacet_measurable (i : Fin 8) : MeasurableSet (octFacet i) :=
  (octagon_is_region.1.isClosed.inter (isClosed_eq (continuous_octForm i) continuous_const)).measurableSet

set_option maxHeartbeats 1500000 in
private theorem octFacet_inter {i j : Fin 8} (hij : i ≠ j) :
    (octFacet i ∩ octFacet j).Subsingleton := by
  intro x hx y hy
  obtain ⟨⟨_,hxi⟩,⟨_,hxj⟩⟩ := hx
  obtain ⟨⟨_,hyi⟩,⟨_,hyj⟩⟩ := hy
  have hr : 0 < Real.sqrt 2 := by positivity
  fin_cases i <;> fin_cases j <;>
    norm_num at hij <;> norm_num [octForm,octLevel] at hxi hxj hyi hyj <;>
    (apply Complex.ext <;> linarith)

private noncomputable def octStart (s : ℝ) (i : Fin 8) : ℂ :=
  ![⟨1,-s⟩, ⟨-s,1⟩, ⟨-1,-s⟩, ⟨-s,-1⟩,
    ⟨s,1⟩, ⟨-1,s⟩, ⟨-1,-s⟩, ⟨s,-1⟩] i

private noncomputable def octEnd (s : ℝ) (i : Fin 8) : ℂ :=
  ![⟨1,s⟩, ⟨s,1⟩, ⟨-1,s⟩, ⟨s,-1⟩,
    ⟨1,s⟩, ⟨-s,1⟩, ⟨-s,-1⟩, ⟨1,-s⟩] i

private def octCoord (i : Fin 8) (z : ℂ) : ℝ :=
  if i.val = 0 ∨ i.val = 2 then z.im else z.re

set_option maxHeartbeats 1200000 in
private theorem octFacet_segment (i : Fin 8) :
    octFacet i = segment ℝ (octStart (Real.sqrt 2-1) i) (octEnd (Real.sqrt 2-1) i) := by
  let s := Real.sqrt 2-1
  let p := octStart s i
  let q := octEnd s i
  have hs : 0 < s := by
    dsimp [s]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs' : s < 1 := by
    dsimp [s]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs_eq : Real.sqrt 2 = s+1 := by dsimp [s]; ring
  have hpq : 0 < octCoord i q - octCoord i p := by
    fin_cases i <;> simp [p,q,octCoord,octStart,octEnd] <;> linarith
  have hp : p ∈ octFacet i := by
    fin_cases i <;> simp [p,octStart,octFacet,octagon,octForm,octLevel, abs_of_nonneg hs.le,
      abs_of_nonpos (neg_nonpos.mpr hs.le),hs'.le,hs_eq,add_comm]
  have hq : q ∈ octFacet i := by
    fin_cases i <;> simp [q,octEnd,octFacet,octagon,octForm,octLevel, abs_of_nonneg hs.le,
      abs_of_nonpos (neg_nonpos.mpr hs.le),hs'.le,hs_eq,add_comm]
  have hlinear (a b : ℝ) (x y : ℂ) :
      octForm (a • x + b • y) i = a*octForm x i+b*octForm y i := by
    fin_cases i <;> simp [octForm,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul] <;> ring
  have hcoord (a b : ℝ) (x y : ℂ) :
      octCoord i (a • x + b • y) = a*octCoord i x+b*octCoord i y := by
    unfold octCoord
    split <;> simp [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  have hinj {x y : ℂ} (hc : octCoord i x = octCoord i y) (hf : octForm x i = octForm y i) : x = y := by
    fin_cases i <;> norm_num [octCoord,octForm] at hc hf <;> apply Complex.ext <;> linarith
  change octFacet i = segment ℝ p q
  ext z
  rw [segment_eq_image]
  constructor
  · intro hz
    have hzC : z ∈ octagon := hz.1
    have hzL : octForm z i = octLevel i := hz.2
    have hz₀ := (octagon_iff_forms z).mp hzC 0
    have hz₁ := (octagon_iff_forms z).mp hzC 1
    have hz₂ := (octagon_iff_forms z).mp hzC 2
    have hz₃ := (octagon_iff_forms z).mp hzC 3
    have hz₄ := (octagon_iff_forms z).mp hzC 4
    have hz₅ := (octagon_iff_forms z).mp hzC 5
    have hz₆ := (octagon_iff_forms z).mp hzC 6
    have hz₇ := (octagon_iff_forms z).mp hzC 7
    change -z.re ≤ 1 at hz₂
    change -z.im ≤ 1 at hz₃
    change z.re + z.im ≤ Real.sqrt 2 at hz₄
    change -z.re + z.im ≤ Real.sqrt 2 at hz₅
    change -z.re - z.im ≤ Real.sqrt 2 at hz₆
    change z.re - z.im ≤ Real.sqrt 2 at hz₇
    have hzrange : octCoord i p ≤ octCoord i z ∧ octCoord i z ≤ octCoord i q := by
      fin_cases i <;> norm_num [octCoord,octForm,octLevel,p,q,octStart,octEnd,hs_eq]
        at hzL hz₀ hz₁ hz₂ hz₃ hz₄ hz₅ hz₆ hz₇ ⊢ <;> constructor <;> linarith
    let t := (octCoord i z-octCoord i p)/(octCoord i q-octCoord i p)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hzrange.1) hpq.le,
      (div_le_one hpq).mpr (sub_le_sub_right hzrange.2 _)⟩
    refine ⟨t, ht, ?_⟩
    apply hinj
    · rw [hcoord]
      have htd : t*(octCoord i q-octCoord i p) = octCoord i z-octCoord i p :=
        div_mul_cancel₀ _ hpq.ne'
      linarith
    · rw [hlinear,hp.2,hq.2,hzL]
      ring
  · rintro ⟨t,ht,rfl⟩
    refine ⟨octagon_is_region.2.1 hp.1 hq.1 (sub_nonneg.mpr ht.2) ht.1 (by ring), ?_⟩
    rw [hlinear,hp.2,hq.2]
    ring

private theorem octFacet_length (i : Fin 8) :
    Measure.hausdorffMeasure 1 (octFacet i) = ENNReal.ofReal (2*(Real.sqrt 2-1)) := by
  rw [octFacet_segment, hausdorffMeasure_segment, edist_dist, dist_eq_norm]
  let s := Real.sqrt 2-1
  have hs : 0 < s := by
    dsimp [s]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsrel : (1-s)^2+(1-s)^2 = (2*s)^2 := by
    dsimp [s]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  change ‖octStart s i - octEnd s i‖ = 2*s
  have hnorm : ∀ z : ℂ, ‖z‖^2 = z.re^2 + z.im^2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp : ‖octStart s i - octEnd s i‖^2 = (2*s)^2 := by
    rw [hnorm]
    fin_cases i <;> simp [octStart, octEnd, Complex.sub_re, Complex.sub_im] <;> nlinarith
  nlinarith [norm_nonneg (octStart s i - octEnd s i)]

theorem octagon_perimeter : Measure.hausdorffMeasure 1 (frontier octagon) =
    ENNReal.ofReal (16 * (Real.sqrt 2 - 1)) := by
  let μ : Measure ℂ := Measure.hausdorffMeasure 1
  haveI : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hd : Pairwise (fun i j => AEDisjoint μ (octFacet i) (octFacet j)) := by
    intro i j hij
    exact (octFacet_inter hij).measure_zero μ
  change μ (frontier octagon) = _
  rw [octagon_frontier, measure_iUnion₀ hd (fun i => (octFacet_measurable i).nullMeasurableSet),
    tsum_fintype]
  change ∑ i : Fin 8, Measure.hausdorffMeasure 1 (octFacet i) = _
  simp only [octFacet_length, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ ↑(8:ℕ))]
  congr 1
  norm_num
  ring


open Set MeasureTheory
open scoped ENNReal Pointwise

private noncomputable def ellipseChart (a : ℝ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re/a,z.im⟩
  invFun z := ⟨a*z.re,z.im⟩
  left_inv z := Complex.ext (by change a * (z.re/a) = z.re; field_simp) rfl
  right_inv z := Complex.ext (by change a*z.re/a = z.re; field_simp) rfl
  continuous_toFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop

private theorem norm_sq_components (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem ellipse_frontier_eq {a : ℝ} (ha : a ≠ 0) :
    frontier (ellipse a) = {z | (z.re / a)^2 + z.im^2 = 1} := by
  let e := ellipseChart a ha
  have hs (z : ℂ) : ‖e z‖^2 = (z.re / a)^2 + z.im^2 := norm_sq_components (e z)
  have hE : ellipse a = e ⁻¹' Metric.closedBall 0 1 := by
    ext z
    change (z.re / a)^2 + z.im^2 ≤ 1 ↔ e z ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall,dist_zero_right,←hs]
    constructor <;> intro h <;> nlinarith [norm_nonneg (e z)]
  rw [hE, ← e.preimage_frontier, frontier_closedBall _ one_ne_zero]
  ext z
  rw [mem_preimage, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq, ← hs]
  constructor <;> intro h <;> nlinarith [norm_nonneg (e z)]

private noncomputable def ellipsePath (a t : ℝ) : ℂ := ↑(a * Real.cos t) + ↑(Real.sin t) * Complex.I

private noncomputable def ellipseDeriv (a t : ℝ) : ℂ := ↑(a * -Real.sin t) + ↑(Real.cos t) * Complex.I

private theorem ellipsePath_re (a t : ℝ) : (ellipsePath a t).re = a*Real.cos t := by
  simp only [ellipsePath, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem ellipsePath_im (a t : ℝ) : (ellipsePath a t).im = Real.sin t := by
  simp only [ellipsePath, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, mul_one]

private theorem ellipsePath_hasDerivAt (a t : ℝ) :
    HasDerivAt (ellipsePath a) (ellipseDeriv a t) t :=
  (((Real.hasDerivAt_cos t).const_mul a).ofReal_comp).add
    ((Real.hasDerivAt_sin t).ofReal_comp.mul_const Complex.I)

private theorem ellipseDeriv_norm_sq (a t : ℝ) :
    ‖ellipseDeriv a t‖^2 = a^2 * (Real.sin t)^2 + (Real.cos t)^2 := by
  rw [norm_sq_components]
  simp only [ellipseDeriv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem ellipsePath_lipschitz {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    dist (ellipsePath a x) (ellipsePath a y) ≤ (a+1)*dist x y := by
  rw [dist_eq_norm (ellipsePath a x),dist_eq_norm x]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (ellipsePath_hasDerivAt a t).hasDerivWithinAt) (fun t _ => by
      have hs := Real.sin_sq_le_one t
      have hc := Real.cos_sq_le_one t
      have h := ellipseDeriv_norm_sq a t
      nlinarith [norm_nonneg (ellipseDeriv a t),mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hs)])
    (mem_univ y) (mem_univ x)

private theorem ellipsePath_inj_right {a : ℝ} (ha : a ≠ 0) :
    InjOn (ellipsePath a) (Icc 0 Real.pi) := by
  intro x hx y hy he
  have h := congrArg Complex.re he
  simp only [ellipsePath_re] at h
  exact Real.strictAntiOn_cos.injOn hx hy (mul_left_cancel₀ ha h)

private theorem ellipsePath_inj_left {a : ℝ} (ha : a ≠ 0) :
    InjOn (ellipsePath a) (Icc (-Real.pi) 0) := by
  intro x hx y hy he
  have h := congrArg Complex.re he
  simp only [ellipsePath_re] at h
  have hcos : Real.cos (-x) = Real.cos (-y) := by
    simp only [Real.cos_neg]
    exact mul_left_cancel₀ ha h
  have hh := Real.strictAntiOn_cos.injOn
    ⟨neg_nonneg.mpr hx.2,neg_le.mp hx.1⟩ ⟨neg_nonneg.mpr hy.2,neg_le.mp hy.1⟩ hcos
  linarith

private theorem ellipsePath_frontier {a : ℝ} (ha : a ≠ 0) :
    frontier (ellipse a) = ellipsePath a '' Icc (-Real.pi) Real.pi := by
  rw [ellipse_frontier_eq ha]
  ext z
  constructor
  · intro hz
    let w : ℂ := ⟨z.re/a,z.im⟩
    have hn : ‖w‖ = 1 := by
      change (z.re / a)^2 + z.im^2 = 1 at hz
      rw [← show ‖w‖^2 = _ from norm_sq_components w] at hz
      nlinarith [norm_nonneg w]
    have hw : w ≠ 0 := fun hh => by simp [hh] at hn
    refine ⟨w.arg, ⟨(Complex.neg_pi_lt_arg w).le,Complex.arg_le_pi w⟩, ?_⟩
    apply Complex.ext
    · rw [ellipsePath_re,Complex.cos_arg hw,hn,div_one]
      change a*(z.re/a) = z.re
      field_simp
    · rw [ellipsePath_im,Complex.sin_arg,hn,div_one]
  · rintro ⟨t,_,rfl⟩
    change ((ellipsePath a t).re / a)^2 + (ellipsePath a t).im^2 = 1
    rw [ellipsePath_im,ellipsePath_re,mul_div_cancel_left₀ _ ha]
    nlinarith [Real.sin_sq_add_cos_sq t]

private theorem ellipsePaths_ae_disjoint (a : ℝ) : AEDisjoint (Measure.hausdorffMeasure 1)
    (ellipsePath a '' Icc (-Real.pi) 0) (ellipsePath a '' Icc 0 Real.pi) := by
  haveI : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  apply measure_mono_null (t := {ellipsePath a 0, ellipsePath a Real.pi})
  · intro z hz
    obtain ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩ := hz
    by_cases hy₀ : y = 0
    · simp [← he,hy₀]
    by_cases hyπ : y = Real.pi
    · simp [← he,hyπ]
    have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi
      (lt_of_le_of_ne hy.1 (Ne.symm hy₀)) (lt_of_le_of_ne hy.2 hyπ)
    have hs' : Real.sin x ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1
    have h := congrArg Complex.im he
    simp only [ellipsePath_im] at h
    linarith
  · exact ((finite_singleton _).insert _).measure_zero _

theorem ellipse_perimeter_integral {a : ℝ} (ha : 0 < a) :
    Measure.hausdorffMeasure 1 (frontier (ellipse a)) =
      ENNReal.ofReal (∫ t in (-Real.pi)..Real.pi, ‖ellipseDeriv a t‖) := by
  have hπ := Real.pi_pos
  have hd : Continuous (ellipseDeriv a) := by unfold ellipseDeriv; fun_prop
  have hpath : Continuous (ellipsePath a) := by unfold ellipsePath; fun_prop
  have hm : MeasurableSet (ellipsePath a '' Icc 0 Real.pi) :=
    (isCompact_Icc.image hpath).measurableSet
  rw [ellipsePath_frontier ha.ne',← Icc_union_Icc_eq_Icc (b := 0) (by linarith) hπ.le,
    image_union,measure_union₀ hm.nullMeasurableSet (ellipsePaths_ae_disjoint a),
    KissingArc.length_eq_integral (show -Real.pi < 0 by linarith) (by positivity)
      (ellipsePath_hasDerivAt a) hd (fun u _ v _ => ellipsePath_lipschitz ha u v)
      (ellipsePath_inj_left ha.ne'),
    KissingArc.length_eq_integral hπ (by positivity)
      (ellipsePath_hasDerivAt a) hd (fun u _ v _ => ellipsePath_lipschitz ha u v)
      (ellipsePath_inj_right ha.ne'),
    ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _))
      (intervalIntegral.integral_nonneg hπ.le (fun _ _ => norm_nonneg _)),
    intervalIntegral.integral_add_adjacent_intervals (hd.norm.intervalIntegrable _ _)
      (hd.norm.intervalIntegrable _ _)]


open Set MeasureTheory
open scoped ENNReal

private noncomputable def X (a t : ℝ) : ℝ := a*(Real.sin t)^2 + (Real.cos t)^2/a
private noncomputable def M (a : ℝ) : ℝ := (a+1/a)/2
private noncomputable def D (a : ℝ) : ℝ := (1/a-a)/2
private noncomputable def P (a : ℝ) : ℝ := (∫ t in (-Real.pi)..Real.pi, Real.sqrt (X a t))/(2*Real.pi)

private theorem X_nonneg {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ X a t := by unfold X; positivity

private theorem X_bounds {a : ℝ} (ha : 1 ≤ a) (t : ℝ) : 1/a ≤ X a t ∧ X a t ≤ a := by
  have hp : 0 < a := by linarith
  have hka : 1/a ≤ a := (div_le_iff₀ hp).mpr (by nlinarith)
  have h := Real.sin_sq_add_cos_sq t
  unfold X
  simp only [div_eq_mul_inv] at hka ⊢
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hka) (sq_nonneg (Real.sin t)), congrArg (fun y => a⁻¹*y) h]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hka) (sq_nonneg (Real.cos t)), congrArg (fun y => a*y) h]

private theorem X_centered (a t : ℝ) : X a t - M a = D a * Real.cos (2*t) := by
  rw [Real.cos_two_mul']
  unfold X M D
  rw [show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]
  ring

private theorem const_interval_cos : (∫ t in (-Real.pi)..Real.pi, Real.cos (2*t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (by norm_num : (2:ℝ) ≠ 0), integral_cos]
  rw [show 2 * -Real.pi = -(2*Real.pi) by ring]
  simp

private theorem const_interval_cos_sq : (∫ t in (-Real.pi)..Real.pi, (Real.cos (2*t))^2) = Real.pi := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => (Real.cos t)^2) (by norm_num : (2:ℝ) ≠ 0),
    integral_cos_sq]
  rw [show 2 * -Real.pi = -(2*Real.pi) by ring]
  simp [smul_eq_mul]

private theorem X_first (a : ℝ) : (∫ t in (-Real.pi)..Real.pi, (X a t-M a)/(2*Real.sqrt (M a))) = 0 := by
  simp_rw [X_centered]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,const_interval_cos,mul_zero,zero_div]

private theorem X_second (a c : ℝ) : (∫ t in (-Real.pi)..Real.pi, (X a t-M a)^2/c) =
    D a ^ 2 * Real.pi / c := by
  simp_rw [X_centered,mul_pow]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,const_interval_cos_sq]

private theorem mean_integral (a c : ℝ) :
    (∫ t in (-Real.pi)..Real.pi, Real.sqrt (M a) + (X a t-M a)/(2*Real.sqrt (M a)) -
      (X a t-M a)^2/c) = (2*Real.pi)*Real.sqrt (M a) - D a ^ 2 * Real.pi / c := by
  have hX : Continuous (X a) := by unfold X; fun_prop
  have hF : Continuous (fun t => (X a t-M a)/(2*Real.sqrt (M a))) := by fun_prop
  have hG : Continuous (fun t => (X a t-M a)^2/c) := by fun_prop
  have hsub : (∫ t in (-Real.pi)..Real.pi, Real.sqrt (M a) + (X a t-M a)/(2*Real.sqrt (M a)) -
      (X a t-M a)^2/c) = (∫ t in (-Real.pi)..Real.pi, Real.sqrt (M a) + (X a t-M a)/(2*Real.sqrt (M a))) -
      (∫ t in (-Real.pi)..Real.pi, (X a t-M a)^2/c) :=
    intervalIntegral.integral_sub ((continuous_const.add hF).intervalIntegrable _ _) (hG.intervalIntegrable _ _)
  have hadd : (∫ t in (-Real.pi)..Real.pi, Real.sqrt (M a) + (X a t-M a)/(2*Real.sqrt (M a))) =
      (∫ _ in (-Real.pi)..Real.pi, Real.sqrt (M a)) + (∫ t in (-Real.pi)..Real.pi, (X a t-M a)/(2*Real.sqrt (M a))) :=
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hF.intervalIntegrable _ _)
  rw [hsub,hadd,intervalIntegral.integral_const, X_first, X_second]
  simp only [smul_eq_mul, add_zero]
  ring

private theorem P_upper {a c : ℝ} (ha : 0 < a)
    (hD : ∀ t, 2*Real.sqrt (M a)*(Real.sqrt (X a t)+Real.sqrt (M a))^2 ≤ c) :
    P a ≤ Real.sqrt (M a) - D a ^ 2/(2*c) := by
  have hM : 0 < M a := by unfold M; positivity
  have hF : Continuous (fun t => Real.sqrt (X a t)) := by unfold X; fun_prop
  have hG : Continuous (fun t => Real.sqrt (M a) + (X a t-M a)/(2*Real.sqrt (M a)) -
      (X a t-M a)^2/c) := by unfold X; fun_prop
  have hπ := Real.pi_pos
  have hc : 0 < c := (show 0 < 2*Real.sqrt (M a)*(Real.sqrt (X a 0)+Real.sqrt (M a))^2 by positivity).trans_le (hD 0)
  have h := intervalIntegral.integral_mono_on (μ := volume) (show -Real.pi ≤ Real.pi by linarith)
    (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _) (fun t _ => by
      rw [square_root_identity (X_nonneg ha t) hM]
      exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _)
        (by positivity) (hD t)) _)
  rw [mean_integral] at h
  unfold P
  apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
  calc
    _ ≤ 2*Real.pi*Real.sqrt (M a) - D a ^ 2 * Real.pi / c := h
    _ = _ := by field_simp

private theorem P_lower {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hD : ∀ t, c ≤ 2*Real.sqrt (M a)*(Real.sqrt (X a t)+Real.sqrt (M a))^2) :
    Real.sqrt (M a) - D a ^ 2/(2*c) ≤ P a := by
  have hM : 0 < M a := by unfold M; positivity
  have hF : Continuous (fun t => Real.sqrt (X a t)) := by unfold X; fun_prop
  have hG : Continuous (fun t => Real.sqrt (M a) + (X a t-M a)/(2*Real.sqrt (M a)) -
      (X a t-M a)^2/c) := by unfold X; fun_prop
  have hπ := Real.pi_pos
  have h := intervalIntegral.integral_mono_on (μ := volume) (show -Real.pi ≤ Real.pi by linarith)
    (hG.intervalIntegrable _ _) (hF.intervalIntegrable _ _) (fun t _ => by
      rw [square_root_identity (X_nonneg ha t) hM]
      exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) hc (hD t)) _)
  rw [mean_integral] at h
  unfold P
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
  calc
    _ = 2*Real.pi*Real.sqrt (M a) - D a ^ 2 * Real.pi / c := by field_simp
    _ ≤ _ := h

private theorem P_left : P (7/5) < 41/40 := by
  have hM : Real.sqrt (M (7/5)) ≤ 103/100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num [M]
  have hD (t : ℝ) : 2*Real.sqrt (M (7/5))*(Real.sqrt (X (7/5) t)+Real.sqrt (M (7/5)))^2 ≤ 11 := by
    have hx : Real.sqrt (X (7/5) t) ≤ 6/5 := by
      rw [Real.sqrt_le_left (by norm_num)]
      exact ((X_bounds (by norm_num : (1:ℝ) ≤ 7/5) t).2).trans (by norm_num)
    calc
      _ ≤ 2*(103/100)*(6/5+(103/100:ℝ))^2 := by gcongr
      _ ≤ _ := by norm_num
  have h := P_upper (by norm_num : (0:ℝ) < 7/5) hD
  norm_num [D] at h
  linarith

private theorem P_right : 257/250 < P (3/2) := by
  have hM : 1301/1250 ≤ Real.sqrt (M (3/2)) := by
    rw [Real.le_sqrt (by norm_num) (by unfold M; positivity)]
    norm_num [M]
  have hD (t : ℝ) : 7 ≤ 2*Real.sqrt (M (3/2))*(Real.sqrt (X (3/2) t)+Real.sqrt (M (3/2)))^2 := by
    have hx : 81/100 ≤ Real.sqrt (X (3/2) t) := by
      rw [Real.le_sqrt (by norm_num) (X_nonneg (by norm_num) t)]
      exact (by norm_num : (81/100:ℝ)^2 ≤ 1/(3/2)).trans ((X_bounds (by norm_num : (1:ℝ) ≤ 3/2) t).1)
    calc
      _ ≤ 2*(1301/1250)*(81/100+(1301/1250:ℝ))^2 := by norm_num
      _ ≤ _ := by gcongr
  have h := P_lower (by norm_num : (0:ℝ) < 3/2) (by norm_num) hD
  norm_num [D] at h
  linarith

private theorem P_continuousOn : ContinuousOn P (Icc (7/5) (3/2)) := by
  let f : ℝ → ℝ → ℝ := fun a t => Real.sqrt (X (max (7/5) a) t)
  have hf : Continuous f.uncurry := by
    dsimp [f, Function.uncurry, X]
    apply Continuous.sqrt
    apply Continuous.add (by fun_prop)
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun p => ne_of_gt ((by norm_num : (0:ℝ) < 7/5).trans_le (le_max_left _ _))
  have hc := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hf (-Real.pi) Real.pi).div_const (2*Real.pi)
  apply hc.continuousOn.congr
  intro a ha
  simp only [f,P,max_eq_right ha.1]

private noncomputable def target : ℝ := Real.sqrt (8*(Real.sqrt 2-1)/Real.pi)

private theorem target_bounds : 41/40 < target ∧ target < 257/250 := by
  have h1 : (14142/10000:ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.sqrt 2 ≤ (14143/10000:ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hπ := Real.pi_pos
  have hπ₁ := Real.pi_gt_d4
  have hπ₂ := Real.pi_lt_d4
  have hs : 0 ≤ 8*(Real.sqrt 2-1)/Real.pi := by positivity [show 0 ≤ Real.sqrt 2-1 by linarith]
  unfold target
  constructor
  · rw [Real.lt_sqrt (by norm_num),lt_div_iff₀ hπ]
    linarith
  · rw [Real.sqrt_lt hs (by norm_num),div_lt_iff₀ hπ]
    linarith

theorem matching_aspect : ∃ a ∈ Icc (7/5) (3/2), P a = target := by
  exact intermediate_value_Icc (by norm_num) P_continuousOn
    ⟨(P_left.trans target_bounds.1).le,(target_bounds.2.trans P_right).le⟩

theorem ellipse_perimeter_P {a : ℝ} (ha : 0 < a) :
    Measure.hausdorffMeasure 1 (frontier (ellipse a)) =
      ENNReal.ofReal (Real.sqrt a * (2*Real.pi) * P a) := by
  have hπ := Real.pi_pos
  have hspeed (t : ℝ) : ‖ellipseDeriv a t‖ = Real.sqrt a * Real.sqrt (X a t) := by
    have h₂ : (Real.sqrt a * Real.sqrt (X a t))^2 = ‖ellipseDeriv a t‖^2 := by
      rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (X_nonneg ha t),ellipseDeriv_norm_sq]
      unfold X
      field_simp
    nlinarith [norm_nonneg (ellipseDeriv a t),show 0 ≤ Real.sqrt a * Real.sqrt (X a t) by positivity]
  rw [ellipse_perimeter_integral ha]
  simp_rw [hspeed]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  unfold P
  field_simp


open PackingBounds

private def slope : Fin 7 → ℚ := ![0, 7/12, 13/11, 10/3, -(10/3), -(13/11), -(7/12)]

private def dir (i : Fin 7) : ℚ × ℚ :=
  let t := slope i
  ((1-t*t)/(1+t*t), (2*t)/(1+t*t))

private noncomputable def complexOf (p : ℚ × ℚ) : ℂ := ⟨p.1, p.2⟩

private theorem unit_dir (i : Fin 7) : ‖complexOf (dir i)‖ = 1 := by
  have h : ‖complexOf (dir i)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [complexOf, dir, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_add,
      Rat.cast_one, Rat.cast_ofNat]
    field_simp [show 0 < 1 + (slope i : ℝ) * (slope i : ℝ) by nlinarith [sq_nonneg (slope i : ℝ)]]
    ring
  nlinarith [norm_nonneg (complexOf (dir i))]

private def normal (i j : Fin 7) : ℚ × ℚ :=
  match i.val, j.val with
  | 0, 1 => (-1, 1)
  | 0, 6 => (-1, -1)
  | 1, 2 => (-4, 1)
  | 2, 3 => (-2, -1)
  | 4, 5 => (2, -1)
  | 5, 6 => (4, 1)
  | 3, 6 | 4, 6 => (1, 0)
  | 1, 5 | 1, 6 | 2, 4 | 2, 5 | 2, 6 | 3, 4 | 3, 5 => (0, -1)
  | _, _ => (-1, 0)

private def dotQ (m w : ℚ × ℚ) : ℚ := m.1*w.1+m.2*w.2
private def crossQ (m w : ℚ × ℚ) : ℚ := m.2*w.1-m.1*w.2

private def centerProjExpr (m w : ℚ × ℚ) : Expr :=
  let A := Expr.mul .var .var
  let rad := Expr.add (A.mul (.const (w.1*w.1))) (.const (w.2*w.2))
  (Expr.mul .var (.const (dotQ m w))).add
    ((Expr.add (A.mul (.const (w.1*m.1))) (.const (w.2*m.2))).div rad.sqrt)

private def supportExpr (m w : ℚ × ℚ) : Expr :=
  let A := Expr.mul .var .var
  let d := dotQ m w
  let c := crossQ m w
  ((A.mul (.const (d*d))).add (.const (c*c))).sqrt

private theorem centerProj_eval (a : ℝ) (m w : ℚ × ℚ) :
    (centerProjExpr m w).eval a = proj (complexOf m)
      (touchingPoint a (complexOf w) + a • complexOf w) := by
  simp only [centerProjExpr, Expr.eval, dotQ, complexOf, touchingPoint, support, proj,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Rat.cast_mul, Rat.cast_add]
  rw [show (a * ↑w.1)^2 + (↑w.2 : ℝ)^2 = a*a*(↑w.1*↑w.1)+↑w.2*↑w.2 by ring]
  ring

private theorem support_eval (a : ℝ) (m w : ℚ × ℚ) :
    (supportExpr m w).eval a = support a ((starRingEnd ℂ) (complexOf w) * complexOf m) := by
  simp only [supportExpr, Expr.eval, dotQ, crossQ, complexOf, support,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Rat.cast_mul, Rat.cast_add, Rat.cast_sub]
  congr 1
  ring

private def gapExpr (i j : Fin 7) : Expr :=
  let m := normal i j
  (((centerProjExpr m (dir j)).sub (centerProjExpr m (dir i))).sub
    (supportExpr m (dir i))).sub (supportExpr m (dir j))

private def aspectBox (k : Fin 8) : Box :=
  ⟨(112 + (k.val : ℚ))/80, (113 + (k.val : ℚ))/80⟩

private theorem aspectBox_cover {a : ℝ} (ha : 7/5 ≤ a) (ha' : a ≤ 3/2) :
    ∃ k : Fin 8, (aspectBox k).Has a := by
  by_cases h₁ : a ≤ 113/80
  · exact ⟨0, by norm_num [aspectBox, Box.Has] at *; exact ⟨ha,h₁⟩⟩
  by_cases h₂ : a ≤ 114/80
  · exact ⟨1, by norm_num [aspectBox, Box.Has] at *; exact ⟨h₁.le,h₂⟩⟩
  by_cases h₃ : a ≤ 115/80
  · exact ⟨2, by norm_num [aspectBox, Box.Has] at *; exact ⟨h₂.le,h₃⟩⟩
  by_cases h₄ : a ≤ 116/80
  · exact ⟨3, by norm_num [aspectBox, Box.Has] at *; exact ⟨h₃.le,h₄⟩⟩
  by_cases h₅ : a ≤ 117/80
  · exact ⟨4, by norm_num [aspectBox, Box.Has] at *; exact ⟨h₄.le,h₅⟩⟩
  by_cases h₆ : a ≤ 118/80
  · exact ⟨5, by norm_num [aspectBox, Box.Has] at *; exact ⟨h₅.le,h₆⟩⟩
  by_cases h₇ : a ≤ 119/80
  · exact ⟨6, by norm_num [aspectBox, Box.Has] at *; exact ⟨h₆.le,h₇⟩⟩
  exact ⟨7, by norm_num [aspectBox, Box.Has] at *; exact ⟨h₇.le,ha'⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem gap_certificate :
    ∀ i j : Fin 7, i < j → ∀ k : Fin 8, (gapExpr i j).positive (aspectBox k) = true := by
  decide +kernel

private theorem ordered_gap {a : ℝ} (ha : 7/5 ≤ a) (ha' : a ≤ 3/2)
    {i j : Fin 7} (hij : i < j) :
    let m := complexOf (normal i j)
    let u := fun i => complexOf (dir i)
    let c := fun i => touchingPoint a (u i) + a • u i
    proj m (c i) + support a ((starRingEnd ℂ) (u i) * m) <
      proj m (c j) - support a ((starRingEnd ℂ) (u j) * m) := by
  obtain ⟨k, hk⟩ := aspectBox_cover ha ha'
  have h := Expr.eval_pos hk (gapExpr i j) (gap_certificate i j hij k)
  simp only [gapExpr, Expr.eval, centerProj_eval, support_eval] at h
  dsimp only
  linarith

theorem seven_ellipse_contacts {a : ℝ} (ha : 7/5 ≤ a) (ha' : a ≤ 3/2) : Kisses (ellipse a) 7 := by
  apply packing_of_separations (by linarith : 0 < a) (fun i => complexOf (dir i)) unit_dir
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨complexOf (normal i j), ordered_gap ha ha' hlt⟩
  · refine ⟨-complexOf (normal j i), ?_⟩
    have h := ordered_gap ha ha' hgt
    dsimp only at h ⊢
    simp only [mul_neg, show ∀ m z, proj (-m) z = -proj m z by
        intro m z; simp only [proj, Complex.neg_re, Complex.neg_im]; ring,
      show ∀ w, support a (-w) = support a w by
        intro w; simp only [support, Complex.neg_re, Complex.neg_im, mul_neg, even_two.neg_pow]]
    linarith


open Set MeasureTheory
open scoped ENNReal Pointwise

private theorem scaled_matching_counterexample :
    ∃ r a : ℝ, 0 < r ∧ 0 < a ∧
      volume (r • ellipse a) = volume octagon ∧
      Measure.hausdorffMeasure 1 (frontier (r • ellipse a)) =
        Measure.hausdorffMeasure 1 (frontier octagon) ∧ Kisses (r • ellipse a) 7 := by
  obtain ⟨a,ha,hP⟩ := matching_aspect
  have hap : 0 < a := (by norm_num : (0:ℝ) < 7/5).trans_le ha.1
  have ht : 0 < target := by linarith [target_bounds.1]
  have hπ := Real.pi_pos
  have hs : 0 < Real.sqrt 2 - 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have ht_sq : target^2 = 8*(Real.sqrt 2-1)/Real.pi := Real.sq_sqrt (by positivity)
  let r := target / Real.sqrt a
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r * Real.sqrt a = target := div_mul_cancel₀ _ (by positivity)
  have hpi_cast : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  refine ⟨r,a,hr,hap,?_,?_,kisses_smul hr.ne' (seven_ellipse_contacts ha.1 ha.2)⟩
  · rw [volume_smul_complex hr.le,ellipse_area hap,octagon_area,←mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg r), hpi_cast,
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg r) hap.le)]
    congr 1
    rw [← Real.sq_sqrt hap.le,← mul_pow,hrs,ht_sq]
    field_simp
  · rw [perimeter_smul_complex hr,ellipse_perimeter_P hap,octagon_perimeter,hP,
      ← ENNReal.ofReal_mul hr.le]
    congr 1
    calc
      _ = (r*Real.sqrt a) * target * (2*Real.pi) := by ring
      _ = 16*(Real.sqrt 2-1) := by rw [hrs,← sq,ht_sq]; field_simp; norm_num

end KissingAudit

open scoped Pointwise in
open KissingAudit in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346563.main) := by
  intro h
  obtain ⟨r,a,hr,ha,harea,hperim,hseven⟩ := scaled_matching_counterexample
  have he : r • ellipse a = OMA.S_mo_346563.ellipse (r*a) r := smul_ellipse hr.ne' ha.ne'
  rw [he] at harea hperim hseven
  exact KissingAudit.no_seven_octagon
    (h KissingAudit.octagon KissingAudit.octagon_is_region (r*a) r (mul_pos hr ha) hr
      harea hperim 7 hseven)