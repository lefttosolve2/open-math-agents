import OMAStatements.S_mo_283979
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The caps for each type of cut have affine vertical sections, so nested
cuts have an explicit area difference. A cell can change only where at least
one of its cuts changes sides. The resulting area estimate survives taking the
largest cell and integrating over the endpoint grid.

The midpoint formulation and bound originate with @davidNbreslauer
(Left to Solve note #739916).
-/

open Set MeasureTheory Filter
open scoped ENNReal Topology symmDiff

noncomputable section

namespace OMA.RandomSquare

open OMA.S_mo_283979

private theorem box_measurable : MeasurableSet box :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem box_volume : volume box = 1 := by
  change (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1
  rw [Measure.prod_prod]
  norm_num [Real.volume_Icc]

private theorem triangle_measurable (u v : ℝ) : MeasurableSet (triangleCap u v) := by
  have hc : MeasurableSet {z : Plane | v*z.1+u*z.2 ≤ u*v} :=
    measurableSet_le ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd)) measurable_const
  exact box_measurable.inter (MeasurableSet.const _ |>.inter (MeasurableSet.const _ |>.inter hc))

private theorem strip_measurable (u v : ℝ) : MeasurableSet (stripCap u v) := by
  exact box_measurable.inter
    (measurableSet_le measurable_snd
      (((measurable_const.sub measurable_fst).mul measurable_const).add
        (measurable_fst.mul measurable_const)))

/-- The area under an affine height on an interval is its width times mean height. -/
private theorem affine_integral (a d c : ℝ) (ha : 0 ≤ a) :
    (∫ x in Icc 0 a, d + c*x) = d*a + c*a^2/2 := by
  have hcont : Continuous (fun x : ℝ => c * x) := continuous_const.mul continuous_id
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  simp
  ring

private theorem measure_affine_subgraph (s : Set Plane) (hs : MeasurableSet s)
    (a d c : ℝ) (ha : 0 ≤ a)
    (hf : ∀ x ∈ Icc 0 a, 0 ≤ d+c*x)
    (hsections : ∀ x, (fun y : ℝ => (x,y)) ⁻¹' s =
      if x ∈ Icc 0 a then Icc 0 (d+c*x) else ∅) :
    volume s = ENNReal.ofReal (d*a+c*a^2/2) := by
  classical
  change (volume.prod volume) s = _
  rw [Measure.prod_apply hs, ← affine_integral a d c ha]
  have sections : (fun x : ℝ => volume ((fun y : ℝ => (x,y)) ⁻¹' s)) =
      (Icc 0 a).indicator (fun x => ENNReal.ofReal (d+c*x)) := by
    funext x
    rw [hsections x]
    by_cases hx : x ∈ Icc 0 a <;> simp [hx, Real.volume_Icc]
  rw [sections, lintegral_indicator measurableSet_Icc]
  have cont : Continuous (fun x : ℝ => d+c*x) := continuous_const.add
    (continuous_const.mul continuous_id)
  have hi := cont.integrableOn_Icc (μ := volume) (a := 0) (b := a)
  exact (ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hf))).symm

private theorem strip_volume {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    volume (stripCap u v) = ENNReal.ofReal ((u+v)/2) := by
  have height_nonneg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ u+(v-u)*x := by
    calc
      0 ≤ (1-x)*u + x*v :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hu.1) (mul_nonneg hx.1 hv.1)
      _ = _ := by ring
  have height_le_one (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : u+(v-u)*x ≤ 1 := by
    calc
      u+(v-u)*x = (1-x)*u + x*v := by ring
      _ ≤ (1-x)*1 + x*1 :=
        add_le_add (mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hx.2))
          (mul_le_mul_of_nonneg_left hv.2 hx.1)
      _ = 1 := by ring
  convert measure_affine_subgraph _ (strip_measurable u v) 1 u (v-u) (by norm_num)
    height_nonneg _ using 2
  · ring
  · intro x
    ext y
    change ((x ∈ Icc 0 1 ∧ y ∈ Icc 0 1) ∧ y ≤ (1-x)*u+x*v) ↔
      y ∈ (if x ∈ Icc 0 1 then Icc 0 (u+(v-u)*x) else ∅)
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [if_pos hx]
      have hh := height_le_one x hx
      constructor
      · intro h
        exact ⟨h.1.2.1, by linarith [h.2]⟩
      · intro h
        exact ⟨⟨hx, ⟨h.1, h.2.trans hh⟩⟩, by linarith [h.2]⟩
    · rw [if_neg hx]
      exact ⟨fun h => False.elim (hx h.1.1), fun h => False.elim h⟩

private theorem triangle_volume {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    volume (triangleCap u v) = ENNReal.ofReal (u*v/2) := by
  by_cases hu0 : 0 < u
  · by_cases hv0 : 0 < v
    · let c := -v/u
      have hc : c*u = -v := div_mul_cancel₀ _ hu0.ne'
      have hc0 : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.1) hu.1
      have height_nonneg (x : ℝ) (hx : x ∈ Icc 0 u) : 0 ≤ v+c*x := by
        have hp := mul_le_mul_of_nonpos_left hx.2 hc0
        linarith
      have height_le_v (x : ℝ) (hx : x ∈ Icc 0 u) : v+c*x ≤ v := by
        linarith [mul_nonpos_of_nonpos_of_nonneg hc0 hx.1]
      convert measure_affine_subgraph _ (triangle_measurable u v) u v c hu.1
        height_nonneg _ using 2
      · nlinarith [congrArg (fun z : ℝ => z*u) hc]
      · intro x
        ext y
        have heq : (v+c*x)*u = u*v-v*x := by
          calc
            (v+c*x)*u = u*v+(c*u)*x := by ring
            _ = _ := by rw [hc]; ring
        have hiff : y ≤ v+c*x ↔ v*x+u*y ≤ u*v := by
          rw [← mul_le_mul_iff_right₀ hu0, mul_comm u (v+c*x), heq]
          constructor <;> intro h <;> linarith
        change ((x ∈ Icc 0 1 ∧ y ∈ Icc 0 1) ∧
          0 < u ∧ 0 < v ∧ v*x+u*y ≤ u*v) ↔
          y ∈ (if x ∈ Icc 0 u then Icc 0 (v+c*x) else ∅)
        by_cases hx : x ∈ Icc 0 u
        · rw [if_pos hx]
          have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hu.2⟩
          constructor
          · intro h
            exact ⟨h.1.2.1, hiff.mpr h.2.2.2⟩
          · intro h
            exact ⟨⟨hx', ⟨h.1, h.2.trans ((height_le_v x hx).trans hv.2)⟩⟩,
              hu0, hv0, hiff.mp h.2⟩
        · rw [if_neg hx]
          refine ⟨fun h => False.elim (hx ?_), fun h => False.elim h⟩
          refine ⟨h.1.1.1, ?_⟩
          have hp := mul_nonneg hu.1 h.1.2.1
          exact le_of_mul_le_mul_left (by nlinarith [h.2.2.2] : v*x ≤ v*u) hv0

    · have hz : v = 0 := le_antisymm (le_of_not_gt hv0) hv.1
      simp [triangleCap, hz]
  · have hz : u = 0 := le_antisymm (le_of_not_gt hu0) hu.1
    simp [triangleCap, hz]

/-- Reorient a cut to the lower-left corner or to the bottom side. -/
private def orient (s : Fin 6) : Plane → Plane := match s with
  | 0 | 4 => id
  | 1 => reflectX
  | 2 => reflectY
  | 3 => reflectXY
  | 5 => Prod.swap

private theorem orient_involutive (s : Fin 6) : Function.Involutive (orient s) := by
  fin_cases s <;> intro z <;> simp [orient, reflectX, reflectY, reflectXY]

private theorem orient_preserving (s : Fin 6) :
    MeasurePreserving (orient s) volume volume := by
  let μ : Measure ℝ := volume
  have hflip : MeasurePreserving (fun x : ℝ => 1-x) μ μ := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hid : MeasurePreserving (id : ℝ → ℝ) μ μ := MeasurePreserving.id μ
  fin_cases s
  · exact MeasurePreserving.id volume
  · exact hflip.prod hid
  · exact hid.prod hflip
  · exact hflip.prod hflip
  · exact MeasurePreserving.id volume
  · exact Measure.measurePreserving_swap

private theorem cap_as_preimage (s : Fin 6) (u v : ℝ) :
    cap s u v = orient s ⁻¹' (if s.val < 4 then triangleCap u v else stripCap u v) := by
  have h := orient_involutive s
  fin_cases s <;> first
  | rfl
  | change _ '' _ = _
    simp only [orient, Nat.reduceLT, if_true, if_false] at h ⊢
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [Set.mem_preimage, h w] using hw
    · intro hz
      exact ⟨_, hz, h z⟩

private theorem cap_measurable (s : Fin 6) (u v : ℝ) : MeasurableSet (cap s u v) := by
  rw [cap_as_preimage]
  apply (orient_preserving s).measurable
  split
  · exact triangle_measurable _ _
  · exact strip_measurable _ _

private theorem cap_volume (s : Fin 6) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    volume (cap s u v) =
      ENNReal.ofReal (if s.val < 4 then u*v/2 else (u+v)/2) := by
  rw [cap_as_preimage]
  split
  · rw [(orient_preserving s).measure_preimage (triangle_measurable _ _).nullMeasurableSet]
    exact triangle_volume hu hv
  · rw [(orient_preserving s).measure_preimage (strip_measurable _ _).nullMeasurableSet]
    exact strip_volume hu hv

private theorem cap_mono (s : Fin 6) {u₁ u₂ v₁ v₂ : ℝ}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : cap s u₁ v₁ ⊆ cap s u₂ v₂ := by
  simp only [cap_as_preimage]
  apply preimage_mono
  split
  · rintro z ⟨hz, hu₁, hv₁, hineq⟩
    have hu₂ := hu₁.trans_le hu
    have hv₂ := hv₁.trans_le hv
    have hscaled : z.1/u₁ + z.2/v₁ ≤ 1 := by
      apply (mul_le_mul_iff_left₀ (mul_pos hu₁ hv₁)).mp
      field_simp
      nlinarith
    have hx := div_le_div_of_nonneg_left hz.1.1 hu₁ hu
    have hy := div_le_div_of_nonneg_left hz.2.1 hv₁ hv
    refine ⟨hz, hu₂, hv₂, ?_⟩
    have hb := (mul_le_mul_iff_left₀ (mul_pos hu₂ hv₂)).mpr
      ((add_le_add hx hy).trans hscaled)
    field_simp at hb
    nlinarith
  · rintro z ⟨hz, hineq⟩
    exact ⟨hz, hineq.trans (add_le_add
      (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hz.1.2))
      (mul_le_mul_of_nonneg_left hv hz.1.1))⟩

private theorem cap_error (s : Fin 6) {u v u' v' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) :
    volume.real (cap s u v ∆ cap s u' v') ≤ (|u-u'|+|v-v'|)/2 := by
  let l := cap s (min u u') (min v v')
  let h := cap s (max u u') (max v v')
  have ha : l ⊆ cap s u v := cap_mono _ (min_le_left _ _) (min_le_left _ _)
  have hb : l ⊆ cap s u' v' := cap_mono _ (min_le_right _ _) (min_le_right _ _)
  have hA : cap s u v ⊆ h := cap_mono _ (le_max_left _ _) (le_max_left _ _)
  have hB : cap s u' v' ⊆ h := cap_mono _ (le_max_right _ _) (le_max_right _ _)
  have hlu : min u u' ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min hu.1 hu'.1, (min_le_left _ _).trans hu.2⟩
  have hlv : min v v' ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min hv.1 hv'.1, (min_le_left _ _).trans hv.2⟩
  have hhu : max u u' ∈ Icc (0 : ℝ) 1 :=
    ⟨hu.1.trans (le_max_left _ _), max_le hu.2 hu'.2⟩
  have hhv : max v v' ∈ Icc (0 : ℝ) 1 :=
    ⟨hv.1.trans (le_max_left _ _), max_le hv.2 hv'.2⟩
  have hfin : volume h ≠ ∞ := by dsimp [h]; rw [cap_volume _ hhu hhv]; exact ENNReal.ofReal_ne_top
  have hsub : cap s u v ∆ cap s u' v' ⊆ h \ l := by
    intro z hz
    rcases mem_symmDiff.mp hz with hz | hz
    · exact ⟨hA hz.1, fun hl => hz.2 (hb hl)⟩
    · exact ⟨hB hz.1, fun hl => hz.2 (ha hl)⟩
  apply (measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hfin)).trans
  rw [measureReal_sdiff (ha.trans hA) (cap_measurable _ _ _) hfin]
  dsimp only [h, l, measureReal_def]
  rw [cap_volume _ hhu hhv, cap_volume _ hlu hlv]
  have du : max u u' - min u u' = |u-u'| := by
    rcases le_total u u' with hu | hu
    · rw [max_eq_right hu, min_eq_left hu, abs_of_nonpos (sub_nonpos.mpr hu)]
      ring
    · rw [max_eq_left hu, min_eq_right hu, abs_of_nonneg (sub_nonneg.mpr hu)]
  have dv : max v v' - min v v' = |v-v'| := by
    rcases le_total v v' with hv | hv
    · rw [max_eq_right hv, min_eq_left hv, abs_of_nonpos (sub_nonpos.mpr hv)]
      ring
    · rw [max_eq_left hv, min_eq_right hv, abs_of_nonneg (sub_nonneg.mpr hv)]
  rw [← du, ← dv]
  split
  · rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hhu.1 hhv.1) (by norm_num)),
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hlu.1 hlv.1) (by norm_num))]
    have p := mul_nonneg (sub_nonneg.mpr hhv.2)
      (sub_nonneg.mpr (min_le_max : min u u' ≤ max u u'))
    have q := mul_nonneg (sub_nonneg.mpr hlu.2)
      (sub_nonneg.mpr (min_le_max : min v v' ≤ max v v'))
    nlinarith
  · rw [ENNReal.toReal_ofReal (div_nonneg (add_nonneg hhu.1 hhv.1) (by norm_num)),
      ENNReal.toReal_ofReal (div_nonneg (add_nonneg hlu.1 hlv.1) (by norm_num))]
    linarith

private def endpointCube (n : ℕ) : Set (Ends n) :=
  (Set.univ.pi fun _ => Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ => Icc (0 : ℝ) 1)

private theorem cell_subset_box {n : ℕ} (s : Fin n → Fin 6) (e : Ends n)
    (b : Fin n → Bool) : cell s e b ⊆ box := fun _ h => h.1

private theorem cell_ne_top {n : ℕ} (s : Fin n → Fin 6) (e : Ends n)
    (b : Fin n → Bool) : volume (cell s e b) ≠ ∞ :=
  measure_ne_top_of_subset (cell_subset_box s e b) (by rw [box_volume]; exact ENNReal.one_ne_top)

private theorem cells_change_only_on_cuts {n : ℕ} (s : Fin n → Fin 6)
    (e e' : Ends n) (b : Fin n → Bool) :
    cell s e b \ cell s e' b ⊆
      ⋃ i, cap (s i) (e.1 i) (e.2 i) ∆ cap (s i) (e'.1 i) (e'.2 i) := by
  intro z hz
  by_contra hn
  apply hz.2
  refine ⟨hz.1.1, fun i => ?_⟩
  have eq : z ∈ cap (s i) (e.1 i) (e.2 i) ↔ z ∈ cap (s i) (e'.1 i) (e'.2 i) := by
    have nh : z ∉ cap (s i) (e.1 i) (e.2 i) ∆ cap (s i) (e'.1 i) (e'.2 i) :=
      fun h => hn (mem_iUnion.mpr ⟨i,h⟩)
    simp only [mem_symmDiff, not_or, not_and_or, not_not] at nh
    tauto
  exact eq.symm.trans (hz.1.2 i)

private theorem largest_one_sided {n : ℕ} (s : Fin n → Fin 6)
    {e e' : Ends n} (he : e ∈ endpointCube n) (he' : e' ∈ endpointCube n) :
    largest s e ≤ largest s e' + ∑ i, (|e.1 i-e'.1 i|+|e.2 i-e'.2 i|)/2 := by
  classical
  have use_endpoint {w : Ends n} (h : w ∈ endpointCube n) (i : Fin n) :
      w.1 i ∈ Icc (0 : ℝ) 1 ∧ w.2 i ∈ Icc (0 : ℝ) 1 :=
    ⟨h.1 i (mem_univ i), h.2 i (mem_univ i)⟩
  have hcut (i : Fin n) :
      volume.real (cap (s i) (e.1 i) (e.2 i) ∆ cap (s i) (e'.1 i) (e'.2 i)) ≤
        (|e.1 i-e'.1 i|+|e.2 i-e'.2 i|)/2 :=
    cap_error _ (use_endpoint he i).1 (use_endpoint he i).2
      (use_endpoint he' i).1 (use_endpoint he' i).2
  have hC {b : Fin n → Bool} :
      volume.real (cell s e b \ cell s e' b) ≤
        ∑ i, (|e.1 i-e'.1 i|+|e.2 i-e'.2 i|)/2 := by
    let changeSet (i : Fin n) := cap (s i) (e.1 i) (e.2 i) ∆ cap (s i) (e'.1 i) (e'.2 i)
    have finite (i : Fin n) : volume (changeSet i) ≠ ∞ := by
      apply measure_symmDiff_ne_top
      · rw [cap_volume _ (use_endpoint he i).1 (use_endpoint he i).2]
        exact ENNReal.ofReal_ne_top
      · rw [cap_volume _ (use_endpoint he' i).1 (use_endpoint he' i).2]
        exact ENNReal.ofReal_ne_top
    have finiteAll : volume (⋃ i, changeSet i) ≠ ∞ := by
      simpa only [biUnion_univ] using
        (measure_biUnion_ne_top (μ := (volume : Measure Plane)) (f := changeSet)
          finite_univ (fun i _ => finite i))
    exact (measureReal_mono (cells_change_only_on_cuts s e e' b) finiteAll).trans
      ((measureReal_iUnion_fintype_le changeSet).trans (Finset.sum_le_sum fun i _ => hcut i))
  unfold largest
  rw [Finset.sup'_le_iff]
  intro b hb
  have h₁ := le_measureReal_sdiff (μ := (volume : Measure Plane))
    (s₁ := cell s e b) (cell_ne_top s e' b)
  have h₂ := Finset.le_sup' (fun b => volume.real (cell s e' b)) hb
  linarith [hC (b := b)]

private theorem largest_error {n : ℕ} (s : Fin n → Fin 6)
    {e e' : Ends n} (he : e ∈ endpointCube n) (he' : e' ∈ endpointCube n) :
    |largest s e - largest s e'| ≤ ∑ i, (|e.1 i-e'.1 i|+|e.2 i-e'.2 i|)/2 := by
  have h := largest_one_sided s he he'
  have h' := largest_one_sided s he' he
  simp only [abs_sub_comm (e'.1 _) (e.1 _), abs_sub_comm (e'.2 _) (e.2 _)] at h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem measurable_joint_cut {n : ℕ} (s : Fin 6) (i : Fin n) :
    MeasurableSet {p : Ends n × Plane | p.2 ∈ cap s (p.1.1 i) (p.1.2 i)} := by
  let z := fun p : Ends n × Plane => orient s p.2
  let u := fun p : Ends n × Plane => p.1.1 i
  let v := fun p : Ends n × Plane => p.1.2 i
  have hz : Measurable z := (orient_preserving s).measurable.comp measurable_snd
  have hu : Measurable u := (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hv : Measurable v := (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  simp only [cap_as_preimage, mem_preimage]
  by_cases hc : s.val < 4
  · simp only [if_pos hc]
    exact (box_measurable.preimage hz).inter
      ((measurableSet_lt measurable_const hu).inter
        ((measurableSet_lt measurable_const hv).inter
          (measurableSet_le ((hv.mul (measurable_fst.comp hz)).add
            (hu.mul (measurable_snd.comp hz))) (hu.mul hv))))
  · simp only [if_neg hc]
    exact (box_measurable.preimage hz).inter
      (measurableSet_le (measurable_snd.comp hz)
        (((measurable_const.sub (measurable_fst.comp hz)).mul hu).add
          ((measurable_fst.comp hz).mul hv)))

private theorem measurable_largest {n : ℕ} (s : Fin n → Fin 6) : Measurable (largest s) := by
  classical
  have heq : largest s = (Finset.univ : Finset (Fin n → Bool)).sup' Finset.univ_nonempty
      (fun b e => volume.real (cell s e b)) := by
    funext e
    rw [Finset.sup'_apply]
    rfl
  rw [heq]
  apply Finset.measurable_sup' _ _
  intro b _
  let joint : Set (Ends n × Plane) := {p | p.2 ∈ cell s p.1 b}
  have hJoint : MeasurableSet joint := by
    change MeasurableSet (Prod.snd ⁻¹' box ∩
      {p : Ends n × Plane | ∀ i, p.2 ∈ cap (s i) (p.1.1 i) (p.1.2 i) ↔ b i = true})
    rw [Set.ofPred_forall]
    refine (box_measurable.preimage measurable_snd).inter (MeasurableSet.iInter fun i => ?_)
    cases h : b i with
    | false =>
      simp only [Bool.false_eq_true, iff_false]
      change MeasurableSet {p : Ends n × Plane | p.2 ∈ cap (s i) (p.1.1 i) (p.1.2 i)}ᶜ
      exact (measurable_joint_cut (s i) i).compl
    | true => simpa only [h, eq_self, iff_true] using measurable_joint_cut (s i) i
  exact (measurable_measure_prodMk_left (ν := volume) hJoint).ennreal_toReal

private theorem largest_mem_unit {n : ℕ} (s : Fin n → Fin 6) (e : Ends n) :
    largest s e ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold largest
  constructor
  · have h := Finset.le_sup' (fun b => volume.real (cell s e b))
      (Finset.mem_univ (fun _ : Fin n => false))
    exact measureReal_nonneg.trans h
  · rw [Finset.sup'_le_iff]
    intro b _
    refine (measureReal_mono (cell_subset_box s e b) (by rw [box_volume]; exact ENNReal.one_ne_top)).trans ?_
    simp [measureReal_def, box_volume]

private def gridInterval {m : ℕ} (j : Fin m) : Set ℝ :=
  Ico ((j.val : ℝ)/m) ((j.val+1 : ℝ)/m)

private def gridBox {n m : ℕ} (j : (Fin n → Fin m) × (Fin n → Fin m)) : Set (Ends n) :=
  (Set.univ.pi fun i => gridInterval (j.1 i)) ×ˢ (Set.univ.pi fun i => gridInterval (j.2 i))

private def gridPoint {n m : ℕ} (j : (Fin n → Fin m) × (Fin n → Fin m)) : Ends n :=
  (fun i => S_mo_283979.midpoint (j.1 i),fun i => S_mo_283979.midpoint (j.2 i))

private theorem gridInterval_subset {m : ℕ} (j : Fin m) :
    gridInterval j ⊆ Icc (0 : ℝ) 1 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have h : (j.val+1 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  intro x hx
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hm.le).trans hx.1,
    hx.2.le.trans ((div_le_iff₀ hm).mpr (by simpa using h))⟩

private theorem gridBox_subset {n m : ℕ} (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    gridBox j ⊆ endpointCube n := by
  intro e he
  exact ⟨fun i hi => gridInterval_subset _ (he.1 i hi),
    fun i hi => gridInterval_subset _ (he.2 i hi)⟩

private theorem midpoint_in_interval {m : ℕ} (j : Fin m) : S_mo_283979.midpoint j ∈ gridInterval j := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  unfold S_mo_283979.midpoint gridInterval
  exact ⟨(div_le_div_iff_of_pos_right hm).mpr (by linarith),
    (div_lt_div_iff_of_pos_right hm).mpr (by linarith)⟩

private theorem gridPoint_mem {n m : ℕ} (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    gridPoint j ∈ endpointCube n :=
  gridBox_subset j ⟨fun i _ => midpoint_in_interval (j.1 i),
    fun i _ => midpoint_in_interval (j.2 i)⟩

private theorem midpoint_dist {m : ℕ} (j : Fin m) {x : ℝ} (hx : x ∈ gridInterval j) :
    |S_mo_283979.midpoint j-x| ≤ 1/(2*(m:ℝ)) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hlo := hx.1
  have hhi := hx.2.le
  change (j.val : ℝ)/m ≤ x at hlo
  change x ≤ (j.val+1 : ℝ)/m at hhi
  unfold S_mo_283979.midpoint
  rw [abs_le]
  have h : (1 : ℝ)/(2*(m:ℝ)) = (1/2)/(m:ℝ) := by ring
  rw [h, add_div]
  constructor <;> linarith [show ((j.val : ℝ)+1)/(m:ℝ) =
    (j.val : ℝ)/m + 2*((1/2)/(m:ℝ)) by ring]

private theorem gridBox_measurable {n m : ℕ} (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    MeasurableSet (gridBox j) :=
  (MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)).prod
    (MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico))

private theorem gridBox_disjoint (n m : ℕ) :
    Pairwise (fun j k : (Fin n → Fin m) × (Fin n → Fin m) => Disjoint (gridBox j) (gridBox k)) := by
  classical
  have unique {i j : Fin m} {x : ℝ} (hi : x ∈ gridInterval i) (hj : x ∈ gridInterval j) :
      i = j := by
    have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    have hlt {a b : Fin m} (hab : a < b) (ha : x ∈ gridInterval a)
        (hb : x ∈ gridInterval b) : False := by
      have hab' : (a.val+1 : ℝ) ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hab
      exact (not_lt_of_ge hb.1)
        (ha.2.trans_le ((div_le_div_iff_of_pos_right hm).mpr hab'))
    rcases lt_trichotomy i j with h | h | h
    · exact (hlt h hi hj).elim
    · exact h
    · exact (hlt h hj hi).elim
  intro j k hne
  refine disjoint_left.mpr fun e hj hk => hne ?_
  exact Prod.ext (funext fun i => unique (hj.1 i (mem_univ i)) (hk.1 i (mem_univ i)))
    (funext fun i => unique (hj.2 i (mem_univ i)) (hk.2 i (mem_univ i)))

private theorem real_grid_mass {n m : ℕ} (hm : 0 < m)
    (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    (cubeLaw n).real (gridBox j) = 1 / (m:ℝ) ^ (2*n) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hμ (k : Fin m) : (volume.restrict (Icc (0:ℝ) 1)) (gridInterval k) =
      ENNReal.ofReal ((m:ℝ)⁻¹) := by
    rw [Measure.restrict_apply (show MeasurableSet (gridInterval k) from measurableSet_Ico),
      inter_eq_left.mpr (gridInterval_subset k)]
    unfold gridInterval
    rw [Real.volume_Ico]
    congr 1
    ring
  rw [measureReal_def]
  unfold cubeLaw gridBox
  rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp_rw [hμ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add]
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hmR.le),
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hmR.le) _)]
  rw [two_mul, inv_pow, one_div]

private theorem cube_probability (n : ℕ) : IsProbabilityMeasure (cubeLaw n) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  change IsProbabilityMeasure ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ))
  infer_instance

private theorem midpoint_error {n m : ℕ} (hm : 0 < m) (s : Fin n → Fin 6) :
    |midpointAverage n m (largest s) - ∫ e, largest s e ∂cubeLaw n| ≤
      (n:ℝ)/(2*(m:ℝ)) := by
  classical
  let J := (Fin n → Fin m) × (Fin n → Fin m)
  let μ := cubeLaw n
  let G := fun j : J => gridBox j
  let f := largest s
  let B : ℝ := n/(2*(m:ℝ))
  have : IsProbabilityMeasure μ := cube_probability n
  have hfi : Integrable f μ := Integrable.of_mem_Icc 0 1
    (measurable_largest s).aemeasurable (Eventually.of_forall (largest_mem_unit s))
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hden : 0 < (m:ℝ)^(2*n) := pow_pos hmR _
  have hcard : (Fintype.card J : ℝ) = (m:ℝ)^(2*n) := by
    simp [J, Fintype.card_prod, two_mul, pow_add]
  have hmass (j : J) : μ.real (G j) = 1/(m:ℝ)^(2*n) := real_grid_mass hm j
  have hsum : ∑ j : J, μ.real (G j) = 1 := by
    simp only [hmass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  have hmeas : ∀ j : J, MeasurableSet (G j) := gridBox_measurable
  have hd : Pairwise (fun j k : J => Disjoint (G j) (G k)) := gridBox_disjoint n m
  have hfull : μ.real (⋃ j, G j) = 1 := by
    have hG : (⋃ j ∈ (Finset.univ : Finset J), G j) = ⋃ j, G j := by
      ext e
      simp
    rw [← hsum, ← hG]
    exact measureReal_biUnion_finset (μ := μ) (f := G)
      (fun i _ j _ h => hd h) (fun j _ => hmeas j) (fun j _ => measure_ne_top μ (G j))
  have ha : (⋃ j, G j) =ᵐ[μ] univ := by
    apply ae_eq_univ.mpr
    have hfull' : μ (⋃ j, G j) = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      change ENNReal.ofReal (μ.real (⋃ j, G j)) = 1
      simp [hfull]
    rw [measure_compl (MeasurableSet.iUnion hmeas) (measure_ne_top μ _), hfull', measure_univ,
      tsub_self]
  have hsplit : (∫ e, f e ∂μ) = ∑ j : J, ∫ e in G j, f e ∂μ := by
    rw [← setIntegral_univ (μ := μ), ← setIntegral_congr_set ha]
    exact integral_iUnion_fintype hmeas hd (fun _ => hfi.integrableOn)
  have hmid : midpointAverage n m f = ∑ j : J, ∫ _ in G j, f (gridPoint j) ∂μ := by
    simp only [midpointAverage, J, setIntegral_const, smul_eq_mul, hmass, gridPoint,
      one_mul, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hmid, hsplit, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j : J, B * μ.real (G j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← integral_sub (integrable_const _) (hfi.integrableOn (s := G j))]
      rw [← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun e he => ?_
      rw [Real.norm_eq_abs]
      apply (largest_error s (gridPoint_mem j) (gridBox_subset j he)).trans
      have hh : ∀ i, (|S_mo_283979.midpoint (j.1 i)-e.1 i|+|S_mo_283979.midpoint (j.2 i)-e.2 i|)/2 ≤
          1/(2*(m:ℝ)) :=
        fun i => by linarith [midpoint_dist (j.1 i) (he.1 i (mem_univ i)),
          midpoint_dist (j.2 i) (he.2 i (mem_univ i))]
      calc
        _ ≤ ∑ _ : Fin n, 1/(2*(m:ℝ)) := Finset.sum_le_sum fun i _ => hh i
        _ = B := by simp [B, div_eq_mul_inv]
    _ = B := by rw [← Finset.mul_sum, hsum, mul_one]

private theorem grid_error (n m : ℕ) (hm : 0 < m) :
    |gridLargest n m - expectedLargest n| ≤ (n:ℝ)/(2*(m:ℝ)) := by
  let B : ℝ := n/(2*(m:ℝ))
  have hp : 0 < (6:ℝ)^n := by positivity
  unfold gridLargest expectedLargest
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n → Fin 6, B := Finset.sum_le_sum fun s _ => midpoint_error hm s
    _ = _ := by simp [B, mul_comm]

theorem result : type_of% @OMA.S_mo_283979.main := by
  intro n
  refine ⟨?_, fun m hm => grid_error n m hm⟩
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (g := fun m : ℕ => (n:ℝ)/(2*(m:ℝ)))
  · convert tendsto_const_div_atTop_nhds_zero_nat ((n:ℝ)/2) using 1
    ext m
    ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    simpa [Real.dist_eq] using grid_error n m hm

end OMA.RandomSquare

theorem OMA.solution : type_of% @OMA.S_mo_283979.main := OMA.RandomSquare.result
