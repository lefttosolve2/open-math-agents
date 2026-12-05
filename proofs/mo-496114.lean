import OMAStatements.S_mo_496114
import Mathlib

/-
Disproof (k = 1).  M is the torus T = (R/Z)^2, written as functions Fin 1 × Bool → R/Z, with the
atlas of all local inverses ch a of the covering projection proj : E 1 → T (ch a inverts proj on
the open unit square with lower corner a).  Lemma key: near any z₀ with proj z₀ in the source of
ch a, the map ch a ∘ proj is the translation z ↦ z + (ch a (proj z₀) - z₀).  Hence transition maps
are local translations (symplectic), the curve cur t = proj (t/8, 0) is smooth and non-constant,
and for 0 < r ≤ 1/4 the map proj ∘ sqz r, where sqz r (x, y) = (x / (4r), 4r y) is linear and
area preserving, is a symplectic ball of radius r whose image contains the whole curve.  Its
volume is at most (2r)^2, so coverSums contains a number ≤ 2r for every small r, while all its
elements are ≥ 0: the infimum is not positive.
-/

namespace OMA.Aux496114

open OMA.S_mo_496114 Set Filter Topology
open scoped Manifold ContDiff

/-- The torus. -/
abbrev T : Type := Fin 1 × Bool → UnitAddCircle

/-- The covering projection. -/
def proj (z : E 1) : T := fun i => (z i : UnitAddCircle)

/-- Charts: local inverses of the projection. -/
noncomputable def ch (a : E 1) : OpenPartialHomeomorph T (E 1) :=
  (OpenPartialHomeomorph.pi fun i => AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).symm

lemma ch_symm_apply (a z : E 1) : (ch a).symm z = proj z := rfl

lemma ch_target (a : E 1) : (ch a).target = Set.pi univ fun i => Ioo (a i) (a i + 1) := rfl

lemma proj_add (z w : E 1) : proj (z + w) = proj z + proj w := rfl

lemma proj_sub (z w : E 1) : proj (z - w) = proj z - proj w := rfl

lemma continuous_proj : Continuous proj :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

lemma key (a z₀ : E 1) (h : proj z₀ ∈ (ch a).source) :
    ∀ᶠ z in 𝓝 z₀, ch a (proj z) = z + (ch a (proj z₀) - z₀) := by
  have hw : ch a (proj z₀) ∈ (ch a).target := (ch a).map_source h
  have hpw : proj (ch a (proj z₀)) = proj z₀ := (ch a).left_inv h
  have hc : Continuous fun z : E 1 => z + (ch a (proj z₀) - z₀) := by fun_prop
  have hev : ∀ᶠ z in 𝓝 z₀, z + (ch a (proj z₀) - z₀) ∈ (ch a).target := by
    refine hc.continuousAt.eventually_mem ((ch a).open_target.mem_nhds ?_)
    simpa using hw
  filter_upwards [hev] with z hz
  have h1 : proj (z + (ch a (proj z₀) - z₀)) = proj z := by
    rw [proj_add, proj_sub, hpw]; simp
  have h2 := (ch a).right_inv hz
  rw [ch_symm_apply, h1] at h2
  exact h2

noncomputable instance instCS : ChartedSpace (E 1) T where
  atlas := Set.range ch
  chartAt x := ch (fun i => (x i).out - 1 / 2)
  mem_chart_source x := by
    have hx : proj (fun i => (x i).out) = x := by
      funext i
      exact QuotientAddGroup.out_eq' (x i)
    have hm : (fun i => (x i).out) ∈ (ch (fun i => (x i).out - 1 / 2)).target := by
      rw [ch_target]
      intro i _
      show (x i).out - 1 / 2 < (x i).out ∧ (x i).out < (x i).out - 1 / 2 + 1
      constructor <;> linarith
    have := (ch (fun i => (x i).out - 1 / 2)).symm.map_source hm
    rw [ch_symm_apply, hx] at this
    exact this
  chart_mem_atlas x := Set.mem_range_self _

/-- A function locally equal to a continuous linear map plus a constant. -/
lemma affine_germ {f : E 1 → E 1} {x δ : E 1} (L : E 1 →L[ℝ] E 1)
    (h : ∀ᶠ z in 𝓝 x, f z = L z + δ) :
    ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x = L := by
  have h' : f =ᶠ[𝓝 x] fun z => L z + δ := h
  constructor
  · have : ContDiffAt ℝ ∞ (fun z => L z + δ) x := (L.contDiff.add contDiff_const).contDiffAt
    exact this.congr_of_eventuallyEq h'
  · rw [h'.fderiv_eq]
    have : HasFDerivAt (fun z => L z + δ) L x := L.hasFDerivAt.add_const δ
    exact this.fderiv

lemma transition : ∀ e ∈ atlas (E 1) T, ∀ e' ∈ atlas (E 1) T,
    IsSymplecticOn (fun x => e' (e.symm x)) (e.symm.trans e').source := by
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
  have hk : ∀ x ∈ ((ch a).symm.trans (ch a')).source,
      ContDiffAt ℝ ∞ (fun x => ch a' ((ch a).symm x)) x ∧
      fderiv ℝ (fun x => ch a' ((ch a).symm x)) x = ContinuousLinearMap.id ℝ (E 1) := by
    intro x hx
    have hx2 : proj x ∈ (ch a').source := hx.2
    apply affine_germ
    filter_upwards [key a' x hx2] with z hz
    simpa [ch_symm_apply] using hz
  refine ⟨fun x hx => (hk x hx).1.contDiffWithinAt, fun x hx u v => ?_⟩
  rw [(hk x hx).2]; rfl

/-- The lifted curve. -/
noncomputable def gam (t : ℝ) : E 1 := fun i => if i.2 then 0 else t / 8

/-- The curve. -/
noncomputable def cur (t : ℝ) : T := proj (gam t)

lemma contDiff_gam : ContDiff ℝ ∞ gam := by
  rw [contDiff_pi]
  intro i
  unfold gam
  split_ifs <;> fun_prop

lemma cur_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E 1) ∞ cur (Icc 0 1) := by
  intro t _
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff]
  refine ⟨(continuous_proj.comp contDiff_gam.continuous).continuousAt, ?_⟩
  simp only [mfld_simps]
  rw [contDiffWithinAt_univ]
  obtain ⟨a, ha⟩ := chart_mem_atlas (E 1) (cur t)
  rw [← ha]
  have hk := key a (gam t) (by rw [ha]; exact mem_chart_source (E 1) (cur t))
  have hk2 : ∀ᶠ s in 𝓝 t, (ch a ∘ cur) s = gam s + (ch a (proj (gam t)) - gam t) :=
    contDiff_gam.continuous.continuousAt.eventually hk
  exact ((contDiff_gam.add contDiff_const).contDiffAt).congr_of_eventuallyEq hk2

lemma proj_inj {x y : E 1} (hx : ∀ i, |x i| < 1 / 2) (hy : ∀ i, |y i| < 1 / 2)
    (h : proj x = proj y) : x = y := by
  have hbox : ∀ z : E 1, (∀ i, |z i| < 1 / 2) → z ∈ (ch (fun _ => -1 / 2)).symm.source := by
    intro z hz
    show z ∈ (ch (fun _ => -1 / 2)).target
    rw [ch_target]
    intro i _
    have := abs_lt.mp (hz i)
    show -1 / 2 < z i ∧ z i < -1 / 2 + 1
    constructor <;> linarith [this.1, this.2]
  exact (ch (fun _ => -1 / 2)).symm.injOn (hbox x hx) (hbox y hy) h

lemma cur_nonconst : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, cur s ≠ cur t := by
  refine ⟨0, by simp, 1, by simp, fun h => ?_⟩
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, |gam t i| < 1 / 2 := by
    intro t ht i
    unfold gam
    split_ifs
    · norm_num
    · rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have := congrFun (proj_inj (hb 0 (by simp)) (hb 1 (by simp)) h) (0, false)
  simp [gam] at this

/-- The squeezing map. -/
noncomputable def sqz (r : ℝ) : E 1 →L[ℝ] E 1 :=
  ContinuousLinearMap.pi fun i =>
    (if i.2 then 4 * r else (4 * r)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i

lemma sqz_apply (r : ℝ) (z : E 1) (i : Fin 1 × Bool) :
    sqz r z i = (if i.2 then 4 * r else (4 * r)⁻¹) * z i := rfl

lemma form_sqz {r : ℝ} (hr : r ≠ 0) (u v : E 1) : form (sqz r u) (sqz r v) = form u v := by
  simp only [form, sqz_apply, Finset.univ_unique, Finset.sum_singleton]
  simp
  field_simp

lemma abs_lt_of_mem_ball {r : ℝ} (hr : 0 < r) {x : E 1} (hx : x ∈ stdBall 1 r)
    (i : Fin 1 × Bool) : |x i| < r := by
  have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt h1 hx) hr.le

lemma sqz_box {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) {x : E 1} (hx : x ∈ stdBall 1 r)
    (i : Fin 1 × Bool) : |sqz r x i| < 1 / 2 := by
  have h := abs_lt.mp (abs_lt_of_mem_ball hr hx i)
  rw [sqz_apply, abs_lt]
  split_ifs
  · constructor <;> nlinarith [h.1, h.2]
  · have e : (4 * r)⁻¹ * x i = x i / (4 * r) := by ring
    rw [e, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith [h.1, h.2]

lemma sqz_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (sqz r) := by
  intro x y h
  funext i
  have := congrFun h i
  rw [sqz_apply, sqz_apply] at this
  split_ifs at this
  · exact mul_left_cancel₀ (by positivity) this
  · exact mul_left_cancel₀ (by positivity) this

lemma isBall {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) :
    IsSymplecticBall (k := 1) (M := T) r (fun x => proj (sqz r x)) := by
  refine ⟨hr, ?_, (continuous_proj.comp (sqz r).continuous).continuousOn, ?_⟩
  · intro x hx y hy h
    exact sqz_injective hr.ne' (proj_inj (sqz_box hr hr4 hx) (sqz_box hr hr4 hy) h)
  · rintro _ ⟨a, rfl⟩
    have hk : ∀ x ∈ stdBall 1 r ∩ (fun x => proj (sqz r x)) ⁻¹' (ch a).source,
        ContDiffAt ℝ ∞ (fun x => ch a (proj (sqz r x))) x ∧
        fderiv ℝ (fun x => ch a (proj (sqz r x))) x = sqz r := by
      intro x hx
      apply affine_germ
      exact (sqz r).continuous.continuousAt.eventually (key a (sqz r x) hx.2)
    refine ⟨fun x hx => (hk x hx).1.contDiffWithinAt, fun x hx u v => ?_⟩
    rw [(hk x hx).2]
    exact form_sqz hr.ne' u v

lemma vol_le {r : ℝ} (hr : 0 < r) :
    (MeasureTheory.volume (stdBall 1 r)).toReal ^ ((2 * ((1 : ℕ) : ℝ))⁻¹) ≤ 2 * r := by
  have hsub : stdBall 1 r ⊆ Set.Icc (fun _ => -r) (fun _ => r) := by
    intro x hx
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
    exact ⟨fun i => (abs_lt.mp (abs_lt_of_mem_ball hr hx i)).1.le,
      fun i => (abs_lt.mp (abs_lt_of_mem_ball hr hx i)).2.le⟩
  have hv : MeasureTheory.volume (Set.Icc (fun _ : Fin 1 × Bool => -r) (fun _ => r)) =
      ENNReal.ofReal ((2 * r) ^ 2) := by
    rw [Real.volume_Icc_pi]
    simp [Finset.prod_const]
    rw [ENNReal.ofReal_pow (by positivity), two_mul]
  have h1 : (MeasureTheory.volume (stdBall 1 r)).toReal ≤ (2 * r) ^ 2 := by
    have := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [hv] at this
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  have e : ((2 : ℝ) * ((1 : ℕ) : ℝ))⁻¹ = ((2 : ℕ) : ℝ)⁻¹ := by norm_num
  calc (MeasureTheory.volume (stdBall 1 r)).toReal ^ ((2 * ((1 : ℕ) : ℝ))⁻¹)
      ≤ ((2 * r) ^ 2) ^ ((2 * ((1 : ℕ) : ℝ))⁻¹) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg h1 (by norm_num)
    _ = 2 * r := by
        rw [e, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]

lemma mem_coverSums {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) :
    (MeasureTheory.volume (stdBall 1 r)).toReal ^ ((2 * ((1 : ℕ) : ℝ))⁻¹) ∈ coverSums 1 cur := by
  refine ⟨1, fun _ => r, fun _ x => proj (sqz r x), fun _ => isBall hr hr4, ?_, by simp⟩
  rintro _ ⟨t, ht, rfl⟩
  refine Set.mem_iUnion.mpr ⟨0, fun i => if i.2 then 0 else t * r / 2, ?_, ?_⟩
  · show ∑ j : Fin 1 × Bool, (if j.2 then (0 : ℝ) else t * r / 2) ^ 2 < r ^ 2
    rw [Fintype.sum_prod_type]
    simp
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hr2 : 0 < r ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ht2 hr2.le]
  · show proj (sqz r _) = proj (gam t)
    congr 1
    funext i
    rw [sqz_apply]
    unfold gam
    split_ifs
    · simp
    · field_simp
      ring

end OMA.Aux496114

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496114.main) := by
  intro h
  have hpos := h 1 one_pos OMA.Aux496114.T OMA.Aux496114.transition OMA.Aux496114.cur
    OMA.Aux496114.cur_smooth OMA.Aux496114.cur_nonconst
  have hbdd : BddBelow (OMA.S_mo_496114.coverSums 1 OMA.Aux496114.cur) := ⟨0, by
    rintro L ⟨N, r, φ, -, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg ENNReal.toReal_nonneg _⟩
  have hr : 0 < min (1 / 4) (sInf (OMA.S_mo_496114.coverSums 1 OMA.Aux496114.cur) / 4) :=
    lt_min (by norm_num) (by linarith)
  have h1 := csInf_le hbdd (OMA.Aux496114.mem_coverSums hr (min_le_left _ _))
  have h2 := OMA.Aux496114.vol_le hr
  have h3 : min (1 / 4) (sInf (OMA.S_mo_496114.coverSums 1 OMA.Aux496114.cur) / 4) ≤
      sInf (OMA.S_mo_496114.coverSums 1 OMA.Aux496114.cur) / 4 := min_le_right _ _
  linarith
