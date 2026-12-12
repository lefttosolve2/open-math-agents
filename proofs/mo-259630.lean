import OMAStatements.S_mo_259630
import Mathlib

/-!
# Two independent validated brackets by opposite exits

An excursion above a threshold with positive acceleration cannot come back.
Otherwise at an interior maximum the derivative vanishes, and the mean
value theorem twice on a short interval to the right contradicts this.
Apply this to both signed errors from the square root. The open sets of
initial slopes escaping through the two sides are disjoint, so cannot
cover a bracket hitting both. The surviving shot never sees the cutoff.
-/

namespace OMA.S_mo_259630
open Set Filter Real
open scoped Topology

/-- A positive excursion beyond 1 cannot return through 1 if the
acceleration is strictly positive above that level. -/
lemma persists (f g h : ℝ → ℝ)
    (hc : ∀ t ≥ 4, ContinuousAt f t)
    (hg : ∀ t > 4, HasDerivAt f (g t) t)
    (hh : ∀ t > 4, HasDerivAt g (h t) t)
    (hpos : ∀ t > 4, 1 < f t → 0 < h t)
    (h0 : f 4 ≤ 1) {u w : ℝ} (hu : 4 ≤ u) (huw : u ≤ w) (fu : 1 < f u) : 1 < f w := by
  by_contra! hw
  have cf : ContinuousOn f (Icc 4 w) := fun t ht => (hc t ht.1).continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu,huw⟩ cf
  have hfx := fu.trans_le (hm (mem_Icc.mpr ⟨hu,huw⟩))
  have hl : 4 < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact hfx.not_ge h0)
  have hr : x < w := lt_of_le_of_ne hx.2 (by rintro rfl; exact hfx.not_ge hw)
  have gz := (hm.isLocalMax (Icc_mem_nhds hl hr)).hasDerivAt_eq_zero (hg x hl)
  have hn : Ioo 4 w ∩ {t | 1 < f t} ∈ 𝓝 x :=
    inter_mem (Ioo_mem_nhds hl hr) ((hc x hl.le) (lt_mem_nhds hfx))
  obtain ⟨l,r,hx',sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  let b := (x+r)/2
  have xb : x < b := by unfold b; linarith [hx'.2]
  have hb (y) (hy : y ∈ Icc x b) : y ∈ Ioo 4 w ∩ {t | 1 < f t} := by
    apply sub
    exact ⟨hx'.1.trans_le hy.1, hy.2.trans_lt (by unfold b; linarith [hx'.2])⟩
  have fb := hm (Ioo_subset_Icc_self (hb b (right_mem_Icc.mpr xb.le)).1)
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope f g xb
    (fun t ht => (hc t (hl.le.trans ht.1)).continuousWithinAt)
    (fun t ht => hg t (hl.trans ht.1))
  have hy' : g y ≤ 0 := ey.trans_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr fb) (sub_nonneg.mpr xb.le))
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope g h hy.1
    (fun t ht => (hh t (hl.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hh t (hl.trans ht.1))
  have zf := (hb z ⟨hz.1.le, (hz.2.trans hy.2).le⟩).2
  have hp := hpos z (hl.trans hz.1) zf
  exact hp.not_ge (ez.trans_le (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (sub_nonneg.mpr hy.1.le)))

end OMA.S_mo_259630

namespace OMA.S_mo_259630
open Set Filter Real
open scoped Topology
noncomputable section

def droot (x : ℝ) := (2 * √x)⁻¹
def ddroot (x : ℝ) := -(2 * droot x) / (2*√x)^2

lemma db (x : ℝ) (hx : 4 < x) : HasDerivAt Real.sqrt (droot x) x := by
  have h : 0 < x := by linarith
  simpa [droot,one_div] using! (hasDerivAt_id' x).sqrt h.ne'

lemma ddb (x : ℝ) (hx : 4 < x) : HasDerivAt droot (ddroot x) x := by
  have h : 0 < x := by linarith
  exact ((db x hx).const_mul 2).inv (by positivity)

lemma ddBounds (x : ℝ) (hx : 4 < x) : -1 ≤ ddroot x ∧ ddroot x ≤ 0 := by
  have h : 0 < x := by linarith
  have h1 : 2 ≤ √x := by
    rw [Real.le_sqrt (by norm_num) h.le]
    linarith
  have hd : 0 ≤ droot x := by unfold droot; positivity
  have hd' : droot x ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  unfold ddroot
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

lemma upper (t y : ℝ) (ht : 4 < t) (hy : 1 < y - √t) : 0 < force t y - ddroot t := by
  have hp : 0 < t := by linarith
  have sq := Real.sq_sqrt hp.le
  have z : √t + 1 ≤ min (t+1) (max 0 y) := le_min (by nlinarith [sq_nonneg (√t - 1)])
    (le_max_of_le_right (by linarith))
  unfold force
  rw [if_neg ht.not_ge]
  nlinarith [pow_le_pow_left₀ (by positivity) z 2, (ddBounds t ht).2, sqrt_nonneg t]

lemma lower (t y : ℝ) (ht : 4 < t) (hy : 1 < √t - y) : 0 < ddroot t - force t y := by
  have hp : 0 < t := by linarith
  have sq := Real.sq_sqrt hp.le
  have h1 : 2 ≤ √t := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have nz : 0 ≤ min (t+1) (max 0 y) := le_min (by positivity) (le_max_left _ _)
  have z : min (t+1) (max 0 y) ≤ √t - 1 :=
    min_le_of_right_le (max_le (by linarith) (by linarith))
  unfold force
  rw [if_neg ht.not_ge]
  nlinarith [pow_le_pow_left₀ nz z 2, (ddBounds t ht).1]

lemma distinct (y v : ℝ → ℝ) (h0 : |y 4 - √4| ≤ 1)
    (h : ∀ x ≥ 0, HasDerivAt y (v x) x ∧ HasDerivAt v (force x (y x)) x)
    {x z : ℝ} (hx : 4 ≤ x) (hz : 4 ≤ z) (lo : y x < √x - 1) (hi : √z + 1 < y z) : False := by
  rcases le_total x z with l|l
  · have bad := persists (fun t => √t - y t) (fun t => droot t - v t)
      (fun t => ddroot t - force t (y t))
      (fun t ht => Real.continuous_sqrt.continuousAt.sub (h t (by linarith)).1.continuousAt)
      (fun t ht => (db t ht).sub (h t (by linarith)).1)
      (fun t ht => (ddb t ht).sub (h t (by linarith)).2)
      (fun t ht => lower t _ ht) (by linarith [(abs_le.mp h0).1]) hx l (by linarith)
    linarith
  · have bad := persists (fun t => y t - √t) (fun t => v t - droot t)
      (fun t => force t (y t) - ddroot t)
      (fun t ht => (h t (by linarith)).1.continuousAt.sub Real.continuous_sqrt.continuousAt)
      (fun t ht => (h t (by linarith)).1.sub (db t ht))
      (fun t ht => (h t (by linarith)).2.sub (ddb t ht))
      (fun t ht => upper t _ ht) (abs_le.mp h0).2 hz l (by linarith)
    linarith

end
end OMA.S_mo_259630

open OMA.S_mo_259630 Set Filter Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_259630.main := by
  intro l r Y V hp lo hi
  let U := {a | ∃ t ≥ (4 : ℝ), Y a t < √t - 1}
  let W := {a | ∃ t ≥ (4 : ℝ), √t + 1 < Y a t}
  have ou : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨t,ht,h⟩
    exact Filter.mem_of_superset ((hp.1 t ht).continuousAt (gt_mem_nhds h))
      (fun z hz => ⟨t,ht,hz⟩)
  have ow : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨t,ht,h⟩
    exact Filter.mem_of_superset ((hp.1 t ht).continuousAt (lt_mem_nhds h))
      (fun z hz => ⟨t,ht,hz⟩)
  have inside : ∃ a ∈ Icc l r, a ∉ U ∪ W := by
    by_contra! h
    obtain ⟨a,ha,⟨x,hx,h1⟩,⟨z,hz,h2⟩⟩ :=
      isPreconnected_Icc U W ou ow (fun a ha => h a ha) lo hi
    exact distinct (Y a) (V a) (hp.2 a ha).2.2.1 (hp.2 a ha).2.2.2 hx hz h1 h2
  obtain ⟨a,ha,h⟩ := inside
  have band (x : ℝ) (hx : 4 ≤ x) : |Y a x - √x| ≤ 1 := by
    have h1 : ¬ Y a x < √x - 1 := fun b => h (Or.inl ⟨x,hx,b⟩)
    have h2 : ¬ √x + 1 < Y a x := fun b => h (Or.inr ⟨x,hx,b⟩)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨a0,v0,_,hs⟩ := hp.2 a ha
  refine ⟨a,ha,⟨a0,v0,?_,?_⟩,band,abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩⟩
  · intro x hx
    have he : force x (Y a x) = Y a x^2 - x := by
      unfold force
      split
      · rfl
      · rename_i q
        have h0 : 2 ≤ √x := (Real.le_sqrt (by norm_num) hx).mpr (by linarith)
        have b := abs_le.mp (band x (by linarith))
        rw [max_eq_right (by linarith : 0 ≤ Y a x),
          min_eq_right (by nlinarith [sq_sqrt hx] : Y a x ≤ x+1)]
    rw [← he]
    exact hs x hx
  · have lim := tendsto_sqrt_atTop.const_div_atTop (1:ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun x : ℝ => 1 - 1 / √x) (h := fun x : ℝ => 1 + 1 / √x)
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub lim)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add lim)
    · filter_upwards [eventually_ge_atTop 4] with x hx
      have p : 0 < x := by linarith
      field_simp
      linarith [(abs_le.mp (band x hx)).1]
    · filter_upwards [eventually_ge_atTop 4] with x hx
      have p : 0 < x := by linarith
      field_simp
      linarith [(abs_le.mp (band x hx)).2]
