import SliceMeasure
open Set Filter
open scoped Topology
namespace TriLower

noncomputable def sectionWidth (up : Bool) (a g x : ℝ) : ℝ :=
  if up then (if a ≤ x then max (a+g-x) 0 else 0) else (if x ≤ a then max (x-a+g) 0 else 0)

noncomputable def leftWidth (up : Bool) (a g h : ℝ) : ℝ :=
  if up then (if a < h then max (a+g-h) 0 else 0) else (if h ≤ a then max (h-a+g) 0 else 0)

noncomputable def rightWidth (up : Bool) (a g h : ℝ) : ℝ :=
  if up then (if a ≤ h then max (a+g-h) 0 else 0) else (if h < a then max (h-a+g) 0 else 0)

theorem sectionWidth_left (u : Bool) (a g h : ℝ) :
    Tendsto (sectionWidth u a g) (𝓝[<] h) (𝓝 (leftWidth u a g h)) := by
  have small : ∀ᶠ x in 𝓝[<] h, x<h := self_mem_nhdsWithin
  have con1 : Continuous (fun x : ℝ => max (a+g-x) 0) := by fun_prop
  have con2 : Continuous (fun x : ℝ => max (x-a+g) 0) := by fun_prop
  by_cases lt : a<h
  · have gt : ∀ᶠ x in 𝓝[<] h,a<x := (lt_mem_nhds lt).filter_mono nhdsWithin_le_nhds
    cases u
    · simp only [leftWidth, Bool.false_eq_true,if_false,not_le.mpr lt]
      apply tendsto_const_nhds.congr'
      filter_upwards [gt] with x hx
      simp [sectionWidth,not_le.mpr hx]
    · simp only [leftWidth,if_true,lt]
      apply con1.continuousAt.continuousWithinAt.tendsto.congr'
      filter_upwards [gt] with x hx
      simp [sectionWidth,hx.le]
  · cases u
    · simp only [leftWidth,Bool.false_eq_true,if_false,le_of_not_gt lt,if_true]
      apply con2.continuousAt.continuousWithinAt.tendsto.congr'
      filter_upwards [small] with x hx
      simp [sectionWidth,(hx.trans_le (le_of_not_gt lt)).le]
    · simp only [leftWidth,if_true,lt,if_false]
      apply tendsto_const_nhds.congr'
      filter_upwards [small] with x hx
      simp [sectionWidth,not_le.mpr (hx.trans_le (le_of_not_gt lt))]

theorem sectionWidth_right (u : Bool) (a g h : ℝ) :
    Tendsto (sectionWidth u a g) (𝓝[>] h) (𝓝 (rightWidth u a g h)) := by
  have large : ∀ᶠ x in 𝓝[>] h, h<x := self_mem_nhdsWithin
  have con1 : Continuous (fun x : ℝ => max (a+g-x) 0) := by fun_prop
  have con2 : Continuous (fun x : ℝ => max (x-a+g) 0) := by fun_prop
  by_cases lt : h<a
  · have low : ∀ᶠ x in 𝓝[>] h,x<a := (gt_mem_nhds lt).filter_mono nhdsWithin_le_nhds
    cases u
    · simp only [rightWidth,Bool.false_eq_true,if_false,lt,if_true]
      apply con2.continuousAt.continuousWithinAt.tendsto.congr'
      filter_upwards [low] with x hx
      simp [sectionWidth,hx.le]
    · simp only [rightWidth,if_true,not_le.mpr lt,if_false]
      apply tendsto_const_nhds.congr'
      filter_upwards [low] with x hx
      simp [sectionWidth,not_le.mpr hx]
  · cases u
    · simp only [rightWidth,Bool.false_eq_true,if_false,lt]
      apply tendsto_const_nhds.congr'
      filter_upwards [large] with x hx
      simp [sectionWidth,not_le.mpr ((le_of_not_gt lt).trans_lt hx)]
    · simp only [rightWidth,if_true,le_of_not_gt lt]
      apply con1.continuousAt.continuousWithinAt.tendsto.congr'
      filter_upwards [large] with x hx
      simp [sectionWidth,((le_of_not_gt lt).trans_lt hx).le]

theorem sectionWidth_jump (u : Bool) (a g h : ℝ) (hg : 0 ≤ g) :
    rightWidth u a g h - leftWidth u a g h = if a=h then (if u then g else -g) else 0 := by
  rcases lt_trichotomy a h with lt|rfl|lt
  · cases u <;> simp [rightWidth,leftWidth,lt,lt.le,lt.ne,not_lt.mpr lt.le,not_le.mpr lt]
  · cases u <;> simp [rightWidth,leftWidth,hg]
  · cases u <;> simp [rightWidth,leftWidth,lt,lt.le,lt.ne',not_lt.mpr lt.le,not_le.mpr lt]

private theorem finite_avoid {E : Set ℝ} (hE : E.Finite) (h : ℝ) :
    (∀ᶠ x in 𝓝[<] h, x ∉ E) ∧ ∀ᶠ x in 𝓝[>] h, x ∉ E := by
  have reg : ∀ᶠ x in 𝓝 h, x ∉ (E \ {h}) := (show (E \ {h}).Finite from hE.sdiff).isClosed.isOpen_compl.mem_nhds
    (show h ∈ (E \ {h})ᶜ by simp)
  constructor
  · filter_upwards [reg.filter_mono (nhdsWithin_le_nhds (s := Iio h)), self_mem_nhdsWithin] with x hx hlt
    exact fun he => hx ⟨he,ne_of_lt hlt⟩
  · filter_upwards [reg.filter_mono (nhdsWithin_le_nhds (s := Ioi h)), self_mem_nhdsWithin] with x hx hgt
    exact fun he => hx ⟨he,ne_of_gt hgt⟩

theorem width_balance_of_regular_sum {n : ℕ} (up : Fin n → Bool) (a g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i) {E : Set ℝ} (hE : E.Finite)
    (sum : ∀ x, x ∉ E → ∑ i, sectionWidth (up i) (a i) (g i) x = sectionWidth true 0 1 x)
    (h : ℝ) :
    (∑ i, if a i=h then (if up i then g i else -(g i)) else 0) = if h=0 then 1 else 0 := by
  have sl := tendsto_finsetSum Finset.univ (fun i _ => sectionWidth_left (up i) (a i) (g i) h)
  have sr := tendsto_finsetSum Finset.univ (fun i _ => sectionWidth_right (up i) (a i) (g i) h)
  have L := tendsto_nhds_unique (sl.congr' ((finite_avoid hE h).1.mono sum)) (sectionWidth_left true 0 1 h)
  have R := tendsto_nhds_unique (sr.congr' ((finite_avoid hE h).2.mono sum)) (sectionWidth_right true 0 1 h)
  calc
    _ = ∑ i,(rightWidth (up i) (a i) (g i) h-leftWidth (up i) (a i) (g i) h) := by
      apply Finset.sum_congr rfl
      exact fun i _ => (sectionWidth_jump _ _ _ _ (hg i)).symm
    _ = _ := by rw [Finset.sum_sub_distrib,R,L,sectionWidth_jump _ _ _ _ (by norm_num)]; simp [eq_comm]

end TriLower
