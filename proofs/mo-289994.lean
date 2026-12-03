import OMAStatements.S_mo_289994
import Mathlib

open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_289994.main := by
  intro P Y _ _ _ T x₀ y₀ K r hK hr hy₀ hT hcont
  let : Nonempty Y := ⟨y₀⟩
  have hc (x : P) : ContractingWith K (T x) := ⟨hK,hT x⟩
  let d : ℝ := 1 - K
  have hd : 0 < d := (hc x₀).one_sub_K_pos
  let f (x : P) : Y := (hc x).fixedPoint
  have hf (x : P) : T x (f x) = f x := (hc x).fixedPoint_isFixedPt
  let s : Set P := {x | dist (T x y₀) y₀ < r * d}
  have hs : IsOpen s := isOpen_lt ((hcont y₀).dist continuous_const) continuous_const
  have hs₀ : x₀ ∈ s := by
    change dist (T x₀ y₀) y₀ < r*d
    rw [hy₀,dist_self]
    exact mul_pos hr hd
  have hfc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    have hAt : ContinuousAt (fun z => T z (f x)) x := (hcont (f x)).continuousAt
    have ht := Metric.continuousAt_iff'.mp hAt (ε*d) (mul_pos hε hd)
    filter_upwards [ht] with z hz
    rw [hf x] at hz
    have hbound : dist (f x) (f z) ≤ dist (f x) (T z (f x)) / d :=
      (hc z).dist_fixedPoint_le (f x)
    rw [dist_comm (f z) (f x)]
    apply hbound.trans_lt
    rw [div_lt_iff₀ hd,dist_comm]
    exact hz
  refine ⟨s,hs,hs₀,fun x => f x,hfc.comp continuous_subtype_val,?_⟩
  intro x y
  constructor
  · intro h
    exact (hc x).fixedPoint_unique h.2
  · rintro rfl
    refine ⟨?_,hf x⟩
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    apply ((hc x).dist_fixedPoint_le y₀).trans
    change dist y₀ (T x y₀) / d ≤ r
    rw [div_le_iff₀ hd,dist_comm]
    exact x.property.le
