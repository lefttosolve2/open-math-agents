import OMAStatements.S_mo_289994

open Filter Metric Set
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_289994.main := by
  intro P Y _ _ _ T x₀ y₀ K r hK hr h₀ hL hcont
  let s : Set P := {x | dist (T x y₀) y₀ < (1 - (K : ℝ)) * r}
  have hpos : 0 < 1 - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hK)
  have hs : IsOpen s := isOpen_lt ((hcont y₀).dist continuous_const) continuous_const
  have hxs : x₀ ∈ s := by
    show dist (T x₀ y₀) y₀ < _
    rw [h₀, dist_self]
    positivity
  let B : Set Y := closedBall y₀ r
  have hmap (x : s) : MapsTo (T x) B B := by
    intro y hy
    have hdist : dist (T x y₀) y₀ < (1 - (K : ℝ)) * r := x.property
    have hδ : dist y y₀ ≤ r := hy
    show dist (T x y) y₀ ≤ r
    calc
      dist (T x y) y₀ ≤ dist (T x y) (T x y₀) + dist (T x y₀) y₀ := dist_triangle _ _ _
      _ ≤ (K : ℝ) * r + (1 - (K : ℝ)) * r :=
        add_le_add (((hL x).dist_le_mul _ _).trans (by gcongr)) hdist.le
      _ = r := by ring
  let S (x : s) : B → B := (hmap x).restrict (T x) B B
  have hS (x : s) : ContractingWith K (S x) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    exact (hL x).dist_le_mul a b
  have : Nonempty B := ⟨⟨y₀, mem_closedBall_self hr.le⟩⟩
  have : CompleteSpace B := (show IsClosed B from isClosed_closedBall).isComplete.completeSpace_coe
  let f₀ (x : s) : B := (hS x).fixedPoint (S x)
  let f (x : s) : Y := f₀ x
  have fixed (x : s) : T x (f x) = f x := congrArg Subtype.val (hS x).fixedPoint_isFixedPt.eq
  have estimate (x z : s) : dist (f z) (f x) ≤
      dist (T z (f x)) (T x (f x)) / (1 - (K : ℝ)) := by
    calc
      dist (f z) (f x) = dist (f x) (f z) := dist_comm _ _
      _ ≤ dist (f x) (T z (f x)) / (1 - (K : ℝ)) := (hS z).dist_fixedPoint_le (f₀ x)
      _ = _ := by
        exact congrArg (fun q : ℝ => q / (1 - (K : ℝ)))
          ((dist_comm _ _).trans (congrArg (dist (T z (f x))) (fixed x).symm))
  refine ⟨s, hs, hxs, f, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    show Tendsto f (𝓝 x) (𝓝 (f x))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have near : Tendsto (fun z : s => T z (f x)) (𝓝 x) (𝓝 (T x (f x))) :=
      ((hcont (f x)).comp continuous_subtype_val).continuousAt
    filter_upwards [Metric.tendsto_nhds.mp near _ (mul_pos hε hpos)] with z hz
    exact (estimate x z).trans_lt ((div_lt_iff₀ hpos).mpr hz)
  · intro x y
    constructor
    · rintro ⟨hy, eq⟩
      have fixed_y : Function.IsFixedPt (S x) (⟨y, hy⟩ : B) := Subtype.ext eq
      exact congrArg Subtype.val ((hS x).fixedPoint_unique fixed_y)
    · rintro rfl
      exact ⟨(f₀ x).property, fixed x⟩
