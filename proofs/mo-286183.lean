import OMAStatements.S_mo_286183

open OMA.S_mo_286183

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  let u : Plane → ℝ := fun x => -(x.1 ^ 2 + x.2 ^ 2)
  have smooth : ContDiff ℝ 1 u :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg
  have sqSum_pos (x : Plane) (hx : x ≠ 0) : 0 < x.1 ^ 2 + x.2 ^ 2 := by
    by_cases h : x.1 = 0
    · have h' : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
      positivity
    · positivity
  have concave : StrictConcaveOn ℝ Set.univ u := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have hdist : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 :=
      sqSum_pos (x - y) (sub_ne_zero.mpr hxy)
    change a * -(x.1 ^ 2 + x.2 ^ 2) + b * -(y.1 ^ 2 + y.2 ^ 2) <
      -((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2)
    have gap :
        -((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2) -
          (a * -(x.1 ^ 2 + x.2 ^ 2) + b * -(y.1 ^ 2 + y.2 ^ 2)) =
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
      rw [show b = 1 - a by linarith]
      ring
    exact sub_pos.mp (gap.symm ▸ mul_pos (mul_pos ha hb) hdist)
  refine ⟨u, u, {0}, 0, smooth, concave, smooth, concave, ?_, rfl⟩
  intro x
  constructor
  · intro hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    exact ⟨fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.1⟩
  · intro hx
    by_contra h
    have hneg : u x < u 0 := by
      simpa [u] using (neg_neg_of_pos (sqSum_pos x (Set.mem_singleton_iff.not.mp h)))
    exact (hx 0 (Set.mem_singleton 0)).1 ⟨hneg, hneg⟩
