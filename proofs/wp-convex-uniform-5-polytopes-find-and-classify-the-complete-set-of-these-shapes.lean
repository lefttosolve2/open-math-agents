import OMAStatements.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes

/-!
The six points are `vertex i = 6 e_i - (1, …, 1)`.

* Each has coordinate sum `6 - 6 = 0`.
* If `∑ c i = 0` and `∑ c i • vertex i = 0`, the `j`-th coordinate of the latter is
  `6 c j - ∑ c i = 6 c j`, so `c j = 0`.
* For `i ≠ j` the difference `vertex i - vertex j` has two nonzero coordinates `6` and `-6`, so the
  squared distance is `72`.
* The transposition of `i` and `j` carries `vertex i` to `vertex j`.
-/

namespace WPSimplex5

open OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes

theorem vertex_eq (i j : Fin 6) : vertex i j = (if i = j then (6 : ℝ) else 0) - 1 := by
  unfold vertex
  split_ifs <;> norm_num

theorem coord (c : Fin 6 → ℝ) (i j : Fin 6) :
    (c i • vertex i) j = (if i = j then 6 * c i else 0) - c i := by
  show c i * vertex i j = _
  unfold vertex
  split_ifs <;> ring

theorem sq_diff (i j k : Fin 6) (hij : i ≠ j) :
    (vertex i k - vertex j k) ^ 2
      = (if i = k then (36 : ℝ) else 0) + (if j = k then (36 : ℝ) else 0) := by
  unfold vertex
  by_cases h1 : i = k
  · have h2 : j ≠ k := fun h => hij (h1.trans h.symm)
    rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]
    norm_num
  · by_cases h2 : j = k
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      norm_num
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      norm_num

theorem swap_iff (i j k : Fin 6) : i = k ↔ j = Equiv.swap i j k := by
  constructor
  · intro h
    rw [← h, Equiv.swap_apply_left]
  · intro h
    have h2 := congrArg (Equiv.swap i j) h
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h2
    exact h2

end WPSimplex5

open OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes in
theorem OMA.solution : type_of%
    @OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.sum_congr rfl (fun j _ => WPSimplex5.vertex_eq i j), Finset.sum_sub_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  · intro c h1 h2 j
    have h3 : (∑ i, c i • vertex i) j = 0 := congrFun h2 j
    rw [Finset.sum_apply, Finset.sum_congr rfl (fun i _ => WPSimplex5.coord c i j),
      Finset.sum_sub_distrib, Finset.sum_ite_eq', h1, if_pos (Finset.mem_univ j), sub_zero] at h3
    linarith
  · intro i j hij
    rw [Finset.sum_congr rfl (fun k _ => WPSimplex5.sq_diff i j k hij), Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_univ i),
      if_pos (Finset.mem_univ j)]
    norm_num
  · intro i j
    refine ⟨Equiv.swap i j, fun k => ?_⟩
    unfold vertex
    exact if_congr (WPSimplex5.swap_iff i j k) rfl rfl
