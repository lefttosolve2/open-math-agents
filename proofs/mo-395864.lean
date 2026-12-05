import OMAStatements.S_mo_395864
import Mathlib

/-!
The unit sphere of the plane is nonempty. For a unit vector `v` and `s > 0` the distance from
`s • v` to the origin is `s`, so the set in question contains every positive real and is unbounded.
-/

theorem OMA.solution : type_of% @OMA.S_mo_395864.main := by
  constructor
  · exact (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  · intro v hv hb
    obtain ⟨M, hM⟩ := hb
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hpos : 0 < max M 0 + 1 := lt_of_le_of_lt (le_max_right M 0) (lt_add_one _)
    have h1 : max M 0 + 1 ∈
        {s : ℝ | 0 < s ∧ dist (s • v) (0 : EuclideanSpace ℝ (Fin 2)) = s} := by
      refine ⟨hpos, ?_⟩
      rw [dist_zero_right, norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
    have h2 := hM h1
    linarith [le_max_left M 0]
