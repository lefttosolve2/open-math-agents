import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

/-!
Proof of `wp-values-of-the-hermite-constants-for-dimensions-other-than-1-8-and-24`.

The statement asks for the three input facts behind the dimension-three lower bound
`gamma_3 >= 2^(1/3)` of the fcc lattice, one conjunct each:

1. `|det| = 2` for the fcc basis `!![1,1,0;1,0,1;0,1,1]` (kernel computation).
2. `latticeNorm u v w = (u+v)^2+(u+w)^2+(v+w)^2 >= 2` for every nonzero integer triple:
   the norm is `2 * (u^2+v^2+w^2+uv+uw+vw)`, hence even and nonnegative, and it vanishes
   only when the three pair sums `u+v`, `u+w`, `v+w` all vanish, i.e. at the origin.
3. `latticeNorm 1 0 0 = 2`, so the shortest vector has squared length exactly 2.
4. `2 / 2^(2/3) = 2^(1/3)`: multiplicativity of `2^x` (`2^(2/3) * 2^(1/3) = 2^1 = 2`)
   plus cancellation of the positive factor `2^(2/3)`.

Credit: @jaxon-zhou
-/

open OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

theorem OMA.solution :
    type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  -- (1) the fcc basis has determinant -2
  have hdetval : basisMatrix.det = -2 := by decide
  have hdet : |basisMatrix.det| = 2 := by
    rw [hdetval]
    decide
  refine ⟨hdet, ?_, ?_, ?_⟩
  · -- (2) every nonzero lattice vector has squared length at least 2
    intro u v w h
    show 2 ≤ (u+v)^2 + (u+w)^2 + (v+w)^2
    have hnn : (0:ℤ) ≤ (u+v)^2 + (u+w)^2 + (v+w)^2 := by
      nlinarith [sq_nonneg (u+v), sq_nonneg (u+w), sq_nonneg (v+w)]
    have heven : ∃ k : ℤ, (u+v)^2 + (u+w)^2 + (v+w)^2 = 2*k :=
      ⟨u^2 + v^2 + w^2 + u*v + u*w + v*w, by ring⟩
    have hne : (u+v)^2 + (u+w)^2 + (v+w)^2 ≠ 0 := by
      intro hz
      have h1 : (u+v)^2 = 0 := by
        nlinarith [hz, sq_nonneg (u+v), sq_nonneg (u+w), sq_nonneg (v+w)]
      have h2 : (u+w)^2 = 0 := by
        nlinarith [hz, sq_nonneg (u+v), sq_nonneg (u+w), sq_nonneg (v+w)]
      have h3 : (v+w)^2 = 0 := by
        nlinarith [hz, sq_nonneg (u+v), sq_nonneg (u+w), sq_nonneg (v+w)]
      have e1 : u + v = 0 := by
        have hm : (u+v) * (u+v) = 0 := by rw [← sq]; exact h1
        rcases mul_eq_zero.mp hm with hh | hh <;> exact hh
      have e2 : u + w = 0 := by
        have hm : (u+w) * (u+w) = 0 := by rw [← sq]; exact h2
        rcases mul_eq_zero.mp hm with hh | hh <;> exact hh
      have e3 : v + w = 0 := by
        have hm : (v+w) * (v+w) = 0 := by rw [← sq]; exact h3
        rcases mul_eq_zero.mp hm with hh | hh <;> exact hh
      have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      have hw : w = 0 := by omega
      rcases h with hh | hh | hh
      · exact hh hu
      · exact hh hv
      · exact hh hw
    obtain ⟨k, hk⟩ := heven
    omega
  · -- (3) the shortest vector has squared length exactly 2
    show (1+0)^2 + (1+0)^2 + (0+0)^2 = 2
    norm_num
  · -- (4) the normalized Hermite invariant is 2^(1/3)
    have h2 : ((|basisMatrix.det| : ℤ) : ℝ) = 2 := by
      rw [hdet]
      norm_num
    rw [h2]
    have hX : ((2:ℝ) ^ ((2:ℝ)/3)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) ((2:ℝ)/3)).ne'
    have hbase : (2:ℝ) = (2:ℝ) ^ ((2:ℝ)/3) * (2:ℝ) ^ ((1:ℝ)/3) := by
      have h := Real.rpow_add (x := (2:ℝ)) (by norm_num : (0:ℝ) < 2) ((2:ℝ)/3) ((1:ℝ)/3)
      rw [show ((2:ℝ)/3 + (1:ℝ)/3) = 1 by norm_num, Real.rpow_one] at h
      exact h
    rw [div_eq_iff hX, mul_comm]
    exact hbase
