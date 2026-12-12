import OMAStatements.S_mo_485417
import Mathlib

/-!
The triangle inequality places the comparison cosine in `[-1, 1]`, and the point
`(b k, b sqrt(1 - k^2))` together with `(a, 0)` realises the comparison triangle. The comparison
cosine decreases in the opposite side, and arccos is antitone. The angle defect bound is a sum
comparison. The correspondence of points within `ε` of the net has distortion `2ε + η`. On the
sphere, the squared chord is `2 - 2 cos θ = 4 sin(θ/2)^2`, and the bounds follow from
`x - x^3/6 ≤ sin x ≤ x` for `x ≥ 0`.
-/

open OMA.S_mo_485417 in
theorem OMA.solution : type_of% @OMA.S_mo_485417.main := by
  have tri : ∀ a b c : ℝ, 0 < a → 0 < b → c ≤ a + b → a ≤ b + c → b ≤ a + c → 0 ≤ c →
      -1 ≤ compCos a b c ∧ compCos a b c ≤ 1 ∧ 0 ≤ compAngle a b c ∧
        compAngle a b c ≤ Real.pi ∧ ∃ P Q : ℝ × ℝ,
          euclidDist2 (0, 0) P = a ∧ euclidDist2 (0, 0) Q = b ∧ euclidDist2 P Q = c := by
    intro a b c ha hb h1 h2 h3 hc
    have hab : 0 < 2 * a * b := by positivity
    have k1 : -1 ≤ compCos a b c := by
      unfold compCos
      rw [le_div_iff₀ hab]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ a + b + c)]
    have k2 : compCos a b c ≤ 1 := by
      unfold compCos
      rw [div_le_one hab]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c - a + b) (by linarith : (0 : ℝ) ≤ c + a - b)]
    have hk : 2 * a * b * compCos a b c = a ^ 2 + b ^ 2 - c ^ 2 := by
      unfold compCos
      field_simp
    have hs : Real.sqrt (1 - compCos a b c ^ 2) ^ 2 = 1 - compCos a b c ^ 2 :=
      Real.sq_sqrt (by nlinarith)
    refine ⟨k1, k2, Real.arccos_nonneg _, Real.arccos_le_pi _, (a, 0),
      (b * compCos a b c, b * Real.sqrt (1 - compCos a b c ^ 2)), ?_, ?_, ?_⟩
    · show Real.sqrt ((0 - a) ^ 2 + (0 - 0) ^ 2) = a
      rw [show ((0 : ℝ) - a) ^ 2 + (0 - 0) ^ 2 = a ^ 2 by ring]
      exact Real.sqrt_sq ha.le
    · show Real.sqrt ((0 - b * compCos a b c) ^ 2 +
        (0 - b * Real.sqrt (1 - compCos a b c ^ 2)) ^ 2) = b
      rw [show (0 - b * compCos a b c) ^ 2 + (0 - b * Real.sqrt (1 - compCos a b c ^ 2)) ^ 2
        = b ^ 2 by linear_combination b ^ 2 * hs]
      exact Real.sqrt_sq hb.le
    · show Real.sqrt ((a - b * compCos a b c) ^ 2 +
        (0 - b * Real.sqrt (1 - compCos a b c ^ 2)) ^ 2) = c
      rw [show (a - b * compCos a b c) ^ 2 + (0 - b * Real.sqrt (1 - compCos a b c ^ 2)) ^ 2
        = c ^ 2 by linear_combination b ^ 2 * hs - hk]
      exact Real.sqrt_sq hc
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro X _ x y z hxy hxz
    exact tri _ _ _ (dist_pos.mpr hxy) (dist_pos.mpr hxz)
      (by linarith [dist_triangle y x z, dist_comm x y])
      (by linarith [dist_triangle x z y, dist_comm z y])
      (by linarith [dist_triangle x y z])
      dist_nonneg
  · intro a b c' c ha hb hc' hcc
    unfold compAngle
    apply Real.arccos_le_arccos
    unfold compCos
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  · intro X _ k hk o p α h hs
    have := Finset.sum_le_sum (s := Finset.univ) (f := fun i : Fin k =>
      compAngle (dist o (p i)) (dist o (p ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
        (dist (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))) (g := α) fun i _ => h i
    show 0 ≤ 2 * Real.pi - ∑ i : Fin k,
      compAngle (dist o (p i)) (dist o (p ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
        (dist (p i) (p ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    linarith
  · intro X V _ _ ι ε η hε hη hnet hdist
    refine ⟨{q | dist q.1 (ι q.2) ≤ ε}, fun x => hnet x, fun v => ⟨ι v, by simp [hε]⟩, ?_⟩
    intro x x' v v' hv hv'
    simp only [Set.mem_ofPred_eq] at hv hv'
    have h1 := dist_dist_dist_le x x' (ι v) (ι v')
    rw [Real.dist_eq] at h1
    have h2 := hdist v v'
    calc |dist x x' - dist v v'|
        ≤ |dist x x' - dist (ι v) (ι v')| + |dist (ι v) (ι v') - dist v v'| := abs_sub_le _ _ _
      _ ≤ (ε + ε) + η := by rw [abs_sub_comm (dist (ι v) (ι v'))]; linarith
      _ = 2 * ε + η := by ring
  · intro u v hu hv
    have hu' : dot3 u u = 1 := Real.sqrt_eq_one.mp hu
    have hv' : dot3 v v = 1 := Real.sqrt_eq_one.mp hv
    unfold dot3 at hu' hv'
    have d1 : -1 ≤ dot3 u v := by
      unfold dot3
      nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
    have d2 : dot3 u v ≤ 1 := by
      unfold dot3
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]
    have hch : dot3 (fun i => u i - v i) (fun i => u i - v i) = 2 - 2 * dot3 u v := by
      unfold dot3
      linear_combination hu' + hv'
    set θ := sphereDist u v with hθ
    have hcos : Real.cos θ = dot3 u v := Real.cos_arccos d1 d2
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
    have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
    have hsin : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hnorm : euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (θ / 2) := by
      unfold euclidNorm3
      rw [hch, ← hcos, hc2,
        show 2 - 2 * (1 - 2 * Real.sin (θ / 2) ^ 2) = (2 * Real.sin (θ / 2)) ^ 2 by ring]
      exact Real.sqrt_sq (by linarith)
    have hs1 := Real.sin_le (show 0 ≤ θ / 2 by linarith)
    have hs2 := Real.sin_ge_sub_cube (show 0 ≤ θ / 2 by linarith)
    refine ⟨d1, d2, hnorm, ?_, ?_⟩
    · rw [hnorm]
      linarith
    · rw [hnorm]
      nlinarith
