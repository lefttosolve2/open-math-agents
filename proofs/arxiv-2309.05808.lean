import OMAStatements.S_arxiv_2309_05808

/-!
At a maximum of the height, projectivity would make the shape derivative
zero. The trace gradient of the specified support function rules that out
away from the coordinate axes. The cubic derivative rules it out at the axes.
-/

namespace OMA.S_arxiv_2309_05808

noncomputable section

private theorem abs_pow_split (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) :
    |x^(n+1)| ≤ |x| := by
  rw [abs_pow, pow_succ]
  exact mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ (abs_nonneg x) hx)

private theorem cubic_bound (y z : ℝ) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |harmonicCubic y z| ≤ 4 * |y| := by
  calc
    _ ≤ |y^3| + |3*y*z^2| := abs_sub _ _
    _ = |y^3| + 3 * |y| * |z^2| := by simp [abs_mul]
    _ ≤ |y| + 3 * |y| * 1 := by
      exact add_le_add (abs_pow_split y hy 2)
        (mul_le_mul_of_nonneg_left ((abs_pow_split z hz 1).trans hz) (by positivity))
    _ = _ := by ring

private theorem cubicD_bound (y z v w t : ℝ) (ht : 0 ≤ t)
    (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (hyt : |y| ≤ t) (hzt : |z| ≤ t) :
    |cubicD y z v w| ≤ 12*t := by
  have hyy := (abs_pow_split y hy 1).trans hyt
  have hzz := (abs_pow_split z hz 1).trans hzt
  calc
    _ ≤ |(3*y^2 - 3*z^2)*v| + |6*y*z*w| := abs_sub _ _
    _ = |3*y^2 - 3*z^2| * |v| + 6 * |y| * |z| * |w| := by simp [abs_mul]
    _ ≤ |3*y^2 - 3*z^2| * 1 + 6*t*1*1 := by gcongr
    _ ≤ (|3*y^2| + |3*z^2|) * 1 + 6*t*1*1 := by gcongr; exact abs_sub _ _
    _ = (3 * |y^2| + 3 * |z^2|) * 1 + 6*t*1*1 := by simp [abs_mul]
    _ ≤ (3*t + 3*t) * 1 + 6*t*1*1 := by gcongr
    _ = _ := by ring

private theorem coefficient_one_bound (x : ℝ) (hx : |x| ≤ 1) :
    |24*x - 216*x^3| ≤ 240 * |x| := by
  calc
    _ ≤ |24*x| + |216*x^3| := abs_sub _ _
    _ = 24 * |x| + 216 * |x^3| := by simp [abs_mul]
    _ ≤ 24 * |x| + 216 * |x| := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (abs_pow_split x hx 2)
        (by norm_num : (0 : ℝ) ≤ 216))
    _ = _ := by ring

private theorem coefficient_two_bound (x : ℝ) (hx : |x| ≤ 1) :
    |12*x^2 - 54*x^4| ≤ 66 * |x| := by
  calc
    _ ≤ |12*x^2| + |54*x^4| := abs_sub _ _
    _ = 12 * |x^2| + 54 * |x^4| := by simp [abs_mul]
    _ ≤ 12 * |x| + 54 * |x| :=
      add_le_add (mul_le_mul_of_nonneg_left (abs_pow_split x hx 1) (by norm_num))
        (mul_le_mul_of_nonneg_left (abs_pow_split x hx 3) (by norm_num))
    _ = _ := by ring

private theorem traceTerm_bound (x y z u v w t : ℝ) (ht : 0 ≤ t)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (hsmall : |x| ≤ t ∨ (|y| ≤ t ∧ |z| ≤ t)) :
    |traceTerm x y z u v w| ≤ 1752*t := by
  calc
    _ ≤ |(24*x - 216*x^3)*harmonicCubic y z*u| + |(12*x^2 - 54*x^4)*cubicD y z v w| :=
      abs_add_le _ _
    _ = |24*x - 216*x^3| * |harmonicCubic y z| * |u| + |12*x^2 - 54*x^4| * |cubicD y z v w| := by
      simp only [abs_mul]
    _ ≤ 1752*t := by
      rcases hsmall with hxt | ⟨hyt,hzt⟩
      · have hh := cubic_bound y z hy hz
        have hd := cubicD_bound y z v w 1 zero_le_one hy hz hv hw hy hz
        calc
          _ ≤ (240*t)*(4*1)*1 + (66*t)*(12*1) := by
            gcongr
            · exact (coefficient_one_bound x hx).trans (by gcongr)
            · exact hh.trans (by gcongr)
            · exact (coefficient_two_bound x hx).trans (by gcongr)
          _ = _ := by ring
      · have hh := cubic_bound y z hy hz
        have hd := cubicD_bound y z v w t ht hy hz hv hw hyt hzt
        calc
          _ ≤ (240*1)*(4*t)*1 + (66*1)*(12*t) := by
            gcongr
            · exact (coefficient_one_bound x hx).trans (by gcongr)
            · exact hh.trans (by gcongr)
            · exact (coefficient_two_bound x hx).trans (by gcongr)
          _ = _ := by ring

private theorem traceCorrection_bound (x y z u v w t : ℝ) (ht : 0 ≤ t)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hyt : |y| ≤ t) (hzt : |z| ≤ t) :
    |traceCorrection x y z u v w| ≤ 5256*t := by
  have h1 := traceTerm_bound x y z u v w t ht hx hy hz hu hv hw (Or.inr ⟨hyt,hzt⟩)
  have h2 := traceTerm_bound y z x v w u t ht hy hz hx hv hw hu (Or.inl hyt)
  have h3 := traceTerm_bound z x y w u v t ht hz hx hy hw hu hv (Or.inl hzt)
  calc
    _ ≤ |traceTerm x y z u v w + traceTerm y z x v w u| + |traceTerm z x y w u v| :=
      abs_add_le _ _
    _ ≤ |traceTerm x y z u v w| + |traceTerm y z x v w u| + |traceTerm z x y w u v| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by linarith

private theorem force_zero (x y k d : ℝ) (hx : 1/2 ≤ |x|) (hk : 1 ≤ |k|)
    (hd : |d| ≤ 5256 * |y|) (heq : -8*k*x*y + perturbationSize*d = 0) :
    y = 0 := by
  have heq' : 8*k*x*y = perturbationSize*d := by linarith
  have habs := congrArg abs heq'
  simp only [abs_mul] at habs
  norm_num [perturbationSize, abs_of_nonneg] at habs
  have hlo : 4 * |y| ≤ 8 * |k| * |x| * |y| := by
    calc
      4 * |y| = 8*1*(1/2) * |y| := by ring
      _ ≤ _ := by gcongr
  have hh : |y| ≤ 0 := by linarith
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg y))

private theorem nonvanishing_of_dominant (a b c x y z : ℝ)
    (hs : x^2 + y^2 + z^2 = 1) (hxy : |y| ≤ |x|) (hxz : |z| ≤ |x|)
    (hba : 1 ≤ |b-a|) (hca : 1 ≤ |c-a|) :
    ¬ vanishingShapeDerivative a b c x y z := by
  intro h
  have hx1 : |x| ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x, sq_nonneg y, sq_nonneg z]
  have hy1 : |y| ≤ 1 := hxy.trans hx1
  have hz1 : |z| ≤ 1 := hxz.trans hx1
  have hx2 : 1/2 ≤ |x| := by
    have hyy := sq_le_sq.mpr (by simpa using hxy : |y| ≤ |x|)
    have hzz := sq_le_sq.mpr (by simpa using hxz : |z| ≤ |x|)
    by_contra! hbad
    nlinarith [sq_abs x, abs_nonneg x, mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hbad.le)]
  have hyz0 : y = 0 ∧ z = 0 := by
    by_cases hzy : |z| ≤ |y|
    · have hh := (h (-y) x 0 (by ring)).1
      have hh' : -8*(b-a)*x*y + perturbationSize*traceCorrection x y z (-y) x 0 = 0 := by
        rw [traceDerivative] at hh
        convert hh using 1; ring
      have hb := traceCorrection_bound x y z (-y) x 0 |y| (abs_nonneg y)
        hx1 hy1 hz1 (by simpa using hy1) hx1 (by norm_num) le_rfl hzy
      have hy0 := force_zero x y (b-a) _ hx2 hba hb hh'
      have hz0 : z = 0 := by simpa [hy0] using hzy
      exact ⟨hy0,hz0⟩
    · have hzy' := le_of_not_ge hzy
      have hh := (h (-z) 0 x (by ring)).1
      have hh' : -8*(c-a)*x*z + perturbationSize*traceCorrection x y z (-z) 0 x = 0 := by
        rw [traceDerivative] at hh
        convert hh using 1; ring
      have hb := traceCorrection_bound x y z (-z) 0 x |z| (abs_nonneg z)
        hx1 hy1 hz1 (by simpa using hz1) (by norm_num) hx1 hzy' le_rfl
      have hz0 := force_zero x z (c-a) _ hx2 hca hb hh'
      have hy0 : y = 0 := by simpa [hz0] using hzy'
      exact ⟨hy0,hz0⟩
  obtain ⟨rfl,rfl⟩ := hyz0
  have hx_sq : x^2 = 1 := by simpa using hs
  have hx_four : x^4 = 1 := by rw [show (4:ℕ)=2*2 by decide, pow_mul, hx_sq, one_pow]
  have hz := (h 0 1 0 (by ring)).2 (by norm_num)
  norm_num [cubicDerivative, radiusTerm, harmonicCubic, cubicD, cubicDD, hx_four, perturbationSize]
    at hz

private theorem rotate_vanishing {a b c x y z : ℝ}
    (h : vanishingShapeDerivative a b c x y z) :
    vanishingShapeDerivative b c a y z x := by
  intro u v w ht
  have hh := h w u v (by linarith)
  constructor
  · have hr : traceDerivative b c a y z x u v w = traceDerivative a b c x y z w u v := by
      unfold traceDerivative traceCorrection
      ring
    exact hr.trans hh.1
  · intro hu
    have hr : cubicDerivative b c a y z x u v w = cubicDerivative a b c x y z w u v := by
      unfold cubicDerivative
      ring
    exact hr.trans (hh.2 (by linarith))

private theorem no_shape_zero (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    ¬ vanishingShapeDerivative 1 2 3 x y z := by
  intro hv
  by_cases hxy : |x| ≤ |y|
  · by_cases hyz : |y| ≤ |z|
    · exact nonvanishing_of_dominant 3 1 2 z x y (by linarith) (hxy.trans hyz) hyz
        (by norm_num) (by norm_num) (rotate_vanishing (rotate_vanishing hv))
    · exact nonvanishing_of_dominant 2 3 1 y z x (by linarith) (le_of_not_ge hyz) hxy
        (by norm_num) (by norm_num) (rotate_vanishing hv)
  · by_cases hxz : |x| ≤ |z|
    · exact nonvanishing_of_dominant 3 1 2 z x y (by linarith) hxz
        ((le_of_not_ge hxy).trans hxz) (by norm_num) (by norm_num)
        (rotate_vanishing (rotate_vanishing hv))
    · exact (nonvanishing_of_dominant 1 2 3 x y z h (le_of_not_ge hxy) (le_of_not_ge hxz)
        (by norm_num) (by norm_num)) hv

private theorem sphere_compact : IsCompact (Set.univ : Set UnitSphere) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  exact isCompact_univ

private theorem sphere_nonempty : (Set.univ : Set UnitSphere).Nonempty := by
  have hn : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨p, hp⟩ := hn
  exact ⟨⟨p,hp⟩, Set.mem_univ _⟩

private theorem projective_cubic_zero {s t A B C D : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : projectiveAtCritical s t A B C D) : A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hb : B = 0 := by
    have h := hp 1 0
    norm_num at h
    exact h.resolve_left hs.ne'
  have hc : C = 0 := by
    have h := hp 0 1
    norm_num at h
    exact h.resolve_left ht.ne'
  have hp' := hp 1 1
  have hm := hp 1 (-1)
  norm_num [hb, hc] at hp' hm
  have hA : t * A = 0 := by linarith
  have hD : s * D = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hA).resolve_left ht.ne', hb, hc,
    (mul_eq_zero.mp hD).resolve_left hs.ne'⟩

theorem no_normal_graph : ¬ ∃ r : UnitSphere → ℝ, Continuous r ∧
    ∀ p, IsMaxOn r Set.univ p → projectionAtMaximum p := by
  rintro ⟨r, hr, hmax⟩
  obtain ⟨p, _, hp⟩ := sphere_compact.exists_isMaxOn sphere_nonempty hr.continuousOn
  have hp1 : ‖p.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  have hs := EuclideanSpace.real_norm_sq_eq p.val
  rw [hp1, Fin.sum_univ_three] at hs
  obtain ⟨s, t, A, B, C, D, hs', ht, hproj, htest⟩ := hmax p hp
  exact no_shape_zero (p.val 0) (p.val 1) (p.val 2) (by linarith)
    (htest (projective_cubic_zero hs' ht hproj))


end

end OMA.S_arxiv_2309_05808

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_05808.main) := by
  -- The catalog statement asks for existence of a normal graph.
  exact OMA.S_arxiv_2309_05808.no_normal_graph
