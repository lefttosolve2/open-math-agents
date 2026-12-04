import OMAStatements.S_mo_266717

open Filter Set
open scoped Topology

namespace OMA.X_mo_266717

open OMA.S_mo_266717

private abbrev V := Fin 2 → ℝ
private abbrev E := V →L[ℝ] V

private noncomputable def p (x : ℝ) := max x 0

private theorem p_mono : Monotone p := fun _ _ h => max_le_max h le_rfl

private theorem p_lip (x y : ℝ) : |p x - p y| ≤ |x - y| := by
  simpa [Real.dist_eq, p] using
    ((LipschitzWith.id (α := ℝ)).max_const 0).dist_le_mul x y

private theorem p_add (x : ℝ) : p (x + p x) = 2 * p x := by
  rcases le_total x 0 with h | h
  · simp [p, max_eq_right h]
  · rw [show p x = x from max_eq_left h, p, max_eq_left (by linarith)]
    ring

private theorem p_sub (x : ℝ) : p (x - p x / 2) = p x / 2 := by
  rcases le_total x 0 with h | h
  · simp [p, max_eq_right h]
  · rw [show p x = x from max_eq_left h, p, max_eq_left (by linarith)]
    ring

private noncomputable def f (z : V) : V := ![z 0 + p (z 0), z 1 + p (z 1 + p (z 0))]
private noncomputable def g (z : V) : V := ![z 0 - p (z 0) / 2, z 1 - p (z 1 + p (z 0) / 2) / 2]

private theorem g_f : Function.LeftInverse g f := by
  intro z
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, p_add]
  · ring
  · rw [show z 1 + p (z 1 + p (z 0)) + 2 * p (z 0) / 2 =
        (z 1 + p (z 0)) + p (z 1 + p (z 0)) by ring, p_add]
    ring

private theorem f_g : Function.RightInverse g f := by
  intro z
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, p_sub]
  · ring
  · rw [show z 1 - p (z 1 + p (z 0) / 2) / 2 + p (z 0) / 2 =
        (z 1 + p (z 0) / 2) - p (z 1 + p (z 0) / 2) / 2 by ring, p_sub]
    ring

private theorem coord_abs (x y : V) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  simpa [Real.dist_eq] using dist_le_pi_dist x y i

private theorem f_lip : LipschitzWith 3 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  norm_num
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  have hx := abs_le.mp (coord_abs x y 0)
  have hy := abs_le.mp (coord_abs x y 1)
  have hp0 := abs_le.mp ((p_lip (x 0) (y 0)).trans (coord_abs x y 0))
  have harg : |(x 1 + p (x 0)) - (y 1 + p (y 0))| ≤ 2 * dist x y := by
    exact abs_le.mpr ⟨by linarith [hy.1, hp0.1], by linarith [hy.2, hp0.2]⟩
  have hp1 := abs_le.mp ((p_lip _ _).trans harg)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq] <;>
    exact abs_le.mpr ⟨by linarith [dist_nonneg (x := x) (y := y), hx.1, hy.1, hp0.1, hp1.1],
      by linarith [dist_nonneg (x := x) (y := y), hx.2, hy.2, hp0.2, hp1.2]⟩

private theorem g_lip : LipschitzWith 2 g := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  norm_num
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  have hx := abs_le.mp (coord_abs x y 0)
  have hy := abs_le.mp (coord_abs x y 1)
  have hp0 := abs_le.mp ((p_lip (x 0) (y 0)).trans (coord_abs x y 0))
  have harg : |(x 1 + p (x 0) / 2) - (y 1 + p (y 0) / 2)| ≤ 2 * dist x y := by
    exact abs_le.mpr ⟨by linarith [hy.1, hp0.1, dist_nonneg (x := x) (y := y)],
      by linarith [hy.2, hp0.2, dist_nonneg (x := x) (y := y)]⟩
  have hp1 := abs_le.mp ((p_lip _ _).trans harg)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq] <;>
    exact abs_le.mpr ⟨by linarith [dist_nonneg (x := x) (y := y), hx.1, hy.1, hp0.2, hp1.2],
      by linarith [dist_nonneg (x := x) (y := y), hx.2, hy.2, hp0.1, hp1.1]⟩

private noncomputable def e0 : V := ![1, 0]
private noncomputable def e1 : V := ![0, 1]
private noncomputable def direction : V := ![-2, 1]

private noncomputable def proj (i : Fin 2) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i

private noncomputable def evalCoeff (d : V) (i : Fin 2) : E →L[ℝ] ℝ :=
  (proj i).comp (ContinuousLinearMap.apply ℝ V d)

private theorem slice_deriv {h : V → V} {z : V} (hd : DifferentiableAt ℝ h z)
    (d : V) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => h (z + t • d) i) (fderiv ℝ h z d i) 0 := by
  have hp : HasDerivAt (fun t : ℝ => z + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : HasDerivAt (fun t : ℝ => proj i (h (z + t • d)))
      (proj i (fderiv ℝ h z d)) 0 := (proj i).hasFDerivAt.comp_hasDerivAt 0 hh
  exact he

private def cone : Set E :=
  {A | evalCoeff e1 0 A = 0 ∧ 1 ≤ evalCoeff e0 0 A ∧ 1 ≤ evalCoeff e1 1 A}

private theorem cone_closed : IsClosed cone :=
  (isClosed_eq (evalCoeff e1 0).continuous continuous_const).inter
    ((isClosed_le continuous_const (evalCoeff e0 0).continuous).inter
      (isClosed_le continuous_const (evalCoeff e1 1).continuous))

private theorem cone_convex : Convex ℝ cone :=
  (convex_hyperplane (evalCoeff e1 0).toLinearMap.isLinear 0).inter
    ((convex_halfSpace_ge (evalCoeff e0 0).toLinearMap.isLinear 1).inter
      (convex_halfSpace_ge (evalCoeff e1 1).toLinearMap.isLinear 1))

private theorem f_deriv_cone {z : V} (hd : DifferentiableAt ℝ f z) :
    fderiv ℝ f z ∈ cone := by
  change fderiv ℝ f z e1 0 = 0 ∧ 1 ≤ fderiv ℝ f z e0 0 ∧ 1 ≤ fderiv ℝ f z e1 1
  constructor
  · have h := slice_deriv hd e1 0
    simp [f, e1] at h
    exact h.unique (hasDerivAt_const _ _)
  constructor
  · have h := (slice_deriv hd e0 0).sub (hasDerivAt_id (0 : ℝ))
    have hm : Monotone (fun t : ℝ => f (z + t • e0) 0 - t) := by
      intro u v huv
      have h := p_mono (show z 0 + u ≤ z 0 + v by linarith)
      simp [f, e0]
      linarith
    exact sub_nonneg.mp (h.nonneg_of_monotone hm)
  · have h := (slice_deriv hd e1 1).sub (hasDerivAt_id (0 : ℝ))
    have hm : Monotone (fun t : ℝ => f (z + t • e1) 1 - t) := by
      intro u v huv
      have h := p_mono (show z 1 + u + p (z 0) ≤ z 1 + v + p (z 0) by linarith)
      simp [f, e1]
      linarith
    exact sub_nonneg.mp (h.nonneg_of_monotone hm)

private def halfspace : Set E := {A | evalCoeff direction 1 A ≤ 1}

private theorem g_deriv_halfspace {z : V} (hd : DifferentiableAt ℝ g z) :
    fderiv ℝ g z ∈ halfspace := by
  change fderiv ℝ g z direction 1 ≤ 1
  have h := (hasDerivAt_id (0 : ℝ)).sub (slice_deriv hd direction 1)
  have hm : Monotone (fun t : ℝ => t - g (z + t • direction) 1) := by
    intro u v huv
    have hp := (abs_le.mp (p_lip (z 0 + u * -2) (z 0 + v * -2))).2
    have ha : 0 ≤ (z 0 + u * -2) - (z 0 + v * -2) := by linarith
    rw [abs_of_nonneg ha] at hp
    have hm := p_mono (show z 1 + u + p (z 0 + u * -2) / 2 ≤
        z 1 + v + p (z 0 + v * -2) / 2 by linarith)
    simp only [g, direction, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_one]
    linarith
  exact sub_nonneg.mp (h.nonneg_of_monotone hm)

private theorem clarke_subset {h : V → V} {z : V} {C : Set E}
    (hc : IsClosed C) (hv : Convex ℝ C)
    (hd : ∀ x, DifferentiableAt ℝ h x → fderiv ℝ h x ∈ C) :
    clarkeJacobian h z ⊆ C := by
  apply convexHull_min _ hv
  rintro A ⟨u, _, hu, hl⟩
  exact hc.mem_of_tendsto hl (Eventually.of_forall fun i => hd _ (hu i))

private noncomputable def tri (a b c : ℝ) : E :=
  ContinuousLinearMap.pi ![a • proj 0, b • proj 0 + c • proj 1]

@[simp] private theorem tri_zero (a b c : ℝ) (x : V) : tri a b c x 0 = a * x 0 := by
  rfl

@[simp] private theorem tri_one (a b c : ℝ) (x : V) : tri a b c x 1 = b * x 0 + c * x 1 := by
  rfl

private theorem tri_inv (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    tri a b c * tri (1 / a) (-b / (a * c)) (1 / c) = 1 ∧
    tri (1 / a) (-b / (a * c)) (1 / c) * tri a b c = 1 := by
  constructor <;> ext x i
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
      simp only [mul_apply_eq_comp, one_apply_eq_self,
        tri_zero, tri_one] <;> field_simp [ha, hc] <;> ring
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
      simp only [mul_apply_eq_comp, one_apply_eq_self,
        tri_zero, tri_one] <;> field_simp [ha, hc] <;> ring

private theorem cone_unit {A : E} (h : A ∈ cone) : IsUnit A := by
  change A e1 0 = 0 ∧ 1 ≤ A e0 0 ∧ 1 ≤ A e1 1 at h
  have hA : A = tri (A e0 0) (A e0 1) (A e1 1) := by
    ext z i
    have hz : z 0 • e0 + z 1 • e1 = z := by
      ext j
      fin_cases j <;> simp [e0, e1]
    have hh := congrArg (fun w => A w i) hz
    rw [map_add, map_smul, map_smul] at hh
    fin_cases i <;> simp_all [mul_comm]
  rw [hA]
  exact isUnit_iff_exists.mpr ⟨_, tri_inv _ _ _ (by linarith [h.2.1]) (by linarith [h.2.2])⟩

private theorem deriv_neg {a : ℝ} (ha : a < 0) :
    HasFDerivAt f (tri 1 0 1) ![a, a] := by
  apply (tri 1 0 1).hasFDerivAt.congr_of_eventuallyEq
  have hx : ∀ᶠ z : V in 𝓝 ![a, a], z 0 < 0 := (continuous_apply 0).continuousAt.eventually_lt
    continuousAt_const (by simpa using ha)
  have hy : ∀ᶠ z : V in 𝓝 ![a, a], z 1 < 0 := (continuous_apply 1).continuousAt.eventually_lt
    continuousAt_const (by simpa using ha)
  filter_upwards [hx, hy] with z hz hw
  ext i
  fin_cases i <;> simp [f, p, max_eq_right hz.le, max_eq_right hw.le]

private theorem deriv_pos {a : ℝ} (ha : 0 < a) :
    HasFDerivAt f (tri 2 1 2) ![a, a] := by
  apply (tri 2 1 2).hasFDerivAt.congr_of_eventuallyEq
  have hx : ∀ᶠ z : V in 𝓝 ![a, a], 0 < z 0 := continuousAt_const.eventually_lt
    (continuous_apply 0).continuousAt (by simpa using ha)
  have hy : ∀ᶠ z : V in 𝓝 ![a, a], 0 < z 1 := continuousAt_const.eventually_lt
    (continuous_apply 1).continuousAt (by simpa using ha)
  filter_upwards [hx, hy] with z hz hw
  ext i
  fin_cases i <;> simp [f, p, max_eq_left hz.le, max_eq_left (add_nonneg hw.le hz.le)] <;> ring

private theorem tendsto_diag {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => (![a n, a n] : V)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i <;> simpa using ha

private theorem midpoint_mem : tri (3/2) (1/2) (3/2) ∈ clarkeJacobian f 0 := by
  let a : ℕ → ℝ := fun n => ((↑(n + 1) : ℝ))⁻¹
  have ha : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ha_pos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hneg : tri 1 0 1 ∈ clarkeJacobian f 0 := by
    apply subset_convexHull ℝ
    refine ⟨fun n => ![-a n, -a n], tendsto_diag (by simpa using ha.neg), ?_, ?_⟩
    · exact fun n => (deriv_neg (neg_neg_of_pos (ha_pos n))).differentiableAt
    · have hfun : (fun n => fderiv ℝ f ![-a n, -a n]) = fun _ => tri 1 0 1 :=
        funext fun n => (deriv_neg (neg_neg_of_pos (ha_pos n))).fderiv
      rw [hfun]
      exact tendsto_const_nhds
  have hpos : tri 2 1 2 ∈ clarkeJacobian f 0 := by
    apply subset_convexHull ℝ
    refine ⟨fun n => ![a n, a n], tendsto_diag ha, ?_, ?_⟩
    · exact fun n => (deriv_pos (ha_pos n)).differentiableAt
    · have hfun : (fun n => fderiv ℝ f ![a n, a n]) = fun _ => tri 2 1 2 :=
        funext fun n => (deriv_pos (ha_pos n)).fderiv
      rw [hfun]
      exact tendsto_const_nhds
  have hm := convex_convexHull ℝ _ hneg hpos
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  have he : (1/2 : ℝ) • tri 1 0 1 + (1/2 : ℝ) • tri 2 1 2 = tri (3/2) (1/2) (3/2) := by
    ext z i
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  rwa [he] at hm

end OMA.X_mo_266717

open OMA.S_mo_266717 OMA.X_mo_266717 in
theorem OMA.solution : type_of% @OMA.S_mo_266717.main := by
  intro h
  have hf := clarke_subset (z := 0) cone_closed cone_convex (fun _ => f_deriv_cone)
  have he := h 2 f g 0 ⟨_, f_lip⟩ ⟨_, g_lip⟩ g_f f_g (fun M hM => cone_unit (hf hM))
  let N := tri (2/3) (-2/9) (2/3)
  have hN : N ∈ clarkeJacobian g (f 0) := by
    rw [he]
    apply subset_convexHull ℝ
    refine ⟨tri (3/2) (1/2) (3/2), midpoint_mem, ?_⟩
    have hInv := tri_inv (3/2) (1/2) (3/2) (by norm_num) (by norm_num)
    norm_num [N] at hInv ⊢
    exact hInv
  have hg := clarke_subset (z := f 0) (C := halfspace)
    (isClosed_le (evalCoeff direction 1).continuous continuous_const)
    (convex_halfSpace_le (evalCoeff direction 1).toLinearMap.isLinear 1)
    (fun _ => g_deriv_halfspace)
  have hineq := hg hN
  change N direction 1 ≤ 1 at hineq
  norm_num [N, direction] at hineq
