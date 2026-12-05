import OMAStatements.S_mo_63949
import Mathlib

/-!
On the real line the distance to a point is affine on either side of it. Two
disjoint intervals give a positive-measure family of singular Hessians.

On the round two-sphere the distance along a great circle is the arccosine of
the ambient scalar product. Differentiating gives a transverse projection
weighted by cot r. Two such projections have determinant
h k sin²(φ − θ), and its zero set has measure zero in polar coordinates.

On a Riemannian surface the normal Jacobi equation has fundamental solutions
Y(0)=Z′(0)=0 and Y′(0)=Z(0)=1. Before a conjugate point the normal field with
values 1 at the observation point and 0 at radius r is Z−(Z(r)/Y(r))Y.
By the second variation formula its negative initial derivative is the transverse
distance Hessian. The lemmas below prove the scalar Wronskian, the strict
decrease of this ratio and the polar-coordinate measure argument. Identifying
the Jacobi field with the intrinsic Hessian on a general manifold uses the
classical second variation formula.
-/

namespace RadialHessian
open Real Set Filter MeasureTheory
open scoped Topology Matrix

private theorem line_pos {p x : ℝ} (h : p < x) :
    HasDerivAt (fun z : ℝ => |z-p|) 1 x := by
  apply (show HasDerivAt (fun z : ℝ => z-p) 1 x from (hasDerivAt_id x).sub_const p).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with z hz using abs_of_pos (sub_pos.mpr hz)

theorem line_second {p x : ℝ} (h : p < x) :
    deriv (deriv (fun z : ℝ => |z-p|)) x = 0 := by
  apply (show HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 x from hasDerivAt_const _ _).congr_of_eventuallyEq _ |>.deriv
  filter_upwards [lt_mem_nhds h] with z hz using (line_pos hz).deriv

/-- The Hessian vanishes throughout a positive-measure product of disjoint intervals. -/
theorem positive_measure_counterexample :
    0 < volume ((Ioo (2:ℝ) 3) ×ˢ (Ioo (0:ℝ) 1)) ∧
    ∀ q ∈ ((Ioo (2:ℝ) 3) ×ˢ (Ioo (0:ℝ) 1)),
      deriv (deriv (fun z : ℝ => |z-q.2|)) q.1 = 0 := by
  constructor
  · apply (isOpen_Ioo.prod isOpen_Ioo).measure_pos volume
    exact ⟨(5/2,1/2),by norm_num⟩
  · intro q h
    exact line_second (h.2.2.trans ((by norm_num : (1:ℝ) < 2).trans h.1.1))

theorem wronskian (Y Z y z K : ℝ → ℝ)
    (hY : ∀ t, HasDerivAt Y (y t) t) (hZ : ∀ t, HasDerivAt Z (z t) t)
    (hy : ∀ t, HasDerivAt y (-K t*Y t) t) (hz : ∀ t, HasDerivAt z (-K t*Z t) t)
    (h0 : y 0*Z 0-z 0*Y 0=1) (r : ℝ) : y r*Z r-z r*Y r=1 := by
  let W (t : ℝ) := y t*Z t-z t*Y t
  have h (t : ℝ) : HasDerivAt W 0 t := by
    have hd := ((hy t).mul (hZ t)).sub ((hz t).mul (hY t))
    simpa only [show -K t*Y t*Z t + y t*z t - (-K t*Z t*Y t + z t*y t) = 0 by ring,
      Pi.sub_apply,Pi.mul_apply,W] using! hd
  exact (is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) r 0).trans h0

theorem boundary_field (Y Z : ℝ → ℝ) (r : ℝ) (hn : Y r ≠ 0)
    (hY : HasDerivAt Y 1 0) (hZ : HasDerivAt Z 0 0) (h0 : Y 0=0) (h1 : Z 0=1) :
    let J (t : ℝ) := Z t - (Z r/Y r)*Y t
    J 0 = 1 ∧ J r = 0 ∧ -deriv J 0 = Z r/Y r := by
  refine ⟨by simp [h0,h1],by simp [hn],?_⟩
  simpa [Pi.sub_def] using! congrArg Neg.neg (hZ.sub (hY.const_mul (Z r/Y r))).deriv

/-- The transverse scalar on a surface is Z/Y for the two fundamental normal
Jacobi solutions. The Wronskian gives strict decrease before a conjugate point. -/
theorem jacobi_strictAnti {D : Set ℝ} (hD : Convex ℝ D) (Y Z y z : ℝ → ℝ)
    (hY : ∀ x ∈ D, HasDerivAt Y (y x) x) (hZ : ∀ x ∈ D, HasDerivAt Z (z x) x)
    (hn : ∀ x ∈ D, Y x ≠ 0) (hw : ∀ x ∈ D, y x*Z x-z x*Y x=1) :
    StrictAntiOn (fun x => Z x/Y x) D := by
  have hd (x : ℝ) (hx : x ∈ D) := (hZ x hx).div (hY x hx) (hn x hx)
  apply strictAntiOn_of_deriv_neg hD (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hm := interior_subset hx
  rw [(hd x hm).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero (hn x hm))
  linarith [hw x hm]

/-- If G is the ambient scalar product with the fixed target, arccos G is
the spherical distance on a unit sphere. Its Hessian along the great circle uses
the radial velocity a and squared speed q. -/
theorem angular_second (G g : ℝ → ℝ) (r a q : ℝ) (hr : 0 < r) (hr' : r < π)
    (hG : ∀ t, HasDerivAt G (g t) t) (h0 : G 0 = cos r)
    (h1 : g 0 = sin r*a) (h2 : HasDerivAt g (-q*cos r) 0) :
    deriv (deriv (fun t => arccos (G t))) 0 = cot r * (q-a^2) := by
  have hs := sin_pos_of_pos_of_lt_pi hr hr'
  have hsq : 1-cos r^2 = sin r^2 := by linarith [sin_sq_add_cos_sq r]
  have hsqrt : √(1-G 0^2) = sin r := by rw [h0,hsq,sqrt_sq hs.le]
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), G t ≠ -1 ∧ G t ≠ 1 := by
    have h := sin_eq_zero_iff_cos_eq (x := r)
    exact ((hG 0).continuousAt.eventually_ne (by rw [h0]; exact fun e => hs.ne' (h.mpr (Or.inr e)))).and
      ((hG 0).continuousAt.eventually_ne (by rw [h0]; exact fun e => hs.ne' (h.mpr (Or.inl e))))
  have he : deriv (fun t => arccos (G t)) =ᶠ[𝓝 0] (fun t => -g t / √(1-G t^2)) := by
    filter_upwards [hnear] with t ht
    change deriv (arccos ∘ G) t = _
    rw [((hasDerivAt_arccos ht.1 ht.2).comp t (hG t)).deriv]
    ring
  have hin := ((hG 0).pow 2).const_sub 1
  have hn : 1-G 0^2 ≠ 0 := by rw [h0,hsq]; positivity
  have hd := h2.neg.div (hin.sqrt hn) (by change √(1-G 0^2) ≠ 0; rw [hsqrt]; exact hs.ne')
  rw [he.deriv_eq]
  refine hd.deriv.trans ?_
  simp only [Pi.pow_apply,Pi.neg_apply]
  rw [hsqrt,h1,h0,Real.cot_eq_cos_div_sin]
  field_simp [hs.ne']
  ring

/-- Great-circle law of cosines differentiated at the observation point. Here c
is the cosine of the angle between the velocity and the ray to the target. -/
theorem great_circle_second (r b c : ℝ) (hr : 0 < r) (hr' : r < π) :
    deriv (deriv (fun t => arccos (cos r*cos (b*t) + sin r*c*sin (b*t)))) 0 =
      cot r * (b^2-(c*b)^2) := by
  let G (t : ℝ) := cos r*cos (b*t) + sin r*c*sin (b*t)
  let g (t : ℝ) := cos r*(-sin (b*t)*b) + sin r*c*(cos (b*t)*b)
  have hb (t : ℝ) : HasDerivAt (fun x : ℝ => b*x) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  have hc (t : ℝ) := (hb t).cos
  have hs (t : ℝ) := (hb t).sin
  apply angular_second G g r (c*b) (b^2) hr hr'
  · exact fun t => ((hc t).const_mul (cos r)).add ((hs t).const_mul (sin r*c))
  · simp [G]
  · simp [g,mul_assoc]
  · have hd := ((((hs 0).neg.mul_const b).const_mul (cos r)).add
      (((hc 0).mul_const b).const_mul (sin r*c)))
    convert hd using 1
    all_goals first | rfl | (simp only [mul_zero,cos_zero,sin_zero,one_mul,zero_mul,neg_zero,add_zero]; ring)

/-- h times the orthogonal projection onto the direction normal to the ray θ. -/
noncomputable def transverse (h θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![h*sin θ^2, -(h*sin θ*cos θ); -(h*sin θ*cos θ), h*cos θ^2]

/-- The quadratic form of the displayed matrix agrees with the great-circle
second derivative for a velocity of length b and direction t. -/
theorem transverse_value (h θ t b : ℝ) :
    let v : Fin 2 → ℝ := ![b*cos t,b*sin t]
    v ⬝ᵥ ((transverse h θ) *ᵥ v) = h*(b^2-(cos (t-θ)*b)^2) := by
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,transverse,Real.cos_sub]
  linear_combination (h*b^2*cos t^2)*(sin_sq_add_cos_sq θ) +
    (h*b^2*sin t^2)*(sin_sq_add_cos_sq θ) + (h*b^2)*(sin_sq_add_cos_sq t)

theorem pair_det (h k θ φ : ℝ) :
    (transverse h θ + transverse k φ).det = h*k*sin (φ-θ)^2 := by
  simp [transverse,Matrix.det_fin_two,Real.sin_sub]
  ring

private theorem ae_angle (θ : ℝ) : ∀ᵐ φ : ℝ, sin (φ-θ) ≠ 0 := by
  filter_upwards [(Set.countable_range (fun i : ℤ => (i:ℝ)*π+θ)).ae_notMem volume] with φ h
  intro he
  obtain ⟨i,hi⟩ := Real.sin_eq_zero_iff.mp he
  exact h ⟨i,by linarith⟩

/-- At fixed directions, the zero set of each strictly decreasing radial
coefficient contains at most one radius. Parallel directions also have measure zero. -/
theorem ae_pair (I J : Set ℝ) (h k : ℝ → ℝ) (hh : StrictAntiOn h I) (hk : StrictAntiOn k J)
    (θ : ℝ) : ∀ᵐ φ : ℝ, ∀ᵐ r : ℝ, ∀ᵐ s : ℝ, r ∈ I → s ∈ J →
        (transverse (h r) θ + transverse (k s) φ).det ≠ 0 := by
  have nonzero (S : Set ℝ) (f : ℝ → ℝ) (hf : StrictAntiOn f S) :
      ∀ᵐ r : ℝ, r ∈ S → f r ≠ 0 := by
    have hsub : Set.Subsingleton {r | r ∈ S ∧ f r = 0} :=
      fun x hx y hy => hf.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
    filter_upwards [hsub.countable.ae_notMem volume] with r hr using fun hm he => hr ⟨hm,he⟩
  filter_upwards [ae_angle θ] with φ hφ
  filter_upwards [nonzero I h hh] with r hr
  filter_upwards [nonzero J k hk] with s hs
  intro hI hJ
  rw [pair_det]
  exact mul_ne_zero (mul_ne_zero (hr hI) (hs hJ)) (pow_ne_zero _ hφ)

theorem hemisphere_pair (θ : ℝ) : ∀ᵐ φ : ℝ, ∀ᵐ r : ℝ, ∀ᵐ s : ℝ,
    r ∈ Ioo 0 π → s ∈ Ioo 0 π →
      (transverse (cot r) θ + transverse (cot s) φ).det ≠ 0 := by
  have h : StrictAntiOn (fun x => cos x/sin x) (Ioo 0 π) :=
    jacobi_strictAnti (convex_Ioo _ _) sin cos cos (fun x => -sin x)
      (fun x _ => hasDerivAt_sin x) (fun x _ => hasDerivAt_cos x)
      (fun x hx => (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne') (fun x _ => by
        nlinarith [sin_sq_add_cos_sq x])
  simpa only [cot_eq_cos_div_sin] using ae_pair _ _ _ _ h h θ

end RadialHessian

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x h
  exact ⟨(RadialHessian.line_pos h).deriv,RadialHessian.line_second h⟩
