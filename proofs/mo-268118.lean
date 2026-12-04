import OMAStatements.S_mo_268118

open Complex Filter Topology in
set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_268118.main := by
  intro a b c d p q x f hp hq hx hf
  let α := (1-a)/2
  let w (t : ℂ) := t^p
  let z (t : ℂ) := t^q
  let u (t : ℂ) := t^α * Complex.exp (-(b*w t/p))
  let H (t : ℂ) := α-b*w t
  let B (t : ℂ) := H t*f (z t) + q*z t*deriv f (z t)
  let y (t : ℂ) := u t * f (z t)
  have x0 := slitPlane_ne_zero hx
  have power (s t : ℂ) (ht : t ∈ slitPlane) : HasDerivAt (fun v : ℂ => v^s) (s*t^s/t) t := by
    apply (Complex.hasStrictDerivAt_cpow_const (c:=s) ht).hasDerivAt.congr_deriv
    rw [Complex.cpow_sub _ _ (slitPlane_ne_zero ht),Complex.cpow_one]
    ring
  have du (t : ℂ) (ht : t ∈ slitPlane) : HasDerivAt u (u t*H t/t) t := by
    apply ((power α t ht).mul ((((power p t ht).const_mul b).div_const p).neg.cexp)).congr_deriv
    unfold u H w
    simp only [Pi.neg_apply, Pi.mul_apply, id_eq]
    field_simp [hp,slitPlane_ne_zero ht]
    ring
  have dy (t : ℂ) (ht : t ∈ slitPlane) (fd : DifferentiableAt ℂ f (z t)) :
      HasDerivAt y (u t*B t/t) t := by
    apply ((du t ht).mul (fd.hasDerivAt.comp t (power q t ht))).congr_deriv
    dsimp [B,z]
    ring
  have df := hf.differentiableAt (by norm_num)
  have df' := (hf.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have near : deriv y =ᶠ[𝓝 x] fun t => u t * B t / t := by
    have ev := (power q x hx).continuousAt.tendsto.eventually (hf.eventually (by norm_num))
    filter_upwards [isOpen_slitPlane.mem_nhds hx, ev] with t ht hft
    exact (dy t ht (hft.differentiableAt (by norm_num))).deriv
  let zp := q*z x/x
  let wp := p*w x/x
  let bp := -(b*wp)*f (z x) + H x*(deriv f (z x)*zp) +
    (q*zp)*deriv f (z x) + (q*z x)*(deriv (deriv f) (z x)*zp)
  have z' : HasDerivAt z zp x := power q x hx
  have w' : HasDerivAt w wp x := power p x hx
  have h' : HasDerivAt H (-(b*wp)) x := by
    exact (w'.const_mul b).const_sub α
  have b' : HasDerivAt B bp x := by
    apply ((h'.mul (df.hasDerivAt.comp x z')).add ((z'.const_mul q).mul (df'.hasDerivAt.comp x z'))).congr_deriv
    dsimp [bp]; ring
  have d₂ := ((((du x hx).mul b').div (hasDerivAt_id x) x0).congr_of_eventuallyEq near).deriv
  have expr (v : ℂ) : x^(2*v) = (x^v)^2 := by rw [two_mul,Complex.cpow_add _ _ x0,pow_two]
  have un : u x ≠ 0 := mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl x0)) (Complex.exp_ne_zero _)
  change x^2*deriv (deriv y) x + x*(a+2*b*w x)*deriv y x +
    (c+d*x^(2*q)+b*(a+p-1)*w x+b^2*x^(2*p))*y x = 0 ↔ _
  rw [d₂,(dy x hx df).deriv,expr q,expr p]
  change _ ↔ (z x)^2*deriv (deriv f) (z x) + z x*deriv f (z x) +
    ((d*(z x)^2+c-α^2)/q^2)*f (z x) = 0
  let rhs := (z x)^2*deriv (deriv f) (z x) + z x*deriv f (z x) +
    ((d*(z x)^2+c-α^2)/q^2)*f (z x)
  have alg : ((u x*H x/x*B x+u x*bp)*x-u x*B x*1)/x^2*x^2 +
      x*(a+2*b*w x)*(u x*B x/x) +
      (c+d*(z x)^2+b*(a+p-1)*w x+b^2*(w x)^2)*y x = (u x*q^2)*rhs := by
    dsimp only [bp,zp,wp,B,H,y,rhs,α]
    field_simp [x0,hq]
    ring
  rw [mul_comm (x^2)]
  change _ = 0 ↔ rhs = 0
  simp only [id_eq,Pi.mul_apply]
  change ((u x*H x/x*B x+u x*bp)*x-u x*B x*1)/x^2*x^2 +
    x*(a+2*b*w x)*(u x*B x/x) + (c+d*(z x)^2+b*(a+p-1)*w x+b^2*(w x)^2)*y x = 0 ↔ rhs = 0
  rw [alg, mul_eq_zero]
  simp [un,hq]
