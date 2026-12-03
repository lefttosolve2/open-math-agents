import OMAReductions.R_oeis_a266734_R1

-- Euler differentiation in the Laurent algebra proves the two constant-term identities.
-- Credit: @DTitovAI

namespace OMA.A266734

open MvPolynomial

private abbrev Exponent := ℤ × ℤ
private abbrev Laurent := AddMonoidAlgebra ℚ Exponent
private abbrev Poly := MvPolynomial (Fin 2) ℚ

private noncomputable def mon (a : Exponent) : Laurent := AddMonoidAlgebra.single a 1

private theorem mon_mul (a b : Exponent) : mon a * mon b = mon (a + b) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

private noncomputable def ct : Laurent →ₗ[ℚ] ℚ :=
  (Finsupp.lapply 0).comp (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- The Euler derivation associated to a linear function on the exponent group. -/
private noncomputable def eulerLinear (k : Exponent →+ ℚ) : Laurent →ₗ[ℚ] Laurent :=
  (Finsupp.lsum ℚ fun a => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (k a • mon a)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private theorem eulerLinear_mon (k : Exponent →+ ℚ) (a : Exponent) :
    eulerLinear k (mon a) = k a • mon a := by
  change (Finsupp.lsum ℚ _) (Finsupp.single a (1 : ℚ)) = _
  simp

private noncomputable def euler (k : Exponent →+ ℚ) : Derivation ℚ Laurent Laurent :=
  Derivation.mk' (eulerLinear k) <| by
    intro x y
    induction x using AddMonoidAlgebra.induction_on generalizing y with
    | of a =>
      change eulerLinear k (mon a * y) = mon a • eulerLinear k y + y • eulerLinear k (mon a)
      induction y using AddMonoidAlgebra.induction_on with
      | of b =>
        change eulerLinear k (mon a * mon b) =
          mon a • eulerLinear k (mon b) + mon b • eulerLinear k (mon a)
        rw [mon_mul, eulerLinear_mon, eulerLinear_mon, eulerLinear_mon, map_add, add_smul]
        simp only [smul_eq_mul, mul_smul_comm, mon_mul, add_comm b a]
        abel
      | add p q hp hq =>
        simp only [mul_add, map_add, hp, hq, smul_add, add_smul]
        abel
      | smul r p hp =>
        rw [mul_smul_comm, map_smul, hp, smul_add, map_smul, smul_comm, smul_assoc]
    | add p q hp hq =>
      simp only [add_mul, map_add, hp, hq, add_smul, smul_add]
      abel
    | smul r p hp =>
      rw [smul_mul_assoc, map_smul, hp, smul_add, map_smul, smul_assoc, smul_comm r y]

private theorem euler_mon (k : Exponent →+ ℚ) (a : Exponent) :
    euler k (mon a) = k a • mon a := eulerLinear_mon k a

private theorem ct_euler (k : Exponent →+ ℚ) (f : Laurent) : ct (euler k f) = 0 := by
  classical
  induction f using AddMonoidAlgebra.induction_on with
  | of a =>
    change ct (euler k (mon a)) = 0
    rw [euler_mon, map_smul]
    by_cases ha : a = 0
    · subst a
      simp
    · have h : ct (mon a) = 0 := by
        change (Finsupp.single a (1 : ℚ)) 0 = 0
        exact Finsupp.single_eq_of_ne (Ne.symm ha)
      simp [h]
  | add p q hp hq => simp [hp, hq]
  | smul r p hp => simp [hp]

private def first (s : ℤ) : Exponent →+ ℚ where
  toFun a := (s : ℚ) * (a.1 : ℚ)
  map_zero' := by simp
  map_add' a b := by simp [mul_add]

private def second (s : ℤ) : Exponent →+ ℚ where
  toFun a := (s : ℚ) * (a.2 : ℚ)
  map_zero' := by simp
  map_add' a b := by simp [mul_add]

private noncomputable def evalPair (u v : Laurent) : Poly →ₐ[ℚ] Laurent :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then u else v

private theorem evalPair_X0 (u v : Laurent) : evalPair u v (X 0) = u := by
  simp [evalPair]

private theorem evalPair_X1 (u v : Laurent) : evalPair u v (X 1) = v := by
  simp [evalPair]

private theorem chain (D : Derivation ℚ Laurent Laurent) (u v : Laurent) (f : Poly) :
    D (evalPair u v f) = D u * evalPair u v (pderiv 0 f) +
      D v * evalPair u v (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp only [evalPair, aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero, mul_zero, add_zero]
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  | mul_X f i hf =>
    fin_cases i <;> simp [Fin.isValue, Derivation.leibniz, pderiv_X,
      evalPair_X0, evalPair_X1, hf] <;> ring

private noncomputable def weight (x y z : Laurent) : Laurent :=
  (-(1/6) : ℚ) • ((x-y)^2 * (x-z)^2 * (y-z)^2)

/-- Integrate the Euler derivatives of the weighted polynomial. -/
private theorem first_identity (s : ℤ) (hs : (s : ℚ) * (s : ℚ) = 1) (f : Poly) :
    let x := mon (s,0)
    let y := mon (0,s)
    let z := mon (-s,-s)
    let u := x+y+z
    let v := x*y+x*z+y*z
    ct (weight x y z * ((2*u^2-6*v) * evalPair u v (pderiv 0 f) +
      (u*v-9) * evalPair u v (pderiv 1 f) + 8*u * evalPair u v f)) = 0 ∧
    ct (weight x y z * ((u*v-9) * evalPair v u (pderiv 0 f) +
      (2*u^2-6*v) * evalPair v u (pderiv 1 f) + 8*u * evalPair v u f)) = 0 := by
  let x := mon (s,0)
  let y := mon (0,s)
  let z := mon (-s,-s)
  let u := x+y+z
  let v := x*y+x*z+y*z
  let dx := euler (first s)
  let dy := euler (second s)
  let a := 2*x-y-z
  let b := 2*y-x-z
  let D : Derivation ℚ Laurent Laurent := a • dx + b • dy
  have dxx : dx x = x := by simp [dx, x, euler_mon, first, hs]
  have dxy : dx y = 0 := by simp [dx, y, euler_mon, first]
  have dxz : dx z = -z := by simp [dx, z, euler_mon, first, mul_neg, hs]
  have dyx : dy x = 0 := by simp [dy, x, euler_mon, second]
  have dyy : dy y = y := by simp [dy, y, euler_mon, second, hs]
  have dyz : dy z = -z := by simp [dy, z, euler_mon, second, mul_neg, hs]
  have dxa : dx a = 2*x+z := by
    simp [a, map_sub, dxx, dxy, dxz, show (2 : Laurent) = (1 + 1) by ring, add_mul]
  have dyb : dy b = 2*y+z := by
    simp [b, map_sub, dyx, dyy, dyz, show (2 : Laurent) = (1 + 1) by ring, add_mul]
  have hxyz : x*y*z = 1 := by
    rw [show x*y*z = mon ((s,0) + (0,s) + (-s,-s)) by
      simp only [x, y, z, mon_mul]]
    have h : ((s,0) : Exponent) + (0,s) + (-s,-s) = 0 := by ext <;> simp
    rw [h]
    rfl
  have Dx : D x = x * (3*x-u) := by simp [D, dxx, dyx, a, u]; ring
  have Dy : D y = y * (3*y-u) := by simp [D, dxy, dyy, b, u]; ring
  have Dz : D z = z * (3*z-u) := by simp [D, dxz, dyz, a, b, u]; ring
  have Du : D u = 2*u^2-6*v := by
    simp only [u, map_add, Dx, Dy, Dz]
    unfold v
    ring
  have Dv : D v = u*v-9 := by
    simp only [v, map_add, Derivation.leibniz, smul_eq_mul, Dx, Dy, Dz]
    unfold u
    linear_combination -9 * hxyz
  have Dw : D (weight x y z) = 6*u * weight x y z := by
    let c : Laurent := algebraMap ℚ Laurent (-(1/6))
    have dc : D c = 0 := D.map_algebraMap _
    simp only [weight, Algebra.smul_def]
    change D (c * _) = 6*u * (c * _)
    simp only [Derivation.leibniz, pow_two, map_sub, smul_eq_mul, dc, mul_zero, add_zero, Dx, Dy, Dz]
    unfold u
    ring
  let w := weight x y z
  have integrated (F : Laurent) : ct (w * (D F + 8*u*F)) = 0 := by
    have heq : dx (a * (w * F)) + dy (b * (w * F)) = w * (D F + 8*u*F) := by
      rw [dx.leibniz a (w*F), dy.leibniz b (w*F), dxa, dyb]
      simp only [smul_eq_mul]
      have hD (m : Laurent) : a * dx m + b * dy m = D m := by simp [D]
      calc
        _ = D (w*F) + 2*u*(w*F) := by rw [← hD]; unfold u; ring
        _ = _ := by
          rw [Derivation.leibniz, show D w = 6*u*w from Dw]
          simp only [smul_eq_mul]
          ring
    rw [← heq, map_add, ct_euler, ct_euler, add_zero]
  constructor
  · have hh := integrated (evalPair u v f)
    rw [chain D u v f, Du, Dv] at hh
    exact hh
  · have hh := integrated (evalPair v u f)
    rw [chain D v u f, Du, Dv] at hh
    exact hh

private theorem both_identities (f : Poly) :
    let x := mon (1,0)
    let y := mon (0,1)
    let z := mon (-1,-1)
    let u := x+y+z
    let v := x*y+x*z+y*z
    ct (weight x y z * ((2*u^2-6*v) * evalPair u v (pderiv 0 f) +
      (u*v-9) * evalPair u v (pderiv 1 f) + 8*u * evalPair u v f)) = 0 ∧
    ct (weight x y z * ((u*v-9) * evalPair u v (pderiv 0 f) +
      (2*v^2-6*u) * evalPair u v (pderiv 1 f) + 8*v * evalPair u v f)) = 0 := by
  refine ⟨(first_identity 1 (by norm_num) f).1, ?_⟩
  let x := mon (1,0)
  let y := mon (0,1)
  let z := mon (-1,-1)
  let x' := mon (-1,0)
  let y' := mon (0,-1)
  let z' := mon (1,1)
  have hx : x' = y*z := by dsimp only [y, z]; rw [mon_mul]; rfl
  have hy : y' = x*z := by dsimp only [x, z]; rw [mon_mul]; rfl
  have hz : z' = x*y := by dsimp only [x, y]; rw [mon_mul]; rfl
  have hxyz : x*y*z = 1 := by dsimp only [x, y, z]; rw [mon_mul, mon_mul]; rfl
  have hu : x'+y'+z' = x*y+x*z+y*z := by rw [hx, hy, hz]; ring
  have hv : x'*y'+x'*z'+y'*z' = x+y+z := by
    rw [hx, hy, hz]
    linear_combination (x+y+z)*hxyz
  have hw : weight x' y' z' = weight x y z := by
    rw [hx, hy, hz]
    unfold weight
    congr 1
    have h : (x*y*z)^2 = 1 := by simp [hxyz]
    linear_combination ((x-y)^2 * (x-z)^2 * (y-z)^2) * h
  have h := (first_identity (-1) (by norm_num) f).2
  change ct (weight x' y' z' * (
    ((x'+y'+z')*(x'*y'+x'*z'+y'*z')-9) * evalPair (x'*y'+x'*z'+y'*z') (x'+y'+z') (pderiv 0 f) +
    (2*(x'+y'+z')^2-6*(x'*y'+x'*z'+y'*z')) * evalPair (x'*y'+x'*z'+y'*z') (x'+y'+z') (pderiv 1 f) +
    8*(x'+y'+z') * evalPair (x'*y'+x'*z'+y'*z') (x'+y'+z') f)) = 0 at h
  rw [hu, hv, hw, mul_comm (x*y+x*z+y*z) (x+y+z)] at h
  exact h

end OMA.A266734

open MvPolynomial OMA.A266734 in
theorem OMA.solution : OMA.R_oeis_a266734_R1.H2 := by
  intro f
  let x := mon (1,0)
  let y := mon (0,1)
  let z := mon (-1,-1)
  let sub := evalPair (x+y+z) (x*y+x*z+y*z)
  let w := weight x y z
  let U : Poly := X 0
  let V : Poly := X 1
  change ct (w * sub ((2*U^2-6*V)*pderiv 0 f + (U*V-9)*pderiv 1 f + 8*U*f)) = 0 ∧
    ct (w * sub ((U*V-9)*pderiv 0 f + (2*V^2-6*U)*pderiv 1 f + 8*V*f)) = 0
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, U, V, sub, evalPair_X0, evalPair_X1]
  exact both_identities f
