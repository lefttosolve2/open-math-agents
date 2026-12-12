import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Independent explicit two-isogeny and height descent for the affine positive sextic of Nils Bruin, On Powers as Sums of Two Cubes, ANTS 2000. -/

/-! The Euclidean ring ℤ[√−2] and its embedding in ℚ(√−2) used for a
two-isogeny descent. Division rounds both coefficients of x/y. -/

namespace BealLayers.CubicSextic

abbrev O := Zsqrtd (-2)
abbrev K := QuadraticAlgebra ℚ (-2) 0

instance : Fact (∀ r : ℚ, r^2≠ -2+0*r) := ⟨fun r => by nlinarith [sq_nonneg r]⟩

def k : O := ⟨0,1⟩
def normN (z : O) : ℕ := z.norm.natAbs

theorem norm_formula (z : O) : z.norm=z.re^2+2*z.im^2 := by
  rw [Zsqrtd.norm]; ring

@[simp] theorem cast_normN (z : O) : (normN z:ℤ)=z.norm :=
  Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) z)

@[simp] theorem normN_mul (x y : O) : normN (x*y)=normN x*normN y := by
  simp [normN,Zsqrtd.norm_mul,Int.natAbs_mul]

def embed : O →+* K where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by ext <;> rfl
  map_zero' := by ext <;> rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem embed_injective : Function.Injective embed := by
  intro a b h
  apply Zsqrtd.ext
  · have e := congrArg QuadraticAlgebra.re h
    change (a.re:ℚ)=(b.re:ℚ) at e
    exact_mod_cast e
  · have e := congrArg QuadraticAlgebra.im h
    change (a.im:ℚ)=(b.im:ℚ) at e
    exact_mod_cast e

private def quo (x y : O) : O :=
  ⟨round (((x*star y).re:ℚ)/y.norm),round (((x*star y).im:ℚ)/y.norm)⟩

private def rem (x y : O) := x-y*quo x y

private theorem round_bound (a b : ℤ) (hb : 0<b) :
    4*(a-b*round ((a:ℚ)/b))^2 ≤ b^2 := by
  let q := round ((a:ℚ)/b)
  have pos : (0:ℚ)<b := by exact_mod_cast hb
  obtain ⟨lo,hi⟩ := abs_le.mp (abs_sub_round ((a:ℚ)/b))
  have hh := (div_le_iff₀ pos).mp (show (a:ℚ)/b ≤ q+1/2 by dsimp [q]; linarith)
  have hl := (le_div_iff₀ pos).mp (show (q:ℚ)-1/2 ≤ a/b by dsimp [q]; linarith)
  have sq := mul_nonneg (show (0:ℚ)≤b+2*(a-b*q) by linarith)
    (show (0:ℚ)≤b-2*(a-b*q) by linarith)
  change 4*(a-b*q)^2≤b^2
  exact_mod_cast (show (4:ℚ)*((a:ℚ)-b*q)^2≤b^2 by nlinarith)

private theorem rem_small (x y : O) (hy : y≠0) : normN (rem x y)<normN y := by
  have yp : 0<y.norm := lt_of_le_of_ne (Zsqrtd.norm_nonneg (by decide) y)
    (Ne.symm (fun h => hy ((Zsqrtd.norm_eq_zero_iff (by decide) y).mp h)))
  let t := x*star y
  have rr := round_bound t.re y.norm yp
  have ri := round_bound t.im y.norm yp
  have remprod : (rem x y)*star y=t-(y.norm:O)*quo x y := by
    dsimp only [rem,t]
    rw [Zsqrtd.norm_eq_mul_conj]
    ring
  have np : (rem x y).norm*y.norm=(t.re-y.norm*(quo x y).re)^2+
      2*(t.im-y.norm*(quo x y).im)^2 := by
    rw [← Zsqrtd.norm_conj y, ← Zsqrtd.norm_mul,remprod,norm_formula]
    simp
  change 4*(t.re-y.norm*(quo x y).re)^2 ≤ y.norm^2 at rr
  change 4*(t.im-y.norm*(quo x y).im)^2 ≤ y.norm^2 at ri
  have strict : (rem x y).norm<y.norm := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right h yp.le
    nlinarith [sq_pos_of_pos yp]
  exact_mod_cast (show (normN (rem x y):ℤ)<normN y by simpa using strict)

instance weuclid : EuclideanDomain O :=
  { (inferInstance : CommRing O), (inferInstance : Nontrivial O) with
    quotient := quo
    remainder := rem
    quotient_zero := by intro a; ext <;> simp [quo]
    quotient_mul_add_remainder_eq := by intro a b; dsimp [rem]; ring
    r := fun x y => normN x < normN y
    r_wellFounded := (measure normN).wf
    remainder_lt := rem_small
    mul_left_not_lt := by
      intro a b hb
      have bn : 0<normN b := by
        apply Nat.pos_of_ne_zero
        intro zero
        apply hb ((Zsqrtd.norm_eq_zero_iff (by decide) b).mp ?_)
        have h := congrArg (fun n : ℕ => (n:ℤ)) zero
        simpa using h
      change ¬ normN (a*b)<normN a
      rw [normN_mul]
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ bn) }

def normK (z : K) : ℚ := z.re^2+2*z.im^2
def psi (w : K) : K := -(w^2+4*w+2)/(2*w)
def invT (w : K) : K := 2/w
def Admissible (w : K) : Prop := w≠0 ∧ ∃ y : K, y^2=(2+embed k)*w*(w^2+4*w+2)

@[simp] theorem embed_zero_iff {a : O} : embed a=0 ↔ a=0 := by
  exact embed_injective.eq_iff' (map_zero embed)

theorem reduced_rep (x : K) : ∃ a b : O, b ≠ 0 ∧ IsRelPrime a b ∧ x=embed a/embed b := by
  let m := x.re.den
  let n := x.im.den
  let A : O := ⟨x.re.num*n,x.im.num*m⟩
  let B : O := ⟨(m:ℤ)*n,0⟩
  have m0 : m≠0 := x.re.den_ne_zero
  have n0 : n≠0 := x.im.den_ne_zero
  have B0 : B≠0 := by
    intro h
    have hh := congrArg Zsqrtd.re h
    change (m:ℤ)*n=0 at hh
    exact (mul_ne_zero (by exact_mod_cast m0) (by exact_mod_cast n0)) hh
  have den (y : ℚ) : (y.num:ℚ)=y*y.den :=
    (div_eq_iff (by exact_mod_cast y.den_ne_zero)).mp y.num_div_den
  have first : x*embed B=embed A := by
    ext
    · change x.re*((m:ℤ)*n:ℤ)+(-2:ℚ)*x.im*0 = ((x.re.num*(n:ℤ):ℤ):ℚ)
      push_cast
      rw [den x.re]
      dsimp [m]; ring
    · change x.re*0+x.im*((m:ℤ)*n:ℤ)+0*x.im*0 = ((x.im.num*(m:ℤ):ℤ):ℚ)
      push_cast
      rw [den x.im]
      dsimp [n]; ring
  obtain ⟨a,b,d,hcop,hA,hB⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B B0
  have d0 : d≠0 := by intro h; exact B0 (by simpa [h] using hB.symm)
  have b0 : b≠0 := by intro h; exact B0 (by simpa [h] using hB.symm)
  refine ⟨a,b,b0,hcop,(eq_div_iff (mt embed_zero_iff.mp b0)).mpr ?_⟩
  rw [← hB,← hA,map_mul,map_mul] at first
  exact mul_left_cancel₀ (mt embed_zero_iff.mp d0) (by linear_combination first)

end BealLayers.CubicSextic

/-! Square classes in the explicit two-isogeny descent. -/

namespace BealLayers.CubicSextic

def π₃ : O := 1-k
def D : O := 2+k
def A : O := 4*D
def B : O := 2*D^2

@[simp] theorem k_sq : k^2 = -2 := by decide
@[simp] theorem D_ne : D ≠ 0 := by decide
@[simp] theorem B_ne : B ≠ 0 := by decide
theorem B_factor : B = -(k^4*π₃^2) := by decide

theorem integral_root {z : K} {n : O} (h : z^2=embed n) : ∃ t : O, embed t=z := by
  obtain ⟨a,b,b0,hco,rfl⟩ := reduced_rep z
  have nz : embed b≠0 := mt embed_zero_iff.mp b0
  have e : a^2=n*b^2 := by
    apply embed_injective
    simp only [map_pow,map_mul]
    field_simp [nz] at h
    simpa [mul_comm] using h
  have bd : b ∣ a^2 := ⟨n*b, by rw [e]; ring⟩
  obtain ⟨u,eu⟩ := hco.symm.pow_right.isUnit_of_dvd bd
  subst b
  refine ⟨a*↑u⁻¹,(eq_div_iff nz).mpr ?_⟩
  rw [← map_mul]
  simp [mul_assoc]

theorem norm_one_unit {a : O} (h : IsUnit a) : a=1 ∨ a= -1 := by
  obtain ⟨u,rfl⟩ := h
  have e := normN_mul (u:O) (↑u⁻¹:O)
  have ee1 : normN (u:O)*normN (↑u⁻¹:O)=1 := by rw [←e,Units.mul_inv]; rfl
  have en : normN (u:O)=1 := (Nat.dvd_one.mp ⟨normN (↑u⁻¹:O),ee1.symm⟩)
  have ee := congrArg (fun n : ℕ => (n:ℤ)) en
  rw [cast_normN,norm_formula] at ee
  change (u:O).re^2+2*(u:O).im^2=1 at ee
  have imz : (u:O).im=0 := by
    by_contra ne
    have := sq_pos_of_ne_zero ne
    nlinarith [sq_nonneg (u:O).re,sq_nonneg (u:O).im]
  rw [imz] at ee
  have hpm : ((u:O).re-1)*((u:O).re+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hpm with h | h
  · left; apply Zsqrtd.ext <;> simp_all <;> omega
  · right; apply Zsqrtd.ext <;> simp_all <;> omega

private theorem unit_of_norm_one {a : O} (h : normN a=1) : IsUnit a := by
  have e := congrArg (fun n : ℕ => (n:ℤ)) h
  simp only [cast_normN,Nat.cast_one] at e
  apply isUnit_iff_exists_inv.mpr
  use star a
  rw [← Zsqrtd.norm_eq_mul_conj,e]; rfl

private theorem prime_of_norm {p : O} (hn : Nat.Prime (normN p)) : Prime p := by
  apply Irreducible.prime
  refine ⟨?_,?_⟩
  · intro hu
    rcases norm_one_unit hu with rfl|rfl <;> exact (by decide : ¬ Nat.Prime 1) hn
  · intro a b e
    have he := congrArg normN e
    rw [normN_mul] at he
    rcases (Nat.prime_mul_iff.mp (show Nat.Prime (normN a*normN b) from he ▸ hn)) with h|h
    · exact Or.inr (unit_of_norm_one h.2)
    · exact Or.inl (unit_of_norm_one h.2)

theorem prime_k : Prime k := prime_of_norm (by decide)
theorem prime_π₃ : Prime π₃ := prime_of_norm (by decide)

private theorem common_divisor {p q d : O} (co : IsRelPrime p q)
    (h1 : d∣p*q) (h2 : d∣p^2+A*p*q+B*q^2) : d∣B := by
  have dq : IsRelPrime d q := by
    intro t td tq
    have tf := td.trans h2
    have t1 : t∣A*p*q := tq.trans (dvd_mul_left q _)
    have t2 : t∣B*q^2 := tq.trans ⟨B*q,by ring⟩
    have tp : t∣p^2 := by
      convert dvd_sub (dvd_sub tf t2) t1 using 1 <;> ring
    exact co.symm.pow_right tq tp
  have dp := dq.dvd_of_dvd_mul_right h1
  have t1 : d∣p^2 := dp.trans ⟨p,by ring⟩
  have t2 : d∣A*p*q := dp.trans ⟨A*q,by ring⟩
  have db : d∣B*q^2 := by
    convert dvd_sub (dvd_sub h2 t1) t2 using 1 <;> ring
  exact dq.pow_right.dvd_of_dvd_mul_right db

/-- For a point on the elliptic curve the square class of its first
coordinate has an integral representative dividing the constant B. -/
theorem divisor_square_class {x y : K} (x0 : x≠0)
    (h : y^2=x*(x^2+embed A*x+embed B)) :
    ∃ d : O, d∣B ∧ ∃ r : K, x=embed d*r^2 := by
  obtain ⟨p,q,q0,co,rfl⟩ := reduced_rep x
  have qn : embed q≠0 := mt embed_zero_iff.mp q0
  have p0 : p≠0 := by rintro rfl; simp at x0
  let F := p^2+A*p*q+B*q^2
  have eq : (y*embed q^2)^2=embed ((p*q)*F) := by
    simp only [F,map_mul,map_pow,map_add]
    field_simp [qn] at h
    linear_combination (embed q)*h
  obtain ⟨l,s,d,lc,hl,hs⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors (p*q) (mul_ne_zero p0 q0) F
  have db := common_divisor co (show d∣p*q from ⟨l,hl.symm⟩) ⟨s,hs.symm⟩
  have d0 : d≠0 := by intro h; exact B_ne (zero_dvd_iff.mp (h ▸ db))
  have dn : embed d≠0 := mt embed_zero_iff.mp d0
  obtain ⟨z,hz⟩ := integral_root (z:=y*embed q^2/embed d) (n:=l*s) (by
    rw [div_pow,eq,div_eq_iff (pow_ne_zero _ dn),← map_pow,← map_mul]
    apply congrArg embed
    rw [←hl,←hs]; ring)
  have zsq : l*s=z^2 := by
    apply embed_injective
    rw [map_pow,hz,div_pow,eq,eq_div_iff (pow_ne_zero _ dn),← map_pow,←map_mul]
    apply congrArg embed
    rw [←hl,←hs]; ring
  letI := UniqueFactorizationMonoid.toGCDMonoid O
  obtain ⟨a,u,eu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr lc) zsq
  refine ⟨d*(u:O),?_,embed a/embed q,?_⟩
  · exact (u.isUnit.mul_right_dvd.mpr db)
  · field_simp [qn]
    have ee := congrArg embed hl
    rw [←eu] at ee
    simp only [map_mul,map_pow] at *
    linear_combination -ee

end BealLayers.CubicSextic

/-! Integral quartics and the two finite local square-class tests. -/

namespace BealLayers.CubicSextic

def Supported (d : O) : Prop :=
  d=1 ∨ d= -1 ∨ d=k ∨ d= -k ∨ d=π₃ ∨ d= -π₃ ∨ d=k*π₃ ∨ d= -(k*π₃)

private theorem absorb_even (u : Oˣ) (i j : ℕ) (r : K) :
    ∃ d : O, Supported d ∧ ∃ s : K,
      embed (k^i*π₃^j*(u:O))*r^2=embed d*s^2 := by
  let d := k^(i%2)*π₃^(j%2)*(u:O)
  have hi : i%2=0 ∨ i%2=1 := by omega
  have hj : j%2=0 ∨ j%2=1 := by omega
  have hu := norm_one_unit u.isUnit
  refine ⟨d,?_,embed (k^(i/2)*π₃^(j/2))*r,?_⟩
  · rcases hi with hi|hi <;> rcases hj with hj|hj <;> rcases hu with hu|hu <;>
      simp [d,Supported,hi,hj,hu]
  · dsimp [d]
    simp only [map_mul,map_pow]
    conv_lhs => rw [show i=i%2+i/2*2 by omega, show j=j%2+j/2*2 by omega]
    rw [pow_add,pow_add,pow_mul,pow_mul]; ring

theorem reduce_to_eight {x y : K} (x0 : x≠0)
    (h : y^2=x*(x^2+embed A*x+embed B)) :
    ∃ d : O, Supported d ∧ ∃ r : K, x=embed d*r^2 := by
  obtain ⟨v,vb,r,hx⟩ := divisor_square_class x0 h
  rw [B_factor,dvd_neg] at vb
  obtain ⟨a,b,ha,hb,e⟩ := exists_dvd_and_dvd_of_dvd_mul vb
  obtain ⟨i,_,ai⟩ := (dvd_prime_pow prime_k 4).mp ha
  obtain ⟨j,_,bj⟩ := (dvd_prime_pow prime_π₃ 2).mp hb
  obtain ⟨u,hu⟩ := (ai.mul_mul bj).symm
  rw [e,←hu] at hx
  exact hx ▸ absorb_even u i j r

theorem primitive_quartic {d c : O} {x y r : K} (x0 : x≠0)
    (h : y^2=x*(x^2+embed A*x+embed B)) (dc : d*c=B) (hx : x=embed d*r^2) :
    ∃ m e w : O, IsRelPrime m e ∧ w^2=d*m^4+A*m^2*e^2+c*e^4 := by
  obtain ⟨m,e,e0,co,hr⟩ := reduced_rep r
  have dn : embed d≠0 := by intro z; rw [hx,z,zero_mul] at x0; contradiction
  have mn : embed m≠0 := by intro z; rw [hx,hr,z,zero_div] at x0; simp at x0
  have en : embed e≠0 := mt embed_zero_iff.mp e0
  have sq : (y*embed e^3/(embed d*embed m))^2 =
      embed (d*m^4+A*m^2*e^2+c*e^4) := by
    rw [hx,hr,←dc,map_mul] at h
    simp only [map_add,map_mul,map_pow]
    field_simp [en,mn,dn] at h ⊢
    linear_combination h
  obtain ⟨w,hw⟩ := integral_root sq
  refine ⟨m,e,w,co,embed_injective ?_⟩
  rw [map_pow,hw,sq]

private abbrev AtTwo := QuadraticAlgebra (ZMod 4) (-2) 0
private instance : Fintype AtTwo := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-2) 0).symm

private def redTwo : O →+* AtTwo where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by ext <;> rfl
  map_zero' := by ext <;> rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

private def redNine : O →+* ZMod 9 where
  toFun z := (z.re:ZMod 9)+4*z.im
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp
    have hh : (4:ZMod 9)^2= -2 := by decide
    linear_combination - (x.im:ZMod 9)*(y.im:ZMod 9)*hh

private def oddAtTwo (m : AtTwo) : Prop := m.re=1 ∨ m.re=3
private instance (m : AtTwo) : Decidable (oddAtTwo m) := inferInstanceAs (Decidable (_ ∨ _))
private def unitAtThree (a : ZMod 9) : Prop := a≠0 ∧ a≠3 ∧ a≠6
private instance (a : ZMod 9) : Decidable (unitAtThree a) := inferInstanceAs (Decidable (_ ∧ _))

private theorem k_dvd_of_even {m : O} (h : ¬ oddAtTwo (redTwo m)) : k∣m := by
  have hh : (ZMod.castHom (by decide : 2∣4) (ZMod 2)) ((m.re:ZMod 4))=0 :=
    (by decide : ∀ a : ZMod 4, ¬(a=1 ∨ a=3) → ZMod.castHom (by decide : 2∣4) (ZMod 2) a=0) _ h
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  obtain ⟨t,ht⟩ := hh
  refine ⟨⟨m.im,-t⟩,?_⟩
  ext <;> simp [k,ht]

private theorem π₃_dvd_of_red {m : O} (h : ¬ unitAtThree (redNine m)) : π₃∣m := by
  have hh : (ZMod.castHom (by decide : 3∣9) (ZMod 3)) (redNine m)=0 :=
    (by decide : ∀ a : ZMod 9, ¬unitAtThree a → ZMod.castHom (by decide : 3∣9) (ZMod 3) a=0) _ h
  change ZMod.castHom _ (ZMod 3) ((m.re:ZMod 9)+4*(m.im:ZMod 9))=0 at hh
  simp only [map_add,map_mul,map_ofNat,map_intCast] at hh
  rw [show (4:ZMod 3)=1 by decide,one_mul,← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  obtain ⟨t,ht⟩ := hh
  refine ⟨⟨t-m.im,t⟩,?_⟩
  ext <;> simp [π₃,k] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem dyadic_finite :
    ∀ m e z : AtTwo, oddAtTwo m ∨ oddAtTwo e →
    z^2≠redTwo k*m^4+redTwo A*m^2*e^2+redTwo (-(k^3*π₃^2))*e^4 ∧
    z^2≠redTwo (-k)*m^4+redTwo A*m^2*e^2+redTwo (k^3*π₃^2)*e^4 ∧
    z^2≠redTwo (k*π₃)*m^4+redTwo A*m^2*e^2+redTwo (-(k^3*π₃))*e^4 ∧
    z^2≠redTwo (-(k*π₃))*m^4+redTwo A*m^2*e^2+redTwo (k^3*π₃)*e^4 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem triadic_finite :
    ∀ m e z : ZMod 9, unitAtThree m ∨ unitAtThree e →
    z^2≠redNine π₃*m^4+redNine A*m^2*e^2+redNine (-(k^4*π₃))*e^4 ∧
    z^2≠redNine (-π₃)*m^4+redNine A*m^2*e^2+redNine (k^4*π₃)*e^4 := by decide

private theorem two_obstruction {d c m e z : O} (co : IsRelPrime m e)
    (hc : (d=k ∧ c= -(k^3*π₃^2)) ∨ (d= -k ∧ c=k^3*π₃^2) ∨
      (d=k*π₃ ∧ c= -(k^3*π₃)) ∨ (d= -(k*π₃) ∧ c=k^3*π₃)) :
    z^2≠d*m^4+A*m^2*e^2+c*e^4 := by
  intro eqn
  have hr := congrArg redTwo eqn
  simp only [map_pow,map_mul,map_add] at hr
  have prim : oddAtTwo (redTwo m) ∨ oddAtTwo (redTwo e) := by
    by_contra! hh
    exact prime_k.not_unit (co (k_dvd_of_even hh.1) (k_dvd_of_even hh.2))
  obtain ⟨h1,h2,h3,h4⟩ := dyadic_finite _ _ (redTwo z) prim
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h1 hr
  · exact h2 hr
  · exact h3 hr
  · exact h4 hr

private theorem three_obstruction {d c m e z : O} (co : IsRelPrime m e)
    (hc : (d=π₃ ∧ c= -(k^4*π₃)) ∨ (d= -π₃ ∧ c=k^4*π₃)) :
    z^2≠d*m^4+A*m^2*e^2+c*e^4 := by
  intro eqn
  have hr := congrArg redNine eqn
  simp only [map_pow,map_mul,map_add] at hr
  have prim : unitAtThree (redNine m) ∨ unitAtThree (redNine e) := by
    by_contra! hh
    exact prime_π₃.not_unit (co (π₃_dvd_of_red hh.1) (π₃_dvd_of_red hh.2))
  obtain ⟨h1,h2⟩ := triadic_finite _ _ (redNine z) prim
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h1 hr
  · exact h2 hr

/-- The local Selmer image consists of the two possible unit classes. -/
theorem square_or_neg_square {x y : K} (x0 : x≠0)
    (h : y^2=x*(x^2+embed A*x+embed B)) :
    (∃ q : K, x=q^2) ∨ (∃ q : K, -x=q^2) := by
  obtain ⟨d,hd,r,hr⟩ := reduce_to_eight x0 h
  have kill (c : O) (dc : d*c=B)
      (localTest : ∀ {m e z : O}, IsRelPrime m e → z^2≠d*m^4+A*m^2*e^2+c*e^4) : False := by
    obtain ⟨m,e,z,hco,eqn⟩ := primitive_quartic x0 h dc hr
    exact localTest hco eqn
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨r,by simpa using hr⟩
  · exact Or.inr ⟨r,by simp at hr; rw [hr,neg_neg]⟩
  · exact (kill (-(k^3*π₃^2)) (by decide) (fun h => two_obstruction h (by tauto))).elim
  · exact (kill (k^3*π₃^2) (by decide) (fun h => two_obstruction h (by tauto))).elim
  · exact (kill (-(k^4*π₃)) (by decide) (fun h => three_obstruction h (by tauto))).elim
  · exact (kill (k^4*π₃) (by decide) (fun h => three_obstruction h (by tauto))).elim
  · exact (kill (-(k^3*π₃)) (by decide) (fun h => two_obstruction h (by tauto))).elim
  · exact (kill (k^3*π₃) (by decide) (fun h => two_obstruction h (by tauto))).elim

end BealLayers.CubicSextic

/-! Explicit coordinate formulas for the two-isogeny over ℚ(√−2). -/

namespace BealLayers.CubicSextic

@[simp] theorem embed_two : embed 2=2 := by decide
@[simp] theorem embed_four : embed 4=4 := by decide

theorem root_sq : (embed k)^2= -2 := by rw [←map_pow,k_sq]; simp
theorem D_map : embed D=2+embed k := by simp [D]
theorem A_map : embed A=4*embed D := by simp [A]
theorem B_map : embed B=2*(embed D)^2 := by simp [B]
theorem D_map_ne : embed D≠0 := mt embed_zero_iff.mp D_ne

private theorem no_sqrt_two (z : K) : z^2≠2 := by
  intro eqn
  have re := congrArg QuadraticAlgebra.re eqn
  have im := congrArg QuadraticAlgebra.im eqn
  simp [sq] at re im
  change z.re*z.re+ -(2*z.im*z.im)=2 at re
  change z.re*z.im+z.im*z.re=0 at im
  have either : z.re=0 ∨ z.im=0 := by
    apply mul_eq_zero.mp
    linarith [mul_comm z.re z.im]
  rcases either with h|h
  · rw [h] at re
    nlinarith [sq_nonneg z.im]
  · have h2 : IsSquare (2:ℚ) := ⟨z.re,by rw [h] at re; nlinarith⟩
    exact (by norm_num : ¬ IsSquare (2:ℕ)) ((Rat.isSquare_natCast_iff (n:=2)).mp h2)

private theorem quadratic_ne (w : K) : w^2+4*w+2≠0 := by
  intro hh; apply no_sqrt_two (w+2); linear_combination hh

theorem psi_invT {w : K} (h : w≠0) : psi (invT w)=psi w := by
  dsimp [psi,invT]; field_simp; ring

theorem admissible_psi {w : K} (h : Admissible w) : Admissible (psi w) := by
  obtain ⟨w0,z,hz⟩ := h
  have hn := quadratic_ne w
  refine ⟨div_ne_zero (neg_ne_zero.mpr hn) (mul_ne_zero (by norm_num) w0),
    embed k*z*(w^2-2)/(4*w^2),?_⟩
  dsimp [psi]
  field_simp [w0]
  ring_nf
  rw [hz,root_sq]
  ring

theorem admissible_invT {w : K} (h : Admissible w) : Admissible (invT w) := by
  obtain ⟨w0,z,hz⟩ := h
  refine ⟨div_ne_zero (by norm_num) w0,2*z/w^2,?_⟩
  dsimp [invT]
  field_simp [w0]
  linear_combination hz

private theorem scaled_point {w z : K} (h : z^2=(2+embed k)*w*(w^2+4*w+2)) :
    (embed D*z)^2=(embed D*w)*((embed D*w)^2+embed A*(embed D*w)+embed B) := by
  rw [←D_map] at h
  rw [A_map,B_map]
  linear_combination (embed D)^2*h

private theorem predecessor_of_square {w z q : K}
    (hw : w≠0) (hz : z^2=(2+embed k)*w*(w^2+4*w+2)) (hq : embed D*w=q^2) :
    ∃ a : K, Admissible a ∧ psi a=w := by
  let d := embed D
  have dn : d≠0 := D_map_ne
  have qn : q≠0 := by intro h; rw [h,zero_pow (by decide)] at hq; exact (mul_ne_zero dn hw) hq
  let t := d*z/q
  have tsq : t^2=(d*w)^2+4*d*(d*w)+2*d^2 := by
    have es := scaled_point hz
    rw [A_map,B_map,hq] at es
    dsimp [t]
    rw [div_pow,div_eq_iff (pow_ne_zero _ qn)]
    change (embed D*z)^2 = _
    dsimp [d]; rw [hq]
    linear_combination es
  let r := t-(2*d+d*w)
  have rq : r^2+(4*d+2*d*w)*r+2*d^2=0 := by
    dsimp [r]; linear_combination tsq
  have rn : r≠0 := by
    intro eqn; rw [eqn] at rq
    exact (mul_ne_zero (by norm_num : (2:K)≠0) (pow_ne_zero 2 dn)) (by simpa using rq)
  refine ⟨r/d,⟨div_ne_zero rn dn,embed k*q*r/d,?_⟩,?_⟩
  · rw [← D_map]
    change _=d*(r/d)*_
    field_simp [dn]
    ring_nf
    rw [root_sq,←hq]
    linear_combination -rq
  · dsimp only [psi]
    field_simp [dn,rn]
    linear_combination -rq

/-- Every admissible point is the image of an admissible point under
the two-isogeny, up to the rational two-torsion translation w ↦ 2/w. -/
theorem admissible_predecessor {w : K} (h : Admissible w) :
    ∃ v : K, Admissible v ∧ (psi v=w ∨ psi v=invT w) := by
  obtain ⟨w0,z,hz⟩ := h
  rcases square_or_neg_square (mul_ne_zero D_map_ne w0) (scaled_point hz) with ⟨q,hq⟩|⟨q,hq⟩
  · obtain ⟨v,hv,eqn⟩ := predecessor_of_square w0 hz hq
    exact ⟨v,hv,Or.inl eqn⟩
  · obtain ⟨u0,t,ht⟩ := admissible_invT ⟨w0,z,hz⟩
    have q0 : q≠0 := by
      intro zero
      have h0 : -(embed D*w)=0 := by simpa [zero] using hq
      exact (mul_ne_zero D_map_ne w0) (neg_eq_zero.mp h0)
    have sq : embed D*invT w=(embed k*embed D/q)^2 := by
      dsimp [invT]
      field_simp [w0,q0]
      rw [←hq]
      linear_combination -(embed D)*w*root_sq
    obtain ⟨v,hv,eqn⟩ := predecessor_of_square u0 ht sq
    exact ⟨v,hv,Or.inr eqn⟩

end BealLayers.CubicSextic

namespace BealLayers.CubicSextic

structure ReducedPair (x : K) where
  n : O
  d : O
  den_ne : d ≠ 0
  cop : IsRelPrime n d
  value : x = embed n / embed d

noncomputable def rep (x : K) : ReducedPair x := by
  classical
  exact Classical.choice (show Nonempty (ReducedPair x) by
    obtain ⟨n,d,hd,hnd,he⟩ := reduced_rep x
    exact ⟨⟨n,d,hd,hnd,he⟩⟩)

def pairHeight (n d : O) : ℕ := max (normN n) (normN d)
noncomputable def height (x : K) : ℕ := pairHeight (rep x).n (rep x).d

theorem normN_pos {z : O} (hz : z ≠ 0) : 0 < normN z := by
  apply Nat.pos_of_ne_zero
  intro h
  have e := congrArg (fun n : ℕ => (n:ℤ)) h
  apply hz
  exact (Zsqrtd.norm_eq_zero_iff (by decide) z).mp (by simpa using e)

theorem reduced_scale {x : K} {A B : O} (hB : B≠0) (hv : x=embed A/embed B) :
    ∃ g : O, g≠0 ∧ A=g*(rep x).n ∧ B=g*(rep x).d := by
  let r := rep x
  have hd : embed r.d ≠ 0 := mt embed_zero_iff.mp r.den_ne
  have e : A*r.d=r.n*B := by
    apply embed_injective
    simp only [map_mul]
    exact (div_eq_div_iff (mt embed_zero_iff.mp hB) hd).mp (hv.symm.trans r.value)
  have bd : r.d ∣ B := r.cop.symm.dvd_of_dvd_mul_left (e ▸ dvd_mul_left _ _)
  obtain ⟨g,hg⟩ := bd
  refine ⟨g,?_,?_,by simpa [r,mul_comm] using hg⟩
  · rintro rfl
    simp_all
  · apply mul_right_cancel₀ r.den_ne
    change A*r.d=g*r.n*r.d
    rw [e,hg]
    ring

theorem pairHeight_scale (n d g : O) :
    pairHeight (g*n) (g*d)=normN g*pairHeight n d := by
  simp [pairHeight,normN_mul,Nat.mul_max_mul_left]

theorem height_le_pair {x : K} {A B : O} (hB : B≠0) (hv : x=embed A/embed B) :
    height x ≤ pairHeight A B := by
  obtain ⟨g,hg,rfl,rfl⟩ := reduced_scale hB hv
  rw [pairHeight_scale]
  exact Nat.le_mul_of_pos_left _ (normN_pos hg)

theorem finite_normN (B : ℕ) : {z : O | normN z ≤ B}.Finite := by
  let I : Set ℤ := Set.Icc (-((B:ℤ)+1)) ((B:ℤ)+1)
  have fi : I.Finite := Set.finite_Icc _ _
  apply ((fi.prod fi).image (fun p : ℤ × ℤ => (⟨p.1,p.2⟩ : O))).subset
  intro z hz
  have hn : z.re^2 + 2*z.im^2 ≤ (B:ℤ) := by
    calc z.re^2+2*z.im^2 = (normN z:ℤ) := by rw [cast_normN,norm_formula]
         _ ≤ B := by exact_mod_cast hz
  refine ⟨(z.re,z.im),?_,rfl⟩
  change (-((B:ℤ)+1) ≤ z.re ∧ z.re ≤ (B:ℤ)+1) ∧
    (-((B:ℤ)+1) ≤ z.im ∧ z.im ≤ (B:ℤ)+1)
  constructor <;> constructor <;>
    nlinarith [sq_nonneg (z.re-1),sq_nonneg (z.re+1),sq_nonneg (z.im-1),sq_nonneg (z.im+1),
      sq_nonneg z.re,sq_nonneg z.im]

theorem finite_height (B : ℕ) : {x : K | Admissible x ∧ height x ≤ B}.Finite := by
  apply (((finite_normN B).prod (finite_normN B)).image
    (fun p : O × O => embed p.1/embed p.2)).subset
  intro x hx
  have h := hx.2
  change max (normN (rep x).n) (normN (rep x).d) ≤ B at h
  exact ⟨((rep x).n,(rep x).d),⟨(max_le_iff.mp h).1,(max_le_iff.mp h).2⟩,(rep x).value.symm⟩

theorem invT_height (x : K) (hx : x≠0) : height (invT x) ≤ 4*height x := by
  let r := rep x
  have hn : r.n ≠ 0 := by
    intro h
    apply hx
    rw [r.value,h,map_zero,zero_div]
  have hv : invT x = embed (2*r.d)/embed r.n := by
    calc invT x = 2 / (embed r.n / embed r.d) := congrArg (fun z : K => 2/z) r.value
         _ = _ := by rw [map_mul,map_ofNat,div_div_eq_mul_div]
  refine (height_le_pair hn hv).trans ?_
  change max (normN (2*r.d)) (normN r.n) ≤ 4*max (normN r.n) (normN r.d)
  have n2 : normN (2:O)=4 := by decide
  rw [normN_mul,n2]
  exact max_le (Nat.mul_le_mul_left _ (le_max_right _ _))
    ((le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))

def poly (n d : O) := n^2+4*n*d+2*d^2

/-- Every common factor of the homogeneous image divides four. -/
theorem common_divides_four {n d g : O} (nd : IsRelPrime n d)
    (h1 : g ∣ poly n d) (h2 : g ∣ 2*n*d) : g ∣ 4 := by
  have hpd : IsRelPrime (poly n d) d := by
    have h := (nd.pow_left (m:=2)).add_mul_left_left (4*n+2*d)
    simpa only [show poly n d=n^2+d*(4*n+2*d) by dsimp [poly]; ring] using h
  have hd := hpd.of_dvd_left h1
  have h2n := hd.dvd_of_dvd_mul_right h2
  apply (hd.pow_right (n:=2)).dvd_of_dvd_mul_right
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2n
  exact ⟨2*u-v*(n+4*d),by dsimp [poly] at hu; linear_combination 2*hu-(n+4*d)*hv⟩

end BealLayers.CubicSextic

namespace BealLayers.CubicSextic

/-- Archimedean height bound for the homogeneous degree-two map. -/
theorem isogeny_archimedean (n d : ℂ) :
    (max ‖n‖ ‖d‖)^2 ≤ 4 * max ‖n^2+4*n*d+2*d^2‖ ‖2*n*d‖ := by
  let P := n^2+4*n*d+2*d^2
  have nn := norm_nonneg n
  have dn := norm_nonneg d
  have U : ‖n‖^2 ≤ ‖P‖ + 4*‖n‖*‖d‖ + 2*‖d‖^2 := by
    calc ‖n‖^2 = ‖P - (4*n*d) - 2*d^2‖ := by
           rw [show P-4*n*d-2*d^2=n^2 by dsimp [P]; ring,norm_pow]
         _ ≤ ‖P-4*n*d‖+‖2*d^2‖ := norm_sub_le _ _
         _ ≤ (‖P‖+‖4*n*d‖)+‖2*d^2‖ := by gcongr; exact norm_sub_le _ _
         _ = _ := by simp [norm_pow]
  have V : 2*‖d‖^2 ≤ ‖P‖ + 4*‖n‖*‖d‖ + ‖n‖^2 := by
    calc 2*‖d‖^2 = ‖P - (4*n*d) - n^2‖ := by
           rw [show P-4*n*d-n^2=2*d^2 by dsimp [P]; ring]
           simp [norm_pow]
         _ ≤ ‖P-4*n*d‖+‖n^2‖ := norm_sub_le _ _
         _ ≤ (‖P‖+‖4*n*d‖)+‖n^2‖ := by gcongr; exact norm_sub_le _ _
         _ = _ := by simp [norm_pow]
  change (max ‖n‖ ‖d‖)^2 ≤ 4*max ‖P‖ ‖2*n*d‖
  have nd : ‖2*n*d‖ = 2*‖n‖*‖d‖ := by simp
  rw [nd]
  have first := le_max_left ‖P‖ (2*‖n‖*‖d‖)
  have second := le_max_right ‖P‖ (2*‖n‖*‖d‖)
  by_cases hi : 8*‖d‖ ≤ ‖n‖
  · rw [max_eq_left (by linarith : ‖d‖≤‖n‖)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) nn,mul_nonneg (sub_nonneg.mpr hi) dn]
  by_cases lo : 8*‖n‖ ≤ ‖d‖
  · rw [max_eq_right (by linarith : ‖n‖≤‖d‖)]
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) nn,mul_nonneg (sub_nonneg.mpr lo) dn]
  rcases le_total ‖d‖ ‖n‖ with h | h
  · rw [max_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hi)) nn]
  · rw [max_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge lo)) dn]

end BealLayers.CubicSextic

namespace BealLayers.CubicSextic

noncomputable def complexPlace : O →+* ℂ where
  toFun z := ⟨z.re,Real.sqrt 2*z.im⟩
  map_one' := by apply Complex.ext <;> simp
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp <;> ring
  map_mul' x y := by
    apply Complex.ext
    · change (((x.re*y.re+(-2)*x.im*y.im:ℤ):ℝ))=
        x.re*y.re-(Real.sqrt 2*x.im)*(Real.sqrt 2*y.im)
      push_cast
      linear_combination (x.im:ℝ)*(y.im:ℝ)*(Real.sq_sqrt (by norm_num : (0:ℝ)≤2))

    · change Real.sqrt 2*((x.re*y.im+x.im*y.re:ℤ):ℝ)=
        x.re*(Real.sqrt 2*y.im)+(Real.sqrt 2*x.im)*y.re
      push_cast; ring

theorem complexPlace_sq (z : O) : ‖complexPlace z‖^2= (normN z:ℝ) := by
  have h := norm_formula z
  rw [← cast_normN] at h
  have hi : ((normN z:ℕ):ℝ)=(z.re:ℝ)^2+2*(z.im:ℝ)^2 := by exact_mod_cast h
  rw [Complex.sq_norm,Complex.normSq_apply,hi]
  change (z.re:ℝ)*z.re+(Real.sqrt 2*z.im)*(Real.sqrt 2*z.im)=_
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  linear_combination (z.im:ℝ)^2*hs

theorem archimedean_normN (n d : O) :
    (max (normN n) (normN d))^2 ≤ 16*max (normN (n^2+4*n*d+2*d^2)) (normN (2*n*d)) := by
  let a := complexPlace n
  let b := complexPlace d
  let A := n^2+4*n*d+2*d^2
  let B := 2*n*d
  have ha : a^2+4*a*b+2*b^2=complexPlace A := by simp only [a,b,A,map_add,map_pow,map_mul,map_ofNat]
  have hb : 2*a*b=complexPlace B := by simp only [a,b,B,map_mul,map_ofNat]
  have h := isogeny_archimedean a b
  rw [ha,hb] at h
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ (max ‖a‖ ‖b‖)^2) h
  have mx (x y : O) : (max ‖complexPlace x‖ ‖complexPlace y‖)^2=
      ((max (normN x) (normN y):ℕ):ℝ) := by
    rw [Nat.cast_max,← complexPlace_sq,← complexPlace_sq]
    rcases le_total ‖complexPlace x‖ ‖complexPlace y‖ with h|h
    · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  change (max ‖complexPlace n‖ ‖complexPlace d‖)^2*(_)^2≤
    (4*max ‖complexPlace A‖ ‖complexPlace B‖)*(4*max ‖complexPlace A‖ ‖complexPlace B‖) at hs
  rw [mx] at hs
  have rearrange (x:ℝ) : 4*x*(4*x)=16*x^2 := by ring
  rw [rearrange,mx] at hs
  exact_mod_cast (show ((max (normN n) (normN d):ℕ):ℝ)^2 ≤
    16*((max (normN A) (normN B):ℕ):ℝ) by nlinarith)

end BealLayers.CubicSextic

namespace BealLayers.CubicSextic

/-- Finite height sets and a backward lift, up to translation, bound every
admissible forward orbit for a degree-two map. -/
theorem height_bound_of_descent {α : Type*} (f t : α → α) (S : α → Prop)
    (H : α → ℕ) (C D : ℕ)
    (finite : ∀ B : ℕ, {x : α | S x ∧ H x ≤ B}.Finite)
    (growth : ∀ x, S x → H x ^ 2 ≤ C * H (f x))
    (translate : ∀ x, S x → H (t x) ≤ D * H x)
    (preserve : ∀ x, S x → S (f x)) (invariant : ∀ x, S x → f (t x) = f x)
    (lift : ∀ x, S x → ∃ y, S y ∧ (f y = x ∨ f y = t x))
    {w : α} (hw : S w) : H w ≤ C := by
  classical
  let B := max (H w) (max C (C*D))
  let T := (finite B).toFinset
  let U := T.image f
  have memT {x} : x ∈ T ↔ S x ∧ H x ≤ B := Set.Finite.mem_toFinset _
  have incl : U ⊆ U.image f := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hs,hb⟩ := memT.mp hx
    obtain ⟨y,hy,he⟩ := lift x hs
    have hyy := growth y hy
    have yy : H y ^ 2 ≤ B^2 := by
      rcases he with he|he
      · rw [he] at hyy
        exact hyy.trans (by simpa [sq] using (Nat.mul_le_mul ((le_max_left C (C*D)).trans (le_max_right (H w) _)) hb))
      · rw [he] at hyy
        calc H y^2 ≤ C*(D*H x) := hyy.trans (Nat.mul_le_mul_left _ (translate x hs))
             _ = (C*D)*H x := (Nat.mul_assoc _ _ _).symm
             _ ≤ B*B := Nat.mul_le_mul ((le_max_right C (C*D)).trans (le_max_right (H w) _)) hb
             _ = B^2 := (sq B).symm
    have hyT : y ∈ T := memT.mpr ⟨hy,by nlinarith⟩
    refine Finset.mem_image.mpr ⟨f y,Finset.mem_image.mpr ⟨y,hyT,rfl⟩,?_⟩
    rcases he with he|he
    · rw [he]
    · rw [he,invariant x hs]
  have stable : U=U.image f := Finset.eq_of_subset_of_card_le incl Finset.card_image_le
  have fw : f w ∈ U := Finset.mem_image.mpr ⟨w,memT.mpr ⟨hw,le_max_left _ _⟩,rfl⟩
  obtain ⟨z,hz,top⟩ := Finset.exists_max_image U H ⟨_,fw⟩
  have fz : f z ∈ U := stable ▸ Finset.mem_image.mpr ⟨z,hz,rfl⟩
  obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hz
  have hzS : S z := ev ▸ preserve v (memT.mp hv).1
  have up := (growth z hzS).trans (Nat.mul_le_mul_left C (top _ fz))
  have cap : H z ≤ C := by
    by_contra! h
    nlinarith [Nat.mul_lt_mul_of_pos_right h (by omega : 0<H z)]
  have hww := (growth w hw).trans (Nat.mul_le_mul_left C ((top _ fw).trans cap))
  nlinarith

end BealLayers.CubicSextic

namespace BealLayers.CubicSextic

theorem isogeny_height_growth (x : K) (hx : x≠0) :
    height x ^ 2 ≤ 256*height (psi x) := by
  let r := rep x
  have hn : r.n ≠ 0 := by
    intro h
    apply hx
    rw [r.value,h,map_zero,zero_div]
  have hd := r.den_ne
  have en := mt embed_zero_iff.mp hn
  have ed := mt embed_zero_iff.mp hd
  have den : 2*r.n*r.d ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hn) hd
  have hv : psi x=embed (-(poly r.n r.d))/embed (2*r.n*r.d) := by
    calc psi x = psi (embed r.n/embed r.d) := congrArg psi r.value
         _ = _ := by
           simp only [psi,poly,map_neg,map_add,map_mul,map_pow,map_ofNat]
           field_simp [en,ed]
           <;> ring
  obtain ⟨g,hg,hA,hB⟩ := reduced_scale den hv
  have hp : g ∣ -poly r.n r.d := ⟨_,hA⟩
  have div4 := common_divides_four r.cop (dvd_neg.mp hp) ⟨_,hB⟩
  obtain ⟨v,hv⟩ := div4
  have v0 : v≠0 := by rintro rfl; simp at hv
  have capg : normN g ≤ 16 := by
    have e := congrArg normN hv
    rw [show normN (4:O)=16 by decide,normN_mul] at e
    exact e ▸ Nat.le_mul_of_pos_right _ (normN_pos v0)
  have newHeight : pairHeight (-(poly r.n r.d)) (2*r.n*r.d) = normN g*height (psi x) := by
    rw [hA,hB,pairHeight_scale]
    rfl
  have posneg (u:O) : normN (-u)=normN u := by simp [normN]
  have growth := archimedean_normN r.n r.d
  change (height x)^2 ≤ 16*max (normN (poly r.n r.d)) (normN (2*r.n*r.d)) at growth
  have hnH : max (normN (poly r.n r.d)) (normN (2*r.n*r.d)) = normN g*height (psi x) := by
    simpa only [pairHeight,posneg] using newHeight
  rw [hnH] at growth
  calc height x ^ 2 ≤ 16*(normN g*height (psi x)) := growth
       _ = (16*normN g)*height (psi x) := (Nat.mul_assoc _ _ _).symm
       _ ≤ 256*height (psi x) := Nat.mul_le_mul_right _ (by omega)

theorem admissible_height_le (preserve : ∀ x, Admissible x → Admissible (psi x))
    (lift : ∀ x, Admissible x → ∃ y, Admissible y ∧ (psi y=x ∨ psi y=invT x))
    {x : K} (hx : Admissible x) : height x ≤ 256 := by
  apply height_bound_of_descent psi invT Admissible height 256 4 finite_height
    (fun z hz => isogeny_height_growth z hz.1)
    (fun z hz => invT_height z hz.1) preserve _ lift hx
  intro z hz
  have zn := hz.1
  simp only [psi,invT]
  field_simp [zn]
  <;> ring

end BealLayers.CubicSextic

namespace BealLayers.CubicSextic

/-- Trace and norm coordinates on the quadratic field. -/
def orbitStep (u : ℚ × ℚ) : ℚ × ℚ :=
  let s := u.1
  let h := u.2
  (-(s+8+2*s/h)/2,(h^2+4*s*h+2*s^2+12*h+8*s+4)/(4*h))

def smallNorm (r : ℚ) : Prop := r.num.natAbs ≤ 256 ∧ r.den ≤ 256

instance (r : ℚ) : Decidable (smallNorm r) := inferInstanceAs (Decidable (_ ∧ _))

def normTests (u : ℚ × ℚ) (n : ℕ) : Bool :=
  match n with
  | 0 => true
  | m+1 => decide (smallNorm (orbitStep u).2) && normTests (orbitStep u) m

def firstScalar (a b : ℕ) : ℚ :=
  (((2*b-a)^2 : ℕ):ℚ) / ((4*a*b : ℕ):ℚ)

def heightRow (b : ℕ) : Bool :=
  (List.range (b+1)).all fun a =>
    if a=0 ∨ b=0 ∨ a.gcd b ≠ 1 then true else
    if ! decide (smallNorm (firstScalar a b)) then true else
    let h : ℚ := (a:ℚ)/b
    ! normTests (-2*h,h) 4 || decide (3*a=2*b)

def scalarBlock (b : ℕ) := (List.range 8).all fun a => heightRow (8*b+a)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block0 : scalarBlock 0 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block1 : scalarBlock 1 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block2 : scalarBlock 2 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block3 : scalarBlock 3 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block4 : scalarBlock 4 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block5 : scalarBlock 5 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block6 : scalarBlock 6 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block7 : scalarBlock 7 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block8 : scalarBlock 8 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block9 : scalarBlock 9 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block10 : scalarBlock 10 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block11 : scalarBlock 11 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block12 : scalarBlock 12 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block13 : scalarBlock 13 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block14 : scalarBlock 14 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block15 : scalarBlock 15 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block16 : scalarBlock 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block17 : scalarBlock 17 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block18 : scalarBlock 18 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block19 : scalarBlock 19 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block20 : scalarBlock 20 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block21 : scalarBlock 21 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block22 : scalarBlock 22 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block23 : scalarBlock 23 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block24 : scalarBlock 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block25 : scalarBlock 25 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block26 : scalarBlock 26 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block27 : scalarBlock 27 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block28 : scalarBlock 28 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block29 : scalarBlock 29 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block30 : scalarBlock 30 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block31 : scalarBlock 31 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem block32 : scalarBlock 32 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem scalar_blocks (b : ℕ) (hb : b ≤ 32) : scalarBlock b = true := by
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32

end BealLayers.CubicSextic

namespace BealLayers.CubicSextic

def traceNorm (z : K) : ℚ × ℚ := (2*z.re, normK z)

private theorem algebraic_norm (z : K) : normK z=QuadraticAlgebra.norm z := by
  rw [normK,QuadraticAlgebra.norm_def]; ring

theorem normK_pos {z : K} (hz : z≠0) : 0<normK z := by
  apply lt_of_le_of_ne (show 0≤normK z by dsimp [normK]; positivity)
  exact Ne.symm (fun h => hz (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp ((algebraic_norm z) ▸ h)))

theorem embed_normK (a : O) : normK (embed a)=(normN a:ℚ) := by
  have h : (normN a:ℤ)=a.re^2+2*a.im^2 := (cast_normN a).trans (norm_formula a)
  change (a.re:ℚ)^2+2*(a.im:ℚ)^2=(normN a:ℚ)
  exact_mod_cast h.symm

theorem smallNorm_of_height {z : K} (hz : z≠0) (hb : height z ≤ 256) :
    smallNorm (normK z) := by
  let r := rep z
  have hd : r.d≠0 := r.den_ne
  have hn : r.n≠0 := by intro h; apply hz; rw [r.value,h,map_zero,zero_div]
  have hv := (eq_div_iff (mt embed_zero_iff.mp hd)).mp r.value
  have hq := congrArg QuadraticAlgebra.norm hv
  simp only [map_mul,←algebraic_norm,embed_normK] at hq
  have den : ((normN r.d:ℕ):ℚ)≠0 := by exact_mod_cast (normN_pos hd).ne'
  have ev : normK z=Rat.divInt (normN r.n) (normN r.d) := by
    rw [Rat.divInt_eq_div]
    push_cast
    exact (eq_div_iff den).mpr hq
  change max (normN r.n) (normN r.d) ≤ 256 at hb
  rw [ev]
  constructor
  · apply Nat.le_trans _ ((max_le_iff.mp hb).1)
    apply Nat.le_of_dvd (normN_pos hn)
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr
      (Rat.num_dvd (normN r.n) (by exact_mod_cast (normN_pos hd).ne' : (normN r.d:ℤ)≠0))
  · exact (Nat.le_of_dvd (normN_pos hd) (Int.natCast_dvd_natCast.mp
      (Rat.den_dvd (normN r.n) (normN r.d)))).trans (max_le_iff.mp hb).2

theorem traceNorm_psi {z : K} (hz : z≠0) : traceNorm (psi z)=orbitStep (traceNorm z) := by
  let h := normK z
  have h0 : h≠0 := (normK_pos hz).ne'
  let a := z.re
  let b := z.im
  have coords : psi z=⟨-(a+4+2*a/h)/2,-(b-2*b/h)/2⟩ := by
    apply (div_eq_iff (mul_ne_zero (by decide) hz)).mpr
    ext
    · simp [sq,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (2:K).re=2 by rfl,show (2:K).im=0 by rfl,show (4:K).re=4 by rfl,show (4:K).im=0 by rfl]
      dsimp [a,b,h,normK] at *
      field_simp [h0]
      <;> ring
    · simp [sq,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (2:K).re=2 by rfl,show (2:K).im=0 by rfl,show (4:K).re=4 by rfl,show (4:K).im=0 by rfl]
      dsimp [a,b,h,normK] at *
      field_simp [h0]
      <;> ring
  rw [coords]
  apply Prod.ext
  · change 2*(-(a+4+2*a/h)/2) = -(2*a+8+2*(2*a)/h)/2
    ring
  · change (-(a+4+2*a/h)/2)^2+2*(-(b-2*b/h)/2)^2=
      (h^2+4*(2*a)*h+2*(2*a)^2+12*h+8*(2*a)+4)/(4*h)
    dsimp [h,a,b,normK] at *
    field_simp
    <;> ring

theorem tests_of_descent (preserve : ∀ x, Admissible x → Admissible (psi x))
    (lift : ∀ x, Admissible x → ∃ y, Admissible y ∧ (psi y=x ∨ psi y=invT x))
    {z : K} (hz : Admissible z) (m : ℕ) : normTests (traceNorm z) m = true := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    simp only [normTests,←traceNorm_psi hz.1,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨smallNorm_of_height (preserve z hz).1 (admissible_height_le preserve lift (preserve z hz)),
      ih (preserve z hz)⟩

end BealLayers.CubicSextic

namespace BealLayers.CubicSextic

private theorem classify_scalar {h : ℚ} (hp : 0<h) (hu : h≤1) (hb : smallNorm h)
    (ht : normTests (-2*h,h) 4 = true) : h=2/3 := by
  let a := h.num.natAbs
  let b := h.den
  have nz : b≠0 := h.den_ne_zero
  have bp : 0<(b:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero nz
  have ah : (a:ℤ)=h.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hp.le)
  have eh : h=(a:ℚ)/b := by
    rw [← Rat.num_div_den h]
    congr 1
    exact_mod_cast ah.symm
  have ab : a≤b := by
    exact_mod_cast (show (a:ℚ)≤b by
      have e := (div_le_iff₀ bp).mp (eh ▸ hu)
      simpa using e)
  have na : a≠0 := by
    intro ha
    have zero : h=0 := by simpa [ha] using eh
    exact hp.ne' zero
  have cop : a.gcd b=1 := h.reduced
  have bb : b≤256 := hb.2
  have hblock := scalar_blocks (b/8) (by omega)
  have row := (List.all_eq_true.mp hblock) (b%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change heightRow (8*(b/8)+b%8)=true at row
  rw [Nat.div_add_mod] at row
  have test := (List.all_eq_true.mp row) a (List.mem_range.mpr (by omega))
  have h0 : h ≠ 0 := hp.ne'
  have fn : firstScalar a b=(orbitStep (-2*h,h)).2 := by
    dsimp [firstScalar,orbitStep]
    rw [Nat.cast_pow,Nat.cast_sub (by omega : a≤2*b),Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    push_cast
    rw [eh]
    field_simp [bp.ne',(by exact_mod_cast na : (a:ℚ)≠0)]
    <;> ring
  have sf : smallNorm (firstScalar a b) := by
    rw [fn]
    change (decide (smallNorm (orbitStep (-2*h,h)).2) && _) = true at ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ht.1
  simp only [na,nz,cop,ne_eq,not_true_eq_false,or_self,if_false,decide_eq_true sf,
    Bool.not_true,Bool.false_eq_true,eh.symm,ht,Bool.false_or,decide_eq_true_eq] at test
  have eqn : 3*a=2*b := by simpa [na,nz,cop,sf,←eh,ht] using test
  rw [eh]
  field_simp [bp.ne']
  exact_mod_cast (by omega : a*3=b*2)

theorem norm_circle_candidates (preserve : ∀ x, Admissible x → Admissible (psi x))
    (lift : ∀ x, Admissible x → ∃ y, Admissible y ∧ (psi y=x ∨ psi y=invT x))
    {z : K} (hz : Admissible z) (hc : normK (2*z+1)=1) :
    z = ⟨-2/3,1/3⟩ ∨ z=⟨-2/3,-1/3⟩ := by
  let h := normK z
  have hp : 0<h := normK_pos hz.1
  have r : z.re = -h := by
    simp [normK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      show (2:K).re=2 by rfl,show (2:K).im=0 by rfl,show (1:K).re=1 by rfl,show (1:K).im=0 by rfl] at hc
    dsimp [h,normK]; nlinarith
  have hu : h≤1 := by
    have e : h=h^2+2*z.im^2 := by change z.re^2+2*z.im^2=_; rw [r]; ring
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) hp,sq_nonneg z.im]
  have pair : traceNorm z=(-2*h,h) := by
    apply Prod.ext
    · change 2*z.re= -2*h
      rw [r]; ring
    · rfl
  have tests := tests_of_descent preserve lift hz 4
  rw [pair] at tests
  have H := classify_scalar hp hu (smallNorm_of_height hz.1 (admissible_height_le preserve lift hz)) tests
  have rr : z.re= -2/3 := by linarith
  have ii : (z.im-1/3)*(z.im+1/3)=0 := by
    dsimp [h,normK] at H
    rw [rr] at H
    nlinarith
  rcases mul_eq_zero.mp ii with eq | eq
  · exact Or.inl (QuadraticAlgebra.ext rr (by change z.im=1/3; linarith))
  · exact Or.inr (QuadraticAlgebra.ext rr (by change z.im= -1/3; linarith))

end BealLayers.CubicSextic

/-! The rational positive sextic has no affine rational points. Its
two-isogeny projection lies on the norm-one circle, and both possible
elliptic coordinates have empty rational lifts on the sextic. -/

namespace BealLayers.CubicSextic

def sexticProjection (x : ℚ) : K :=
  ⟨-2*(2+2*x-x^2)^2/(3*(x^2+2)^2),
    -(x^2+4*x-2)*(2+2*x-x^2)/(3*(x^2+2)^2)⟩

private def sexticOrdinate (x y : ℚ) : K :=
  ⟨(4*(x^3-6*x)+4*(2-3*x^2))*y/(3*(x^2+2)^3),
    (4*(2-3*x^2)-2*(x^3-6*x))*y/(3*(x^2+2)^3)⟩

private theorem denom_ne (x : ℚ) : x^2+2≠0 := by nlinarith [sq_nonneg x]

private theorem proj_ne (x : ℚ) : sexticProjection x≠0 := by
  intro h
  have hr := congrArg QuadraticAlgebra.re h
  change -2*(2+2*x-x^2)^2/(3*(x^2+2)^2)=0 at hr
  field_simp [denom_ne x] at hr
  have psq : (2+2*x-x^2)^2=0 := by linear_combination -hr/2
  have pp : 2+2*x-x^2=0 := by simpa using psq
  have hs : IsSquare (3:ℚ) := ⟨x-1,by nlinarith⟩
  exact (by norm_num : ¬ IsSquare (3:ℕ)) ((Rat.isSquare_natCast_iff (n:=3)).mp hs)

private theorem two_re : (2:K).re=2 := rfl
private theorem four_re : (4:K).re=4 := rfl
private theorem two_im : (2:K).im=0 := rfl
private theorem four_im : (4:K).im=0 := rfl

set_option maxHeartbeats 2500000 in
theorem sextic_admissible {x y : ℚ} (h : y^2=x^6-20*x^3-8) : Admissible (sexticProjection x) := by
  refine ⟨proj_ne x,sexticOrdinate x y,?_⟩
  ext <;> simp [sexticOrdinate,sexticProjection,embed,k,sq,two_re,four_re,two_im,four_im] <;>
    field_simp [denom_ne x] <;> ring_nf <;> rw [h] <;> ring

set_option maxHeartbeats 2500000 in
theorem sextic_norm_circle (x : ℚ) : normK (2*sexticProjection x+1)=1 := by
  simp [normK,sexticProjection,two_re,two_im,show (1:K).re=1 by rfl,show (1:K).im=0 by rfl]
  field_simp [denom_ne x]; ring

theorem isolated_projection {x : ℚ} (h : (sexticProjection x).re= -2/3) : x=0 ∨ x=1 ∨ x= -2 := by
  change -2*(2+2*x-x^2)^2/(3*(x^2+2)^2)= -2/3 at h
  field_simp [denom_ne x] at h
  have eq : x*(x-1)*(x+2)=0 := by linear_combination h/4
  rcases mul_eq_zero.mp eq with t | t
  · rcases mul_eq_zero.mp t with l|l
    · exact Or.inl l
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

/-- No affine rational points on y²=x⁶−20x³−8. -/
theorem positive_sextic_empty (x y : ℚ) : y^2≠x^6-20*x^3-8 := by
  intro h
  have hc := norm_circle_candidates (fun _ hx => admissible_psi hx)
    (fun _ hx => admissible_predecessor hx) (sextic_admissible h) (sextic_norm_circle x)
  have pr : (sexticProjection x).re= -2/3 := by rcases hc with hc|hc <;> rw [hc] <;> rfl
  rcases isolated_projection pr with rfl|rfl|rfl
  · norm_num at h; nlinarith [sq_nonneg y]
  · norm_num at h; nlinarith [sq_nonneg y]
  · norm_num at h
    have hs : IsSquare (216:ℚ) := ⟨y,by nlinarith⟩
    exact (by norm_num : ¬ IsSquare (216:ℕ)) ((Rat.isSquare_natCast_iff (n:=216)).mp hs)

end BealLayers.CubicSextic

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro x y _
  exact BealLayers.CubicSextic.positive_sextic_empty x y
