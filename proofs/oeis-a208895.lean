import OMAStatements.S_oeis_a208895

-- Problem: A208895: Solutions of x^2 + y^2 + z^2 + t^2 == 1 (mod n).
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a208895.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

noncomputable section
open scoped Classical
open OMA.S_oeis_a208895

namespace A208895

abbrev Quad (R : Type*) := R × R × R × R

def norm {R : Type*} [CommRing R] (v : Quad R) : R :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2

def C (n : ℕ) [NeZero n] := Fintype.card {v : Quad (ZMod n) // norm v = 1}

def coords (n : ℕ) [NeZero n] : Pt n ≃ Quad (ZMod n) :=
  (Equiv.piCongrRight fun _ => (ZMod.finEquiv n).toEquiv).trans
    ((Quaternion.equivTuple _).symm.trans (Quaternion.equivProd _))

theorem fin_cast (n : ℕ) [NeZero n] (x : Fin n) :
    ZMod.finEquiv n x = (x.val : ZMod n) := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n => apply Fin.ext
              exact (Nat.mod_eq_of_lt x.isLt).symm

theorem card_sols (n : ℕ) [NeZero n] : (sols n).card = C n := by
  classical
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  apply (coords n).subtypeEquiv
  intro x
  simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and, good]
  rw [← ZMod.natCast_eq_natCast_iff']
  simp only [Fin.sum_univ_four, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  change _ ↔ (ZMod.finEquiv n (x 0))^2 + (ZMod.finEquiv n (x 1))^2 +
    (ZMod.finEquiv n (x 2))^2 + (ZMod.finEquiv n (x 3))^2 = 1
  simp only [fin_cast, add_assoc]

def quadMap {R S : Type*} (f : R → S) (x : Quad R) : Quad S :=
  (f x.1, f x.2.1, f x.2.2.1, f x.2.2.2)

theorem norm_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Quad R) :
    norm (quadMap f x) = f (norm x) := by simp [norm, quadMap]

def splitQuad {R S T : Type*} (e : R ≃ S × T) : Quad R ≃ Quad S × Quad T where
  toFun x := (quadMap (fun a => (e a).1) x, quadMap (fun a => (e a).2) x)
  invFun x := (e.symm (x.1.1,x.2.1), e.symm (x.1.2.1,x.2.2.1),
    e.symm (x.1.2.2.1,x.2.2.2.1),e.symm (x.1.2.2.2,x.2.2.2.2))
  left_inv x := by simp [quadMap]
  right_inv x := by simp [quadMap]

theorem C_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) :
    C (a*b) = C a * C b := by
  classical
  let e := ZMod.chineseRemainder h
  let f := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
  let g := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
  unfold C
  rw [← Fintype.card_prod]
  apply Fintype.card_congr
  refine ((splitQuad e.toEquiv).subtypeEquiv (p := fun x => norm x = 1)
    (q := fun x => norm x.1 = 1 ∧ norm x.2 = 1) ?_).trans ?_
  · intro x
    change norm x = 1 ↔ norm (quadMap f x) = 1 ∧ norm (quadMap g x) = 1
    rw [norm_map, norm_map, ← e.injective.eq_iff, map_one, Prod.ext_iff]
    rfl
  · exact Equiv.subtypeProdEquivProd (p := fun v : Quad (ZMod a) => norm v = 1)
      (q := fun v : Quad (ZMod b) => norm v = 1)

private theorem odd_represent (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) :
    ∃ u v : ℤ, (p : ℤ)^(k+1) ∣ u^2+v^2+1 := by
  have hpri : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hpri.odd_of_ne_two hp
  let t : ℤ := (m : ℤ)+1
  have ht : 2*t = 1+(p:ℤ) := by dsimp [t]; exact_mod_cast (show 2*(m+1)=1+p by omega)
  induction k with
  | zero =>
    obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p (-1)
    refine ⟨(a.val:ℤ),(b.val:ℤ), ?_⟩
    rw [Nat.zero_add, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [hab] using congrArg (fun x : ZMod p => x+1) hab
  | succ k ih =>
    obtain ⟨a,b,w,hw⟩ := ih
    let s := a^2 + b^2
    let f := 1+t*(s+1)
    refine ⟨a*f,b*f,-w+(p:ℤ)^k*w^2*(2*t+s*t^2), ?_⟩
    change s + 1 = _ at hw
    calc
      (a*f)^2+(b*f)^2+1 = (s+1)*(1-2*t)+(s+1)^2*(2*t+s*t^2) := by dsimp [f,s]; ring
      _ = _ := by rw [ht,hw]; simp only [pow_succ]; ring

private theorem odd_parameters (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) :
    ∃ u v h : ZMod (p^(k+1)), u^2+v^2 = -1 ∧ 2*h=1 := by
  obtain ⟨a,b,hab⟩ := odd_represent p hp k
  have hab' := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2+1) (p^(k+1))).2 (by exact_mod_cast hab)
  push_cast at hab'
  have h2 : IsUnit (2 : ZMod (p^(k+1))) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) Fact.out (by omega : 0<k+1)).2 (by
      intro hd
      exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 hd))
  exact ⟨a,b,↑h2.unit⁻¹,by linear_combination hab', by simpa using h2.unit.mul_inv⟩

private def odet {R : Type*} [CommRing R] (v : Quad R) :=
  v.1*v.2.2.2 - v.2.1*v.2.2.1

private def transform {R : Type*} [CommRing R] (u v : R) : Quad R → Quad R
  | (x,y,z,t) => (x+(u*z+v*t), y+(v*z-u*t), -y+(v*z-u*t), x-(u*z+v*t))

private def untransform {R : Type*} [CommRing R] (u v h : R) : Quad R → Quad R
  | (a,b,c,d) => ((a+d)*h,(b-c)*h,-(u*(a-d)+v*(b+c))*h,-(v*(a-d)-u*(b+c))*h)

private def transformEquiv {R : Type*} [CommRing R] (u v h : R) (hu : u^2+v^2 = -1) (hh : 2*h=1) :
    {w : Quad R // norm w=1} ≃ {w : Quad R // odet w=1} where
  toFun w := ⟨transform u v w, by
    rcases w with ⟨⟨x,y,z,t⟩,hw⟩
    change x^2+y^2+z^2+t^2=1 at hw
    dsimp [transform,odet]
    linear_combination hw - (z^2+t^2)*hu⟩
  invFun w := ⟨untransform u v h w, by
    rcases w with ⟨⟨a,b,c,d⟩,hw⟩
    change a*d-b*c=1 at hw
    dsimp [untransform,norm]
    linear_combination (4*h^2)*hw + (h^2*((a-d)^2+(b+c)^2))*hu + (2*h+1)*hh⟩
  left_inv w := by
    rcases w with ⟨⟨x,y,z,t⟩,hw⟩
    apply Subtype.ext
    dsimp [transform,untransform]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp
    · linear_combination x*hh
    · linear_combination y*hh
    · linear_combination -(2*h*z)*hu + z*hh
    · linear_combination -(2*h*t)*hu + t*hh
  right_inv w := by
    rcases w with ⟨⟨a,b,c,d⟩,hw⟩
    apply Subtype.ext
    dsimp [transform,untransform]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp
    · linear_combination -(a-d)*h*hu + a*hh
    · linear_combination -(b+c)*h*hu + b*hh
    · linear_combination -(b+c)*h*hu + c*hh
    · linear_combination (a-d)*h*hu + d*hh

private abbrev Charts (R : Type*) [CommRing R] :=
  (Rˣ × R × R) ⊕ ({a : R // ¬ IsUnit a} × Rˣ × R)

private def chart {R : Type*} [CommRing R] : Charts R → {w : Quad R // odet w=1}
  | .inl (u,b,c) => ⟨(u,b,c,(↑u⁻¹:R)*(1+b*c)), by
      change (u:R)*((↑u⁻¹:R)*(1+b*c))-b*c=1
      rw [← mul_assoc, u.mul_inv]; ring⟩
  | .inr (a,u,d) => ⟨(a.val,u,(↑u⁻¹:R)*(a.val*d-1),d), by
      change a.val*d-(u:R)*((↑u⁻¹:R)*(a.val*d-1))=1
      rw [←mul_assoc,u.mul_inv]; ring⟩

private theorem chart_injective {R : Type*} [CommRing R] :
    Function.Injective (@chart R _) := by
  rintro (⟨u,b,c⟩ | ⟨a,u,d⟩) (⟨v,f,g⟩ | ⟨e,v,h⟩) he
  · have h := congrArg Subtype.val he
    change (_,_,_,_) = (_,_,_,_) at h
    simp only [Prod.mk.injEq] at h
    simp [Units.ext h.1, h.2.1, h.2.2.1]
  · have h := congrArg (fun w : {v : Quad R // odet v=1} => w.val.1) he
    change (u:R) = e.val at h
    exact (e.property (h ▸ u.isUnit)).elim
  · have h := congrArg (fun w : {v : Quad R // odet v=1} => w.val.1) he
    change a.val = (v:R) at h
    exact (a.property (h.symm ▸ v.isUnit)).elim
  · have h := congrArg Subtype.val he
    change (_,_,_,_) = (_,_,_,_) at h
    simp only [Prod.mk.injEq] at h
    simp [Subtype.ext h.1, Units.ext h.2.1, h.2.2.2]

private theorem chart_surjective {R : Type*} [CommRing R]
    (row : ∀ a b c d : R, a*d-b*c=1 → IsUnit a ∨ IsUnit b) :
    Function.Surjective (@chart R _) := by
  rintro ⟨⟨a,b,c,d⟩,he⟩
  change a*d-b*c=1 at he
  by_cases ha : IsUnit a
  · obtain ⟨u,rfl⟩ := ha
    refine ⟨.inl (u,b,c),Subtype.ext ?_⟩
    change (_,_,_,_) = (_,_,_,_)
    have hh : 1+b*c = (u:R)*d := by linear_combination -he
    simp [hh, ← mul_assoc]
  · obtain ⟨u,rfl⟩ := (row a b c d he).resolve_left ha
    refine ⟨.inr (⟨a,ha⟩,u,d),Subtype.ext ?_⟩
    change (_,_,_,_) = (_,_,_,_)
    have hh : a*d-1=(u:R)*c := by linear_combination he
    simp [hh, ← mul_assoc]

private theorem odd_row (p : ℕ) [Fact p.Prime] (k : ℕ)
    (a b c d : ZMod (p^(k+1))) (he : a*d-b*c=1) : IsUnit a ∨ IsUnit b := by
  let π := ZMod.castHom (show p ∣ p^(k+1) by simp [pow_succ]) (ZMod p)
  have hz (x : ZMod (p^(k+1))) (hx : ¬IsUnit x) : π x=0 := by
    have h1 : ¬ IsUnit (x.val : ZMod (p^(k+1))) := by simpa using hx
    have hd : p ∣ x.val := by
      by_contra h
      exact h1 ((ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (by omega)).2 h)
    have hmap := map_natCast π x.val
    rw [ZMod.natCast_zmod_val] at hmap
    exact hmap.trans ((ZMod.natCast_eq_zero_iff _ _).2 hd)
  by_contra! h
  have hh := congrArg π he
  simp [map_sub,map_mul,hz a h.1,hz b h.2] at hh

private def unitSubtypeEquiv (R : Type*) [CommRing R] : {x : R // IsUnit x} ≃ Rˣ where
  toFun x := x.property.unit
  invFun x := ⟨x,x.isUnit⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Units.ext (by simp)

theorem odd_count (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) :
    C (p^(k+1)) = (p^(k+1))*((p^(k+1))^2-(p^k)^2) := by
  classical
  let R := ZMod (p^(k+1))
  obtain ⟨u,v,h,hu,hh⟩ := odd_parameters p hp k
  have e := (transformEquiv u v h hu hh).trans
    (Equiv.ofBijective (@chart R _) ⟨chart_injective,chart_surjective (odd_row p k)⟩).symm
  change Fintype.card {w : Quad R // norm w=1} = _
  rw [Fintype.card_congr e]
  simp only [Charts, Fintype.card_sum, Fintype.card_prod,Fintype.card_subtype_compl,
    Fintype.card_congr (unitSubtypeEquiv R)]
  have hq : Fintype.card R = p^(k+1) := ZMod.card _
  have hphi : Fintype.card Rˣ = p^k*(p-1) := (ZMod.card_units_eq_totient _).trans
    (Nat.totient_prime_pow_succ Fact.out _)
  rw [hq,hphi]
  have hp0 := (Fact.out : p.Prime).pos
  obtain ⟨r,hr⟩ : ∃ r, p=r+1 := ⟨p-1,by omega⟩
  have hmul : p^(k+1) = p^k*r + p^k := by rw [pow_succ]; nth_rw 2 [hr]; ring
  rw [hmul,show p-1=r by omega, Nat.add_sub_cancel_left]
  rw [show (p^k*r+p^k)^2 = (p^k)^2 + (p^k*r)^2 + 2*(p^k*r)*(p^k) by ring]
  rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  ring

theorem norm_coords {R : Type*} [CommRing R] (q : Quaternion R) :
    norm (Quaternion.equivProd R q) = Quaternion.normSq q :=
  (Quaternion.normSq_def' q).symm

theorem lift_unit {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    ∃ q : (Quaternion (ZMod n))ˣ, Quaternion.normSq (q : Quaternion (ZMod n)) = u := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (u : ZMod n).val
  let w : Quaternion (ZMod n) := ⟨a,b,c,d⟩
  have hw : Quaternion.normSq w = (u : ZMod n) := by
    rw [Quaternion.normSq_def']
    change (a : ZMod n)^2 + (b : ZMod n)^2 + (c : ZMod n)^2 + (d : ZMod n)^2 = _
    simpa using congrArg (fun z : ℕ => (z : ZMod n)) h
  let s : ZMod n := ↑u⁻¹
  refine ⟨⟨w, s • star w, ?_, ?_⟩, hw⟩
  · rw [Algebra.mul_smul_comm, Quaternion.self_mul_star, Quaternion.smul_coe, hw]
    simp [s]
  · rw [Algebra.smul_mul_assoc, Quaternion.star_mul_self, Quaternion.smul_coe, hw]
    simp [s]

def normFiber {n : ℕ} [NeZero n] (u : {x : ZMod n // IsUnit x}) :
    {v : Quad (ZMod n) // norm v = 1} ≃ {v : Quad (ZMod n) // norm v = u.val} := by
  obtain ⟨w,hw⟩ := Classical.indefiniteDescription _ (lift_unit u.property.unit)
  rw [u.property.unit_spec] at hw
  let e := Quaternion.equivProd (ZMod n)
  let t := (e.symm.trans w.mulLeft).trans e
  apply t.subtypeEquiv
  intro v
  change norm v = 1 ↔ norm (Quaternion.equivProd _ ((w : Quaternion (ZMod n)) * e.symm v)) = _
  rw [norm_coords, map_mul, hw]
  have he : Quaternion.normSq (e.symm v) = norm v := by
    rw [← norm_coords]
    exact congrArg norm (e.apply_symm_apply v)
  rw [he]
  constructor
  · intro h
    simp [h]
  · intro h
    exact u.property.mul_left_cancel (h.trans (mul_one _).symm)

theorem unit_norm_count (n : ℕ) [NeZero n] :
    Fintype.card {v : Quad (ZMod n) // IsUnit (norm v)} =
      Fintype.card {u : ZMod n // IsUnit u} * C n := by
  classical
  let e := Equiv.sigmaSubtypeFiberEquivSubtype (norm (R := ZMod n))
    (p := fun x => IsUnit (norm x)) (q := IsUnit) (fun _ => Iff.rfl)
  rw [← Fintype.card_congr e, Fintype.card_sigma]
  simp only [← fun u => Fintype.card_congr (normFiber u), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, C]

def quadShear {R : Type*} [CommRing R] : Quad R ≃ Quad R where
  toFun x := (x.1+x.2.1+x.2.2.1+x.2.2.2,x.2)
  invFun y := (y.1-y.2.2.2-y.2.2.1-y.2.1,y.2)
  left_inv x := by simp
  right_inv x := by simp

theorem C_two_pow (k : ℕ) : C (2^(k+1)) = (2^(k+1))^3 := by
  classical
  let n := 2^(k+1)
  let f : ZMod n →+* ZMod 2 := ZMod.castHom (by dsimp [n]; exact dvd_pow_self 2 (by omega)) _
  have unit_iff (x : ZMod n) : IsUnit x ↔ f x ≠ 0 := by
    rw [← ZMod.natCast_zmod_val x, map_natCast,
      ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos _), ne_eq,
      ZMod.natCast_eq_zero_iff]
  have hs (x : ZMod 2) : x^2 = x := by fin_cases x <;> rfl
  let e := (quadShear (R := ZMod n)).subtypeEquiv (p := fun x => IsUnit (norm x))
    (q := fun x => IsUnit x.1) (by
      intro x
      simp [unit_iff, norm, quadShear, hs])
  let eqv := e.trans Equiv.prodSubtypeFstEquivSubtypeProd
  have hh := (unit_norm_count n).symm.trans (Fintype.card_congr eqv)
  simp only [Fintype.card_prod, ZMod.card] at hh
  have hu : Nonempty {u : ZMod n // IsUnit u} := ⟨⟨1,isUnit_one⟩⟩
  have hpos := Fintype.card_pos_iff.mpr hu
  exact (Nat.eq_of_mul_eq_mul_left hpos hh).trans (by ring)

open ArithmeticFunction

def J : ArithmeticFunction ℤ :=
  ((ArithmeticFunction.pow 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) * moebius

theorem J_mult : J.IsMultiplicative :=
  (isMultiplicative_pow.natCast).mul isMultiplicative_moebius

theorem J_eq (n : ℕ) : J n =
    ∑ d ∈ n.divisors, (d : ℤ)^2 * moebius (n/d) := by
  rw [J, mul_apply]
  simp only [natCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun a b =>
    (((ArithmeticFunction.pow 2 a : ℕ) : ℤ) * moebius b))]
  simp [ArithmeticFunction.pow_apply]

theorem J_sum (n : ℕ) : ∑ d ∈ n.divisors, J d = (n : ℤ)^2 := by
  rw [← coe_mul_zeta_apply, J, mul_assoc, moebius_mul_coe_zeta, mul_one]
  simp [ArithmeticFunction.pow_apply]

theorem J_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    J (p^(k+1)) = ((p : ℤ)^(k+1)) ^ 2 - ((p : ℤ)^k) ^ 2 := by
  have h := J_sum (p^(k+1))
  have h' := J_sum (p^k)
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ] at h
  rw [Nat.sum_divisors_prime_pow hp] at h'
  push_cast at h h'
  linarith

theorem formula_eq (n : ℕ) : formula n = (n * J (2*n)) / 3 := by
  rw [formula, J_eq]

theorem assemble
    (hodd : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ k : ℕ,
      C (p^(k+1)) = p^(k+1) * ((p^(k+1))^2 - (p^k)^2))
    (htwo : ∀ k : ℕ, C (2^(k+1)) = (2^(k+1))^3)
    (n : ℕ) : ∀ [NeZero n], 3 * (C n : ℤ) = (n : ℤ) * J (2*n) := by
  induction n using Nat.recOnPrimePow with
  | zero => intro h; exact False.elim (h.out rfl)
  | one =>
    intro
    have hc : C 1 = 1 := by
      unfold C
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv
        (fun v : Quad (ZMod 1) => Subsingleton.elim (norm v) 1))]
      simp [Quad]
    have hj := J_pow Nat.prime_two 0
    norm_num at hj
    simp [hc,hj]
  | prime_pow_mul a p e hp hpa he ih =>
    intro
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have : NeZero a := ⟨by rintro rfl; exact hpa (dvd_zero _)⟩
    have : Fact p.Prime := ⟨hp⟩
    have hc := hp.coprime_iff_not_dvd.mpr hpa
    rw [C_mul (hc.pow_left (k+1)), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    by_cases h : p = 2
    · subst p
      have h2 := J_pow Nat.prime_two 0
      norm_num at h2
      have ha := ih
      rw [J_mult.map_mul_of_coprime hc, h2] at ha
      rw [htwo, show 2*(2^(k+1)*a) = 2^((k+1)+1)*a by ring,
        J_mult.map_mul_of_coprime (hc.pow_left _), J_pow Nat.prime_two]
      push_cast
      simp only [pow_succ]
      linear_combination ((2 : ℤ)^(k+1))^3 * ha
    · have h2p := hp.coprime_iff_not_dvd.mpr (by
        intro hd
        exact h ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one))
      have hd : (p^k)^2 ≤ (p^(k+1))^2 := by
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos (Nat.le_succ k)) 2
      rw [hodd p h k, show 2*(p^(k+1)*a) = p^(k+1)*(2*a) by ring,
        J_mult.map_mul_of_coprime ((h2p.mul_right hc).pow_left _), J_pow hp]
      simp only [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_pow, Nat.succ_eq_add_one]
      linear_combination (p : ℤ)^(k+1) * (((p : ℤ)^(k+1))^2-((p : ℤ)^k)^2) * ih

end A208895

theorem OMA.solution : type_of% @OMA.S_oeis_a208895.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  rw [A208895.card_sols, A208895.formula_eq, ← A208895.assemble A208895.odd_count A208895.C_two_pow n]
  omega
