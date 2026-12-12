import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

namespace BealLayers.CommonOrders
open Finset

def chordFactor (a b:ℤ) (p:ℕ) := ∑ i ∈ range p, a^i*b^(p-1-i)

theorem chord_factorization (a b:ℤ) (p:ℕ) :
    chordFactor a b p*(a-b)=a^p-b^p := geom_sum₂_mul a b p

private theorem prime_chord_factor {a b:ℤ} {p:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime a b) (big:p<(chordFactor a b p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣chordFactor a b p ∧ ¬(q:ℤ)∣a-b := by
  let F := chordFactor a b p
  have unitA {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) : ¬(q:ℤ)∣a := by
    intro da
    have db : (q:ℤ)∣b := (dvd_sub_right da).mp d
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime da db)
  have only {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) (f:(q:ℤ)∣F) : q=p := by
    by_contra ne
    have np : ¬(q:ℤ)∣(p:ℤ) := by exact_mod_cast (fun (h:q∣p) => ne ((Nat.prime_dvd_prime_iff_eq qq pP).mp h))
    exact not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp qq) d (unitA qq d) np f
  by_contra! fail
  have linear {q:ℕ} (qq:q.Prime) (d:q∣F.natAbs) : (q:ℤ)∣a-b :=
    fail q qq (Int.natAbs_dvd_natAbs.mp (by simpa using d))
  obtain ⟨q,qq,dq⟩ := Nat.exists_prime_and_dvd (show F.natAbs≠1 by have := pP.one_lt; change p<F.natAbs at big; omega)
  have dqp := only qq (linear qq dq) (Int.natAbs_dvd_natAbs.mp (by simpa using dq))
  subst q
  have dib := linear qq dq
  obtain ⟨k,ek⟩ := dq
  have loop : k≠1 := by intro one; rw [one,mul_one] at ek; exact (Nat.ne_of_lt big) ek.symm
  obtain ⟨r,rr,dr⟩ := Nat.exists_prime_and_dvd loop
  have rad : r∣F.natAbs := ek ▸ dvd_mul_of_dvd_right dr _
  have rs := only rr (linear rr rad) (Int.natAbs_dvd_natAbs.mp (by simpa using rad))
  subst r
  have f2 : (p:ℤ)^2∣F := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_pow,Int.natAbs_natCast,ek,pow_two]
    exact Nat.mul_dvd_mul_left p dr)
  obtain ⟨l,el⟩ := dib
  have ab : a=b+p*l := by linarith
  have e := odd_sq_dvd_geom_sum₂_sub b l po
  rw [←ab] at e
  have fp : (p:ℤ)^2∣(p:ℤ)*b^(p-1) := (dvd_sub_right f2).mp e
  rw [sq] at fp
  have pb := (Nat.prime_iff_prime_int.mp pP).dvd_of_dvd_pow
    ((mul_dvd_mul_iff_left (by exact_mod_cast pP.ne_zero : (p:ℤ)≠0)).mp fp)
  exact unitA pP ⟨l,el⟩ (ab ▸ dvd_add pb (dvd_mul_right ..))

theorem primitive_order_from_factor {x y:ℤ} {p k:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime x y) (big:p<(chordFactor (x^(p^k)) (y^(p^k)) p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) ∧
      ¬(q:ℤ)∣y ∧ orderOf ((x:ZMod q)*(y:ZMod q)⁻¹)=p^(k+1) ∧ 2*p^(k+1)∣q-1 := by
  let a:=x^(p^k)
  let b:=y^(p^k)
  obtain ⟨q,qq,f,nz⟩ := prime_chord_factor pP po ((co.pow_left (m:=p^k)).pow_right (n:=p^k)) big
  letI : Fact q.Prime := ⟨qq⟩
  letI : Fact p.Prime := ⟨pP⟩
  have e : (q:ℤ)∣a^p-b^p := (chord_factorization a b p) ▸ dvd_mul_of_dvd_left f _
  have eq : (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) := by simpa [a,b,pow_succ p k,pow_mul] using e
  have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr eq
  push_cast at red
  have no : ¬(q:ℤ)∣y := by
    intro d
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    rw [zz,zero_pow (pow_ne_zero _ pP.ne_zero),sub_zero] at red
    have xd : (q:ℤ)∣x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero red)
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime xd d)
  have ny : (y:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp no
  let r := (x:ZMod q)/(y:ZMod q)
  have fin : r^(p^(k+1))=1 := (div_pow ..).trans ((div_eq_one_iff_eq (pow_ne_zero _ ny)).mpr (sub_eq_zero.mp red))
  have non : r^(p^k)≠1 := by
    intro h
    have same := (div_eq_one_iff_eq (pow_ne_zero _ ny)).mp ((div_pow ..).symm.trans h)
    apply nz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr same
  have order := orderOf_eq_prime_pow non fin
  have rn : r≠0 := by intro z; rw [z,zero_pow (pow_ne_zero _ pP.ne_zero)] at fin; exact zero_ne_one fin
  have dv : p^(k+1)∣q-1 := order ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one rn)
  have q2 : q≠2 := by rintro rfl; have h := Nat.dvd_one.mp dv; simp [pP.ne_one,Nat.succ_ne_zero] at h
  have tq : 2∣q-1 := by obtain ⟨j,hj⟩ := qq.odd_of_ne_two q2; exact ⟨j,by omega⟩
  exact ⟨q,qq,eq,no,by simpa only [r,div_eq_mul_inv] using order,
    ((Nat.prime_two.coprime_iff_not_dvd.mpr po.not_two_dvd_nat).pow_right _).mul_dvd_of_dvd_of_dvd tq dv⟩

private theorem large_index {a p:ℕ} (ha:2≤a) (p5:5≤p) : 2*p<a^(p-1) := by
  have bound (k:ℕ) : 2*(k+5)<2^(k+4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+4=(k+4)+1 by omega,pow_succ]
      omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p5
  have h := bound k
  rw [show 5+k-1=k+4 by omega]
  exact (by simpa [add_comm] using h : 2*(5+k)<2^(k+4)).trans_le (Nat.pow_le_pow_left ha _)

theorem large_signed_factors {a b p:ℕ} (bpos:0<b) (ab:b<a) (p5:5≤p) (po:Odd p) :
    p<(chordFactor a b p).natAbs ∧ p<(chordFactor a (-(b:ℤ)) p).natAbs := by
  have a2 : 2≤a := by omega
  have ib := large_index a2 p5
  have bp : b^(p-1)≤a^(p-1) := Nat.pow_le_pow_left ab.le _
  have step : p=p-1+1 := by omega
  have ep : a^p=a^(p-1)*a := by conv_lhs => rw [step,pow_succ]
  have eb : b^p=b^(p-1)*b := by conv_lhs => rw [step,pow_succ]
  have bp' : (b:ℤ)^p≤(a:ℤ)^(p-1)*b := by exact_mod_cast (show b^p≤a^(p-1)*b by rw [eb]; gcongr)
  have ep' : (a:ℤ)^p=(a:ℤ)^(p-1)*a := by exact_mod_cast ep
  have ib' : 2*(p:ℤ)<(a:ℤ)^(p-1) := by exact_mod_cast ib
  have ab' : (b:ℤ)<a := by exact_mod_cast ab
  have nonneg : 0≤(b:ℤ)^p := by positivity
  have ap : 0<(a:ℤ) := by omega
  constructor
  · have id := chord_factorization (a:ℤ) (b:ℤ) p
    have gt : (p:ℤ)<chordFactor a b p := by
      apply lt_of_mul_lt_mul_right (a:=(a:ℤ)-b) _ (by positivity)
      rw [id,ep']
      nlinarith only [bp',mul_pos (show (p:ℤ)<(a:ℤ)^(p-1) by omega |> sub_pos.mpr) (sub_pos.mpr ab')]
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact gt.trans_le (le_abs_self _)
  · have id := chord_factorization (a:ℤ) (-(b:ℤ)) p
    rw [po.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at id
    have gt : (p:ℤ)<chordFactor a (-(b:ℤ)) p := by
      apply lt_of_mul_lt_mul_right (a:=(a:ℤ)+b) _ (by positivity)
      rw [id,ep']
      nlinarith only [nonneg,mul_pos (sub_pos.mpr ib') ap,mul_nonneg (show 0≤(p:ℤ) by positivity) (sub_nonneg.mpr ab'.le)]
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact gt.trans_le (le_abs_self _)

def signedEndpoint (plus : Bool) (b : ℕ) : ℤ := if plus then -(b:ℤ) else b

/-- The same rational ratio modulo each prime records the full prime-power
index, for a sum with odd index and for a difference with arbitrary index. -/
theorem signed_common_order {x y n p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (plus:Bool) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣(x:ℤ)^n-(signedEndpoint plus y)^n ∧
      ¬(q:ℤ)∣signedEndpoint plus y ∧
      orderOf ((x:ZMod q)*((signedEndpoint plus y:ℤ):ZMod q)⁻¹)=p^(k+1) ∧ 2*p^(k+1)∣q-1 := by
  have po := pp.odd_of_ne_two (by omega)
  let j:=p^k
  have bj : 0<y^j := pow_pos yp _
  have lj : y^j<x^j := Nat.pow_lt_pow_left yx (pow_ne_zero _ pp.ne_zero)
  have marks := large_signed_factors bj lj p5 po
  have big : p<(chordFactor ((x:ℤ)^j) ((signedEndpoint plus y)^j) p).natAbs := by
    cases plus
    · exact_mod_cast marks.1
    · let oj : Odd j := po.pow
      change p<(chordFactor ((x:ℤ)^j) ((-(y:ℤ))^j) p).natAbs
      rw [oj.neg_pow]
      exact_mod_cast marks.2
  have c : IsCoprime (x:ℤ) (signedEndpoint plus y) := by
    cases plus
    · exact xy.cast (R:=ℤ)
    · exact (xy.cast (R:=ℤ)).neg_right
  obtain ⟨q,qq,dq,ny,order,last⟩ := primitive_order_from_factor pp po c big
  refine ⟨q,qq,?_,ny,by simpa only [Int.cast_natCast] using order,last⟩
  obtain ⟨m,hm⟩ := dv
  rw [hm,pow_mul,pow_mul]
  exact dq.trans (sub_dvd_pow_sub_pow ..)

theorem plus_prime_marks {x y z n m p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (odd:Odd n)
    (eq:x^n+y^n=z^m) :
    ∃ r q:ℕ, r.Prime ∧ r∣z ∧ r∣x+y ∧ q.Prime ∧ q∣z ∧ 2*p^(k+1)∣q-1 ∧ r≠q := by
  obtain ⟨q,qq,d,ny,order,last⟩ := signed_common_order yp yx xy pp p5 dv true
  simp only [signedEndpoint,if_true,odd.neg_pow,sub_neg_eq_add] at d
  have qz := qq.dvd_of_dvd_pow (show q∣z^m by rw [←eq]; exact_mod_cast d)
  obtain ⟨r,rr,rd⟩ := Nat.exists_prime_and_dvd (show x+y≠1 by omega)
  have rz := rr.dvd_of_dvd_pow (show r∣z^m by rw [←eq]; exact rd.trans (odd.nat_add_dvd_pow_add_pow x y))
  refine ⟨r,q,rr,rz,rd,qq,qz,last,?_⟩
  rintro rfl
  letI : Fact r.Prime := ⟨rr⟩
  have mod := (ZMod.natCast_eq_zero_iff _ _).mpr rd
  push_cast at mod
  have nz : (-(y:ZMod r))≠0 := by
    intro h
    exact ny ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [signedEndpoint] using h))
  have rat : (x:ZMod r)*((signedEndpoint true y:ℤ):ZMod r)⁻¹=1 := by
    simp only [signedEndpoint,if_true,Int.cast_neg,Int.cast_natCast]
    rw [show (x:ZMod r)= -y by linear_combination mod]
    exact mul_inv_cancel₀ nz
  have impossible : p^(k+1)=1 := order.symm.trans (by rw [rat,orderOf_one])
  simpa [pp.ne_one] using impossible

theorem gap_prime_marks {x y z n m p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (eq:y^n+z^m=x^n) :
    ∃ q:ℕ, q.Prime ∧ q∣z ∧ 2*p^(k+1)∣q-1 ∧ ¬q∣x-y := by
  obtain ⟨q,qq,d,ny,order,last⟩ := signed_common_order yp yx xy pp p5 dv false
  have eqZ : (x:ℤ)^n-(y:ℤ)^n=(z:ℤ)^m := by
    have ht : (y:ℤ)^n+(z:ℤ)^m=(x:ℤ)^n := by exact_mod_cast eq
    linear_combination -ht
  change (q:ℤ)∣(x:ℤ)^n-(y:ℤ)^n at d
  rw [eqZ] at d
  have qz := qq.dvd_of_dvd_pow (show q∣z^m by exact_mod_cast d)
  refine ⟨q,qq,qz,last,?_⟩
  intro diff
  letI : Fact q.Prime := ⟨qq⟩
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr diff
  rw [Nat.cast_sub yx.le] at e
  have ny' : (y:ZMod q)≠0 := fun h => ny ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [signedEndpoint] using h))
  have rat : (x:ZMod q)*((signedEndpoint false y:ℤ):ZMod q)⁻¹=1 := by
    simp only [signedEndpoint,Bool.false_eq_true,if_false,Int.cast_natCast,sub_eq_zero.mp e,mul_inv_cancel₀ ny']
  have impossible : 1=p^(k+1) := by simpa only [rat,orderOf_one] using order
  simpa [pp.ne_one] using impossible.symm

end BealLayers.CommonOrders

namespace BealLayers.ChordSupport

open BealLayers.CommonOrders

/-- At each odd prime step the chord acquires a prime outside its old support. -/
theorem fresh_chord_prime {z x p : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (hp : p.Prime) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ z^p - x^p ∧ ¬ q ∣ z-x ∧ 2*p ∣ q-1 := by
  have hz : 0 < z := by omega
  have hg := Finset.sum_lt_sum (s := Finset.range p) (f := fun _ => (1:ℕ))
    (g := fun i => z^i * x^(p-1-i))
    (fun i _ => Nat.mul_pos (Nat.pow_pos hz) (Nat.pow_pos hx))
    (show ∃ i ∈ Finset.range p, 1 < z^i*x^(p-1-i) from by
      refine ⟨1, Finset.mem_range.mpr hp.one_lt, ?_⟩
      have h : 0 < x^(p-1-1) := by positivity
      rw [pow_one]
      nlinarith)
  have hg' : p < ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by simpa using hg
  have habs : (chordFactor (z:ℤ) (x:ℤ) p).natAbs =
      ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by
    unfold chordFactor
    norm_cast
  have big : p < (chordFactor ((z:ℤ)^(p^0)) ((x:ℤ)^(p^0)) p).natAbs := by
    simpa only [pow_zero,pow_one,habs] using hg'
  obtain ⟨q,qq,div,unit,order,cong⟩ := primitive_order_from_factor hp ho (hc.cast (R:=ℤ)) big
  simp only [Nat.zero_add,pow_one,Int.cast_natCast] at div unit order cong
  have le := Nat.pow_le_pow_left hlt.le p
  have qdiv : q ∣ z^p-x^p := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_sub le]
    exact_mod_cast div
  refine ⟨q,qq,qdiv,?_,cong⟩
  intro old
  let : Fact q.Prime := ⟨qq⟩
  have equal := (ZMod.natCast_eq_zero_iff (z-x) q).mpr old
  rw [Nat.cast_sub hlt.le,sub_eq_zero] at equal
  have nx : (x:ZMod q) ≠ 0 := by
    intro zero
    have qx := (ZMod.natCast_eq_zero_iff x q).mp zero
    exact unit (by exact_mod_cast qx)
  rw [equal,mul_inv_cancel₀ nx,orderOf_one] at order
  exact hp.ne_one order.symm

/-- The count includes multiplicities in the exponent, and distinct primes in the chord. -/
theorem odd_chord_support_bound {z x d : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (ho : Odd d) :
    (z-x).primeFactors.card + ArithmeticFunction.cardFactors d ≤
      (z^d-x^d).primeFactors.card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d = 1
    · simp [one]
    have dp := ho.pos
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime one
    obtain ⟨k,hk⟩ := Nat.minFac_dvd d
    change d = p*k at hk
    have pk := hp.one_lt
    have kp : 0 < k := by by_contra! h; simp [Nat.le_zero.mp h] at hk; omega
    have klt : k < d := by nlinarith
    have od : Odd (p*k) := hk ▸ ho
    obtain ⟨po,ko⟩ := Nat.odd_mul.mp od
    have prior := ih k klt ko
    have hlt' := Nat.pow_lt_pow_left hlt kp.ne'
    have hr := fresh_chord_prime (Nat.pow_pos hx) hlt' ((hc.pow_left k).pow_right k) hp po
    obtain ⟨q,qq,dq,old,_⟩ := hr
    have h0 := (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt' hp.ne_zero)).ne'
    have mul := geom_sum₂_mul_of_ge hlt'.le p
    have incl := Nat.primeFactors_mono (show z^k-x^k ∣ (z^k)^p-(x^k)^p from
      mul ▸ dvd_mul_left _ _) h0
    have strict := Finset.ssubset_iff_subset_ne.mpr ⟨incl,by
      intro eq
      have mem := (Nat.mem_primeFactors.mpr ⟨qq,dq,h0⟩)
      rw [←eq] at mem
      exact old (Nat.mem_primeFactors.mp mem).2.1⟩
    have bound := Finset.card_lt_card strict
    rw [hk,Nat.mul_comm p k,pow_mul,pow_mul,ArithmeticFunction.cardFactors_mul kp.ne' hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
    omega

/-- A common odd mark on opposite sides of the equation is paid for by
distinct prime factors of the remaining base. -/
theorem odd_chord_power_support {z x b d r : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (ho : Odd d) (hr : 0 < r) (he : x^d+b^r=z^d) :
    (z-x).primeFactors.card + ArithmeticFunction.cardFactors d ≤ b.primeFactors.card := by
  have bound := odd_chord_support_bound hx hlt hc ho
  rw [show z^d-x^d=b^r by omega,Nat.primeFactors_pow b hr.ne'] at bound
  exact bound

end BealLayers.ChordSupport

namespace BealLayers.ChordSupport

theorem odd_chord_factorization_lift {z x q n : ℕ} (lt : x < z) (co : z.Coprime x)
    (qq : q.Prime) (old : q ∣ z-x) (odd : Odd n) :
    (z^n-x^n).factorization q = (z-x).factorization q + n.factorization q := by
  let : Fact q.Prime := ⟨qq⟩
  have unit : ¬q ∣ z := by
    intro h
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt h
      ((Nat.dvd_sub_iff_right lt.le h).mp old)) co
  simp only [Nat.factorization_def _ qq]
  rcases qq.eq_two_or_odd with eq | oq
  · subst q
    have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two
      (show (2:ℤ) ∣ (z:ℤ)-x by rw [← Int.natCast_sub lt.le]; exact_mod_cast old)
      (show ¬(2:ℤ)∣(z:ℤ) by exact_mod_cast unit) (n:=n)
      (show ¬(2:ℤ) ∣ (n:ℤ) by exact_mod_cast odd.not_two_dvd_nat)
    have eqv : padicValNat 2 (z^n-x^n) = padicValNat 2 (z-x) := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left lt odd.pos.ne')),
        padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt lt),
        ← Int.natCast_emultiplicity,← Int.natCast_emultiplicity,
        Int.natCast_sub (Nat.pow_le_pow_left lt.le n),Int.natCast_sub lt.le]
      exact_mod_cast h
    rw [eqv,padicValNat.eq_zero_of_not_dvd odd.not_two_dvd_nat,add_zero]
  · exact padicValNat.pow_sub_pow (Nat.odd_iff.mpr oq) lt old unit odd.pos.ne'

private theorem mixed_chord_growth {z x a b : ℕ} (hx : 0<x) (xz : x<z)
    (ha : 3≤a) (hb : 5≤b) :
    (z^a-x^a)*(z^b-x^b)*a*b < z^(a*b)-x^(a*b) := by
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have z2 : 2≤z := by omega
  have ex : a-1+(b-1)+1+b ≤ a*(b-1) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
    simp only [show 3+i-1=2+i by omega,show 5+j-1=4+j by omega]
    nlinarith
  have aa : a ≤ 2^(a-1) := by have h := (a-1).lt_two_pow_self; omega
  have bb : b ≤ 2^(b-1) := by have h := (b-1).lt_two_pow_self; omega
  have scale : a*b < z^(a-1+(b-1)+1) := calc
    a*b ≤ 2^(a-1)*2^(b-1) := Nat.mul_le_mul aa bb
    _ = 2^(a-1+(b-1)) := (pow_add ..).symm
    _ < 2^(a-1+(b-1)+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left z2 _
  have cg : (z^b-x^b)*(a*b) < (z^a)^(b-1) := calc
    _ ≤ z^b*(a*b) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ < z^b*z^(a-1+(b-1)+1) := Nat.mul_lt_mul_of_pos_left scale (by positivity)
    _ = z^(a-1+(b-1)+1+b) := by rw [mul_comm,←pow_add]
    _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) ex
  have term := Finset.single_le_sum (f:=fun i => (z^a)^i*(x^a)^(b-1-i))
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show b-1<b by omega))
  simp only [Nat.sub_self,pow_zero,mul_one] at term
  have fact := geom_sum₂_mul_of_ge (Nat.pow_le_pow_left xz.le a) b
  rw [pow_mul,pow_mul,← fact]
  nlinarith only [Nat.mul_lt_mul_of_pos_right (cg.trans_le term)
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz ap.ne'))]

/-- Combining two odd exponent layers creates a prime invisible on both
intermediate chords. The indices themselves can be composite. -/
theorem mixed_chord_fresh_prime {z x a b : ℕ} (hx : 0<x) (xz : x<z)
    (co : z.Coprime x) (ao : Odd a) (bo : Odd b) (ha : 3≤a) (hb : 5≤b) :
    ∃ q : ℕ, q.Prime ∧ q ∣ z^(a*b)-x^(a*b) ∧ ¬q∣z^a-x^a ∧ ¬q∣z^b-x^b := by
  let D := fun t : ℕ => z^t - x^t
  have pos {t : ℕ} (t0 : 0<t) : 0<D t := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz t0.ne')
  have bound := mixed_chord_growth hx xz ha hb
  by_contra! no
  have dv : D (a*b) ∣ D a * D b * a * b := by
    apply (Nat.factorization_prime_le_iff_dvd (pos (Nat.mul_pos ao.pos bo.pos)).ne'
      (mul_pos (mul_pos (mul_pos (pos ao.pos) (pos bo.pos)) ao.pos) bo.pos).ne').mp
    intro q qq
    by_cases div : q ∣ D (a*b)
    · simp only [Nat.factorization_mul (pos ao.pos).ne' (pos bo.pos).ne',
        Nat.factorization_mul (mul_pos (pos ao.pos) (pos bo.pos)).ne' ao.pos.ne',
        Nat.factorization_mul (mul_pos (mul_pos (pos ao.pos) (pos bo.pos)) ao.pos).ne' bo.pos.ne',
        Finsupp.add_apply]
      by_cases qa : q ∣ D a
      · have h := odd_chord_factorization_lift (Nat.pow_lt_pow_left xz ao.pos.ne')
          ((co.pow_left a).pow_right a) qq qa bo
        change (z^(a*b)-x^(a*b)).factorization q ≤ _
        rw [pow_mul,pow_mul,h]
        change (D a).factorization q + _ ≤ _
        omega
      · have qb := no q qq div qa
        have h := odd_chord_factorization_lift (Nat.pow_lt_pow_left xz bo.pos.ne')
          ((co.pow_left b).pow_right b) qq qb ao
        change (z^(a*b)-x^(a*b)).factorization q ≤ _
        rw [Nat.mul_comm a b,pow_mul,pow_mul,h]
        change (D b).factorization q + _ ≤ _
        omega
    · simp [Nat.factorization_eq_zero_of_not_dvd div]
  exact bound.not_ge (Nat.le_of_dvd
    (mul_pos (mul_pos (mul_pos (pos ao.pos) (pos bo.pos)) ao.pos) bo.pos) dv)

/-- The same ratio tests every exponent at a prime in a primitive chord. -/
theorem chord_order_test {z x q t : ℕ} (xz : x<z) (co : z.Coprime x)
    (qq : q.Prime) (ht : 0<t) (dq : q ∣ z^t-x^t) (n : ℕ) :
    q ∣ z^n-x^n ↔ orderOf ((z:ZMod q)*(x:ZMod q)⁻¹) ∣ n := by
  let : Fact q.Prime := ⟨qq⟩
  have nx : (x:ZMod q) ≠ 0 := by
    intro zero
    have dx := (ZMod.natCast_eq_zero_iff x q).mp zero
    have dz := (Nat.dvd_sub_iff_left (Nat.pow_le_pow_left xz.le t) (dvd_pow dx ht.ne')).mp dq
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow dz) dx) co
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.pow_le_pow_left xz.le n),
    Nat.cast_pow,Nat.cast_pow,sub_eq_zero,orderOf_dvd_iff_pow_eq_one,← div_eq_mul_inv,div_pow,
    div_eq_one_iff_eq (pow_ne_zero _ nx)]

private theorem intermediate_order {z x t q : ℕ} (xz : x<z) (co : z.Coprime x)
    (pt : t.Prime) (qq : q.Prime) (dq : q ∣ z^t-x^t) (old : ¬q∣z-x) :
    orderOf ((z:ZMod q)*(x:ZMod q)⁻¹) = t := by
  have test := chord_order_test xz co qq pt.pos dq
  apply ((pt.dvd_iff_eq ?_).mp ((test t).mp dq)).symm
  intro one
  apply old
  simpa only [pow_one] using (test 1).mpr (by rw [one])

/-- Three primes distinguish the two prime-index chords and their joint chord,
by exact multiplicative orders of a single rational ratio. -/
theorem three_orders_on_mixed_chord {z x a b : ℕ} (hx : 0<x) (xz : x<z)
    (co : z.Coprime x) (ap : a.Prime) (bp : b.Prime) (ao : Odd a) (ab : a<b) :
    ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧
      u ∣ z^(a*b)-x^(a*b) ∧ v ∣ z^(a*b)-x^(a*b) ∧ w ∣ z^(a*b)-x^(a*b) ∧
      orderOf ((z:ZMod u)*(x:ZMod u)⁻¹) = a ∧ orderOf ((z:ZMod v)*(x:ZMod v)⁻¹) = b ∧
      orderOf ((z:ZMod w)*(x:ZMod w)⁻¹) = a*b := by
  have a3 : 3≤a := by have := ap.one_lt; have := Nat.odd_iff.mp ao; omega
  have bo := bp.odd_of_ne_two (by omega)
  have b5 : 5≤b := by have := Nat.odd_iff.mp bo; omega
  obtain ⟨u,pu,du,nu,_⟩ := fresh_chord_prime hx xz co ap ao
  obtain ⟨v,pv,dv,nv,_⟩ := fresh_chord_prime hx xz co bp bo
  obtain ⟨w,pw,dw,na,nb⟩ := mixed_chord_fresh_prime hx xz co ao bo a3 b5
  have ou := intermediate_order xz co ap pu du nu
  have ov := intermediate_order xz co bp pv dv nv
  have hab := Nat.mul_pos ap.pos bp.pos
  have test := chord_order_test xz co pw hab dw
  have hdiv := (test (a*b)).mp dw
  let o := orderOf ((z:ZMod w)*(x:ZMod w)⁻¹)
  have da : a ∣ o := by
    by_contra no
    exact nb ((test b).mpr ((ap.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_left hdiv))
  have db : b ∣ o := by
    by_contra no
    exact na ((test a).mpr ((bp.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_right hdiv))
  have cp := (Nat.coprime_primes ap bp).mpr ab.ne
  have ou' := (chord_order_test xz co pu ap.pos du (a*b)).mpr
    (ou ▸ dvd_mul_right a b)
  have ov' := (chord_order_test xz co pv bp.pos dv (a*b)).mpr
    (ov ▸ dvd_mul_left b a)
  exact ⟨u,v,w,pu,pv,pw,ou',ov',dw,ou,ov,Nat.dvd_antisymm hdiv (cp.mul_dvd_of_dvd_of_dvd da db)⟩

/-- Opposite-side marks sharing two distinct odd primes force at least
three distinct primes on the remaining base. -/
theorem mixed_chord_output_three {z x c d r a b : ℕ} (hx : 0<x) (xz : x<z)
    (co : z.Coprime x) (ap : a.Prime) (bp : b.Prime) (ao : Odd a) (ab : a<b)
    (mark : a*b ∣ d) (hd : 0<d) (hr : 0<r) (eq : x^d+c^r=z^d) : 3≤c.primeFactors.card := by
  obtain ⟨u,v,w,pu,pv,pw,du,dv,dw,ou,ov,ow⟩ := three_orders_on_mixed_chord hx xz co ap bp ao ab
  obtain ⟨k,hk⟩ := mark
  have cpos : 0<c := by
    have hlt := Nat.pow_lt_pow_left xz hd.ne'
    by_contra! h
    simp [Nat.le_zero.mp h,zero_pow hr.ne'] at eq
    omega
  have divides : z^(a*b)-x^(a*b) ∣ z^d-x^d := by
    rw [hk,pow_mul z (a*b) k,pow_mul x (a*b) k]
    exact (geom_sum₂_mul_of_ge (Nat.pow_le_pow_left xz.le (a*b)) k) ▸ dvd_mul_left _ _
  have mem {p : ℕ} (pp : p.Prime) (h : p ∣ z^(a*b)-x^(a*b)) : p ∈ c.primeFactors := by
    apply pp.mem_primeFactors _ cpos.ne'
    apply pp.dvd_of_dvd_pow (n:=r)
    rw [show c^r=z^d-x^d by omega]
    exact h.trans divides
  have uv : u≠v := by rintro rfl; omega
  have low : a < a*b ∧ b < a*b := by have := ap.one_lt; have := bp.one_lt; constructor <;> nlinarith
  have uw : u≠w := by rintro rfl; omega
  have vw : v≠w := by rintro rfl; omega
  have inc : ({u,v,w}:Finset ℕ) ⊆ c.primeFactors := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro (mem pu du) (And.intro (mem pv dv) (mem pw dw))
  simpa [uv,uw,vw] using Finset.card_le_card inc

end BealLayers.ChordSupport

/- Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

namespace BealLayers.ChordSupport

/-- At each supporting prime, the valuation separates into a quantity
depending on the endpoints alone and the valuation of the odd index. -/
theorem fermat_chord_valuation {z x d q : ℕ} (xz : x<z) (co : z.Coprime x)
    (od : Odd d) (qq : q.Prime) (hit : q ∣ z^d-x^d) :
    (z^d-x^d).factorization q =
      (z^(q-1)-x^(q-1)).factorization q + d.factorization q := by
  let : Fact q.Prime := ⟨qq⟩
  have nox : ¬q∣x := by
    intro h
    have hz := (Nat.dvd_sub_iff_left (Nat.pow_le_pow_left xz.le d) (dvd_pow h od.pos.ne')).mp hit
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow hz) h) co
  have noz : ¬q∣z := by
    intro h
    have hx := (Nat.dvd_sub_iff_right (Nat.pow_le_pow_left xz.le d) (dvd_pow h od.pos.ne')).mp hit
    exact nox (qq.dvd_of_dvd_pow hx)
  have nx : (x:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff x q).mp nox
  have nz : (z:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff z q).mp noz
  have fresh : q ∣ z^(q-1)-x^(q-1) := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.pow_le_pow_left xz.le _),
      Nat.cast_pow,Nat.cast_pow,sub_eq_zero,ZMod.pow_card_sub_one_eq_one nz,
      ZMod.pow_card_sub_one_eq_one nx]
  rcases qq.eq_two_or_odd with two | oq
  · subst q
    simp only [show 2-1=1 by decide,pow_one] at fresh ⊢
    exact odd_chord_factorization_lift xz co Nat.prime_two fresh od
  have qm : 0<q-1 := by have := qq.one_lt; omega
  have lte := padicValNat.pow_sub_pow (Nat.odd_iff.mpr oq)
    (Nat.pow_lt_pow_left xz od.pos.ne') hit (fun h => noz (qq.dvd_of_dvd_pow h)) qm.ne'
  have nr : ¬q∣q-1 := fun h => (Nat.le_of_dvd qm h).not_gt (by omega)
  rw [padicValNat.eq_zero_of_not_dvd nr,add_zero] at lte
  have ext := odd_chord_factorization_lift (Nat.pow_lt_pow_left xz qm.ne')
    ((co.pow_left _).pow_right _) qq fresh od
  simp only [Nat.factorization_def _ qq] at ext ⊢
  rw [← pow_mul,← pow_mul,Nat.mul_comm d (q-1),pow_mul,pow_mul] at lte
  exact lte.symm.trans ext

/-- A finite exact test for a common natural root. The Fermat chord at q
depends only on the two endpoints, while d provides an explicit correction. -/
theorem odd_chord_integer_root_iff {z x d r : ℕ} (xz : x<z) (co : z.Coprime x)
    (od : Odd d) :
    (∃ c : ℕ, z^d-x^d=c^r) ↔ ∀ q ∈ (z^d-x^d).primeFactors,
      r ∣ (z^(q-1)-x^(q-1)).factorization q + d.factorization q := by
  rw [BealLayers.LocalGlobal.power_iff_factorization
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz od.pos.ne'))]
  exact forall_congr' fun q => forall_congr' fun h =>
    (fermat_chord_valuation xz co od (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)) ▸ Iff.rfl

/-- Every supporting prime coprime to the index forces a Fermat congruence
through the full precision of the global power. -/
theorem unramified_chord_power_congruence {z x d r c q : ℕ} (xz : x<z)
    (co : z.Coprime x) (od : Odd d) (qq : q.Prime) (hit : q ∣ z^d-x^d)
    (nd : ¬q∣d) (eq : z^d-x^d=c^r) : z^(q-1) ≡ x^(q-1) [MOD q^r] := by
  have zp := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz od.pos.ne')
  have F := fermat_chord_valuation xz co od qq hit
  rw [Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at F
  have dv := (odd_chord_integer_root_iff (r:=r) xz co od).mp ⟨c,eq⟩ q
    (qq.mem_primeFactors hit zp.ne')
  rw [Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at dv
  have pos := (qq.dvd_iff_one_le_factorization zp.ne').mp hit
  rw [F] at pos
  have qm : 0<q-1 := by have := qq.one_lt; omega
  have le := Nat.pow_le_pow_left xz.le (q-1)
  have good := (qq.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz qm.ne')).ne').mpr
    (Nat.le_of_dvd (by omega) dv)
  exact ((Nat.modEq_iff_dvd' le).mpr good).symm

end BealLayers.ChordSupport

/- Linear factors of sums of powers with an odd common input index. -/

namespace BealLayers.LocalGlobal

private theorem odd_dyadic_lte {U V d : ℕ} (up : 0 < U) (od : Odd d)
    (sd : 2 ∣ U+V) (nu : ¬ 2 ∣ U) :
    padicValNat 2 (U^d+V^d) = padicValNat 2 (U+V) := by
  have sz : (2:ℤ) ∣ (U:ℤ)-(-(V:ℤ)) := by simpa using (Int.natCast_dvd_natCast.mpr sd)
  have uz : ¬(2:ℤ) ∣ (U:ℤ) := by exact_mod_cast nu
  have dz : ¬(2:ℤ) ∣ (d:ℤ) := by exact_mod_cast od.not_two_dvd_nat
  have e := emultiplicity_pow_sub_pow_of_prime Int.prime_two sz uz dz
  rw [od.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at e
  rw [← Nat.cast_inj (R := ℕ∞), padicValNat_eq_emultiplicity (show U^d+V^d≠0 by positivity),
    padicValNat_eq_emultiplicity (show U+V≠0 by positivity)]
  rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity (a:=2) (b:=U+V)]
  exact_mod_cast e

/-- Exact output order at all primes of the linear factor, including 2. -/
theorem odd_linear_multiplicity {U V d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (hp : p.Prime) (ps : p ∣ U+V) :
    (U^d+V^d).factorization p = (U+V).factorization p + d.factorization p := by
  have nu : ¬ p ∣ U := fun pu => hp.not_dvd_one <|
    co.gcd_eq_one ▸ Nat.dvd_gcd pu ((Nat.dvd_add_right pu).mp ps)
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  rcases eq_or_ne p 2 with rfl | pn
  · rw [padicValNat.eq_zero_of_not_dvd od.not_two_dvd_nat, add_zero]
    exact odd_dyadic_lte up od ps nu
  · exact padicValNat.pow_add_pow (hp.odd_of_ne_two pn) ps nu od

/-- The part of a number on a specified finite set of primes. -/
def primePart (S : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

theorem primePart_dvd (S : Finset ℕ) {n : ℕ} (hn : 0 < n) : primePart S n ∣ n := by
  have eq : primePart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
    unfold primePart
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p ps pn
    have no : p ∉ n.primeFactors := fun z => pn (Finset.mem_inter.mpr ⟨ps,z⟩)
    have zer : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using no)
    simp [zer]
  rw [eq]
  calc
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors _ Finset.inter_subset_right
    _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm

/-- Multiplication by exactly the part of d supported on U+V turns the
linear factor into an rth power. The recovered root divides the original C. -/
theorem odd_linear_twisted_power {U V d C r : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (eq : U^d+V^d=C^r) :
    (U+V) * primePart (U+V).primeFactors d = (primePart (U+V).primeFactors C)^r ∧
    primePart (U+V).primeFactors d ∣ d ∧ primePart (U+V).primeFactors C ∣ C := by
  refine ⟨?_, primePart_dvd _ od.pos, primePart_dvd _ cp⟩
  let S := (U+V).primeFactors
  have linear : U+V = ∏ p ∈ S, p ^ (U+V).factorization p :=
    Nat.prod_primeFactors_pow_factorization (by positivity)
  calc
    _ = (∏ p ∈ S, p ^ (U+V).factorization p) * (∏ p ∈ S, p ^ d.factorization p) :=
      congrArg (· * primePart S d) linear
    _ = ∏ p ∈ S, (p ^ C.factorization p)^r := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p ps
      have e := odd_linear_multiplicity up co od (Nat.prime_of_mem_primeFactors ps) (Nat.dvd_of_mem_primeFactors ps)
      rw [eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at e
      rw [← pow_add, ← pow_mul, ← e, mul_comm r]
    _ = _ := Finset.prod_pow ..

theorem mixed_odd_linear_twist {A B i j d C r : ℕ} (ap : 0 < A) (co : A.Coprime B)
    (di : d ∣ i) (dj : d ∣ j) (od : Odd d) (cp : 0 < C) (eq : A^i+B^j = C^r) :
    let L := A^(i/d)+B^(j/d)
    L * primePart L.primeFactors d = (primePart L.primeFactors C)^r ∧
    primePart L.primeFactors d ∣ d ∧ primePart L.primeFactors C ∣ C := by
  exact odd_linear_twisted_power (pow_pos ap _) ((co.pow_left _).pow_right _) od cp
    (by rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel di, Nat.div_mul_cancel dj])

end BealLayers.LocalGlobal

namespace BealLayers.ChordSupport

private theorem signs_exclusive {a b q : ℕ} (le : b≤a) (qq : q.Prime) (oq : Odd q)
    (unit : ¬q∣a) (plus : q∣a+b) (minus : q∣a-b) : False := by
  have dd : q∣2*a := (show a+b+(a-b)=2*a by omega) ▸ dvd_add plus minus
  have q2 := (qq.dvd_mul.mp dd).resolve_right unit
  exact oq.not_two_dvd_nat (by rw [(Nat.prime_dvd_prime_iff_eq qq Nat.prime_two).mp q2])

/-- The odd local places use the same Fermat chord for a sum and a difference.
At the dyadic place an odd sum uses the linear sum of its endpoints. -/
theorem fermat_sum_valuation {z x d q : ℕ} (xz : x<z) (co : z.Coprime x)
    (od : Odd d) (qq : q.Prime) (hit : q ∣ z^d+x^d) :
    (z^d+x^d).factorization q =
      (if q=2 then (z+x).factorization q else (z^(q-1)-x^(q-1)).factorization q)
        + d.factorization q := by
  let : Fact q.Prime := ⟨qq⟩
  have zp : 0<z := by omega
  by_cases two : q=2
  · subst q
    rw [if_pos rfl]
    apply BealLayers.LocalGlobal.odd_linear_multiplicity zp co od Nat.prime_two
    have sq (a : ZMod 2) : a^d=a := by
      fin_cases a
      · exact zero_pow od.pos.ne'
      · exact one_pow _
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at h
    rw [sq,sq] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using h
  rw [if_neg two]
  have oq := qq.odd_of_ne_two two
  have noz : ¬q∣z := by
    intro h
    have dx := (Nat.dvd_add_iff_right (dvd_pow h od.pos.ne')).mpr hit
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt h (qq.dvd_of_dvd_pow dx)) co
  have nox : ¬q∣x := by
    intro h
    have dz := (Nat.dvd_add_iff_left (dvd_pow h od.pos.ne')).mpr hit
    exact noz (qq.dvd_of_dvd_pow dz)
  have qm : 0<q-1 := by have := qq.one_lt; omega
  have flt : q ∣ z^(q-1)-x^(q-1) := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.pow_le_pow_left xz.le _),
      Nat.cast_pow,Nat.cast_pow,sub_eq_zero,
      ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff z q).mp noz),
      ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff x q).mp nox)]
  have fac (t : ℕ) : (z^2)^t-(x^2)^t=(z^t+x^t)*(z^t-x^t) := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm 2 t,pow_mul,pow_mul,Nat.pow_two_sub_pow_two]
  have big := fermat_chord_valuation (Nat.pow_lt_pow_left xz (by decide : 2≠0))
    ((co.pow_left 2).pow_right 2) od qq (fac d ▸ dvd_mul_of_dvd_left hit _)
  rw [fac,fac,Nat.factorization_mul (by positivity)
        (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz od.pos.ne')).ne',
      Nat.factorization_mul (by positivity)
        (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz qm.ne')).ne',Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (signs_exclusive (Nat.pow_le_pow_left xz.le d) qq oq
        (fun h => noz (qq.dvd_of_dvd_pow h)) hit),
      Nat.factorization_eq_zero_of_not_dvd (fun h => signs_exclusive (Nat.pow_le_pow_left xz.le (q-1))
        qq oq (fun v => noz (qq.dvd_of_dvd_pow v)) h flt),add_zero,zero_add] at big
  exact big

/-- An integer root exists precisely when all the local Fermat valuations
have the required residue after correcting for the common index. -/
theorem odd_sum_integer_root_iff {z x d r : ℕ} (xz : x<z) (co : z.Coprime x) (od : Odd d) :
    (∃ c : ℕ, z^d+x^d=c^r) ↔ ∀ q ∈ (z^d+x^d).primeFactors,
      r ∣ (if q=2 then (z+x).factorization q else (z^(q-1)-x^(q-1)).factorization q)
        + d.factorization q := by
  have zp : 0<z := by omega
  rw [BealLayers.LocalGlobal.power_iff_factorization (show 0<z^d+x^d by positivity)]
  exact forall_congr' fun q => forall_congr' fun h =>
    (fermat_sum_valuation xz co od (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)) ▸ Iff.rfl

/-- Whether a prime sees the sum is an order test on the signed ratio
of the endpoints. This changes with the index only through divisibility. -/
theorem signed_order_hits_sum {z x q d : ℕ} (qq : q.Prime) (nx : ¬q∣x) (od : Odd d) :
    q ∣ z^d+x^d ↔ orderOf ((-(z:ZMod q))*(x:ZMod q)⁻¹) ∣ d := by
  let : Fact q.Prime := ⟨qq⟩
  have nz := mt (ZMod.natCast_eq_zero_iff x q).mp nx
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,
    orderOf_dvd_iff_pow_eq_one,← div_eq_mul_inv,div_pow,div_eq_one_iff_eq (pow_ne_zero _ nz),
    od.neg_pow]
  constructor <;> intro h <;> linear_combination -h

/-- The same endpoints can now be tested over varying odd indices, using only
the signed ratio order and the Fermat valuation at each local place. -/
theorem odd_sum_integer_root_iff_local_orders {z x d r : ℕ} (xz : x<z)
    (co : z.Coprime x) (od : Odd d) :
    (∃ c : ℕ, z^d+x^d=c^r) ↔ ∀ q : ℕ, q.Prime → ¬q∣x →
      orderOf ((-(z:ZMod q))*(x:ZMod q)⁻¹) ∣ d →
      r ∣ (if q=2 then (z+x).factorization q else (z^(q-1)-x^(q-1)).factorization q)
        + d.factorization q := by
  rw [odd_sum_integer_root_iff xz co od]
  have zp : 0<z := by omega
  constructor
  · intro bound q qq nx dv
    exact bound q (qq.mem_primeFactors ((signed_order_hits_sum qq nx od).mpr dv) (by positivity))
  · intro bound q mem
    obtain ⟨qq,hit,_⟩ := Nat.mem_primeFactors.mp mem
    have nx : ¬q∣x := by
      intro h
      have dz := (Nat.dvd_add_iff_left (dvd_pow h od.pos.ne')).mpr hit
      exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow dz) h) co
    exact bound q qq nx ((signed_order_hits_sum qq nx od).mp hit)

/-- A single ordinary Fermat valuation excludes a whole family of odd input
indices and every output exponent at least two. -/
theorem ordinary_prime_excludes_odd_sum {z x d r q : ℕ} (xz : x<z) (co : z.Coprime x)
    (od : Odd d) (qq : q.Prime) (q2 : q≠2) (nx : ¬q∣x) (nd : ¬q∣d)
    (hit : orderOf ((-(z:ZMod q))*(x:ZMod q)⁻¹) ∣ d)
    (simple : (z^(q-1)-x^(q-1)).factorization q=1) (hr : 2≤r) :
    ¬∃ c : ℕ, z^d+x^d=c^r := by
  intro root
  have bound := (odd_sum_integer_root_iff_local_orders xz co od).mp root q qq nx hit
  rw [if_neg q2,simple,Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at bound
  have := Nat.dvd_one.mp bound
  omega

end BealLayers.ChordSupport

namespace BealLayers.LocalGlobal

/-- With exactly two prime divisors of the output, one supplies the linear
factor and the other supplies the cyclotomic factor, up to their common
divisor with the index. The latter prime is 1 modulo twice the index. -/
theorem two_prime_odd_layer {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d + V^d = C^r) (card : C.primeFactors.card = 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < a ∧ 0 < b ∧ C = p^a * q^b ∧
      (U+V) * (U+V).gcd d = p^(r*a) ∧
      (U^d+V^d)/(U+V) = (U+V).gcd d * q^(r*b) ∧ 2*d ∣ q-1 := by
  have cp : 0 < C := by
    by_contra! hz
    have z : C = 0 := by omega
    simp [z] at card
  obtain ⟨q, qq, qc, qn⟩ := OMA.R_BealConjecture_beal_conjecture_R3.exists_new_prime up vp co od dg (by omega) eq
  obtain ⟨p, pp, pl⟩ := Nat.exists_prime_and_dvd (show U+V ≠ 1 by omega)
  have lifts {s : ℕ} (sp : s.Prime) (sl : s ∣ U+V) : s ∣ C :=
    sp.dvd_of_dvd_pow (eq ▸ sl.trans (od.nat_add_dvd_pow_add_pow U V) : s ∣ C^r)
  have pc := lifts pp pl
  have pq : p ≠ q := fun h => qn (h ▸ pl)
  have pc' := pp.mem_primeFactors pc cp.ne'
  have qc' := qq.mem_primeFactors qc cp.ne'
  have sc : C.primeFactors = {p,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      rcases Finset.mem_insert.mp hs with h | h
      · simpa [h] using pc'
      · simpa [Finset.mem_singleton.mp h] using qc'
    · simp [pq, card]
  have sl : (U+V).primeFactors = {p} := by
    ext s
    constructor
    · intro hs
      have sp := Nat.prime_of_mem_primeFactors hs
      have sd := Nat.dvd_of_mem_primeFactors hs
      have sm := sp.mem_primeFactors (lifts sp sd) cp.ne'
      rw [sc, Finset.mem_insert, Finset.mem_singleton] at sm
      rcases sm with rfl | rfl
      · simp
      · exact (qn sd).elim
    · intro hs
      obtain rfl := Finset.mem_singleton.mp hs
      exact pp.mem_primeFactors pl (by omega)
  let a := C.factorization p
  let b := C.factorization q
  have ap : 0 < a := (pp.dvd_iff_one_le_factorization cp.ne').mp pc
  have bp : 0 < b := (qq.dvd_iff_one_le_factorization cp.ne').mp qc
  have facC : C = p^a * q^b := by
    simpa [sc, pq, a, b] using Nat.prod_primeFactors_pow_factorization cp.ne'
  have mark : primePart (U+V).primeFactors d = (U+V).gcd d := by
    by_cases e : p = d
    · subst d
      simp [primePart, sl, pp.factorization_self, Nat.gcd_eq_right pl]
    · have npd : ¬ p ∣ d := fun h => e ((Nat.prime_dvd_prime_iff_eq pp dp).mp h)
      have ndl : ¬ d ∣ U+V := by
        intro h
        have hh := dp.mem_primeFactors h (show U+V ≠ 0 by omega)
        rw [sl] at hh
        exact e (Finset.mem_singleton.mp hh).symm
      have gg := (dp.coprime_iff_not_dvd.mpr ndl).symm.gcd_eq_one
      simp [primePart, sl, gg, Nat.factorization_eq_zero_of_not_dvd npd]
  have root : primePart (U+V).primeFactors C = p^a := by simp [primePart, sl, a]
  have lw := (odd_linear_twisted_power up co od cp eq).1
  rw [mark, root, ← pow_mul, mul_comm a r] at lw
  have prodEq : U^d+V^d = (U+V) * ((U+V).gcd d * q^(r*b)) := calc
    _ = C^r := eq
    _ = p^(r*a) * q^(r*b) := by
      nth_rw 1 [facC]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a r, mul_comm b r]
    _ = _ := by rw [← lw, mul_assoc]
  have qu : (U^d+V^d)/(U+V) = (U+V).gcd d * q^(r*b) := by
    rw [prodEq, Nat.mul_div_cancel_left _ (show 0 < U+V by omega)]
  have qsum : q ∣ U^d+V^d := eq.symm ▸ (dvd_pow qc (by omega : r ≠ 0))
  have qm := OMA.R_BealConjecture_beal_conjecture_R3.new_prime_congruence (k := 0) dp od qq co
    (by simpa using qsum) (by simpa using qn)
  exact ⟨p, q, a, b, pp, qq, pq, ap, bp, facC, lw, qu, by simpa using qm⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem binomial_three_terms (x y : ℤ) (n : ℕ) :
    ∃ t : ℤ, (x+y)^(n+2) = x^(n+2) + (n+2 : ℕ)*x^(n+1)*y +
      ((n+2).choose 2 : ℕ)*x^n*y^2 + y^3*t := by
  induction n with
  | zero => exact ⟨0, by norm_num; ring⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(x+y)*t + ((n+2).choose 2 : ℕ)*x^n, ?_⟩
    rw [show n+1+2 = (n+2)+1 by omega, pow_succ (x+y), ht, Nat.choose_succ_succ (n+2) 1,
      Nat.choose_one_right]
    push_cast
    ring

/-- In a ramified odd-prime cyclotomic factor the residual factor equals
the Fermat power of either summand modulo the entire linear factor. -/
theorem ramified_cofactor_residue {U V d t : ℕ} (lp : 0 < U+V) (dp : d.Prime)
    (od : Odd d) (dg : 3 ≤ d) (dl : d ∣ U+V)
    (fac : U^d+V^d = (U+V)*(d*t)) : U^(d-1) ≡ t [MOD U+V] := by
  let L : ℤ := (U:ℤ) + V
  let x : ℤ := -(U:ℤ)
  have ln : L ≠ 0 := by dsimp [L]; exact_mod_cast lp.ne'
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast dp.ne_zero
  obtain ⟨k, hk⟩ := dp.dvd_choose_self (k:=2) (by decide) (by omega)
  have ck : ((d.choose 2 : ℕ):ℤ) = (d:ℤ)*k := by exact_mod_cast hk
  obtain ⟨w, hw⟩ := dl
  have wl : L=(d:ℤ)*w := by dsimp [L]; exact_mod_cast hw
  have f : (U:ℤ)^d+(V:ℤ)^d = L*((d:ℤ)*t) := by dsimp [L]; exact_mod_cast fac
  have first : x^d = -(U:ℤ)^d := od.neg_pow _
  have ee : Even (d-1) := by obtain ⟨i,hi⟩ := od; exact ⟨i,by omega⟩
  have second : x^(d-1) = (U:ℤ)^(d-1) := ee.neg_pow _
  obtain ⟨z, hz⟩ := binomial_three_terms x L (d-2)
  rw [show d-2+2=d by omega, show d-2+1=d-1 by omega,
    show x+L=(V:ℤ) by dsimp [x,L]; ring, first, second] at hz
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  change L ∣ (t:ℤ) - (U:ℤ)^(d-1)
  refine ⟨(k:ℤ)*x^(d-2) + w*z, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ln dn)
  calc
    (L*(d:ℤ))*((t:ℤ)-(U:ℤ)^(d-1)) =
        ((d.choose 2 : ℕ):ℤ)*x^(d-2)*L^2 + L^3*z := by linear_combination hz - f
    _ = (L*(d:ℤ))*(L*((k:ℤ)*x^(d-2)+w*z)) := by
        rw [ck]
        linear_combination L^2*z*wl

/-- At the ramified prime, both summands satisfy the same Fermat congruence
up to the lesser of the linear precision and the exact order of the
complementary prime power minus one. -/
theorem two_prime_ramified_precision {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      U^(d-1) ≡ q^(r*b) [MOD U+V] ∧ V^(d-1) ≡ q^(r*b) [MOD U+V] ∧
      (∀ k : ℕ, k ≤ r*a-1 → k ≤ padicValNat d (q-1) + padicValNat d (r*b) →
        U^(d-1) ≡ 1 [MOD d^k] ∧ V^(d-1) ≡ 1 [MOD d^k]) ∧
      ((d ∣ r*b ∨ d^2 ∣ q-1) →
        U^(d-1) ≡ 1 [MOD d^2] ∧ V^(d-1) ≡ 1 [MOD d^2]) := by
  obtain ⟨p,q,a,b,pp,qq,pq,ap,bp,cf,lw,qu,qm⟩ :=
    two_prime_odd_layer up vp co dp od dg rg eq card
  rw [Nat.gcd_eq_right dl] at lw qu
  have dd : d ∣ p^(r*a) := lw ▸ dvd_mul_left _ _
  have pd := (Nat.prime_dvd_prime_iff_eq dp pp).mp (dp.dvd_of_dvd_pow dd)
  subst p
  have ra : 3 ≤ r*a := (by simpa using Nat.mul_le_mul_left r ap : r ≤ r*a) |> rg.trans
  have rb : 0 < r*b := Nat.mul_pos (by omega) bp
  have lf : U+V = d^(r*a-1) := by
    apply Nat.eq_of_mul_eq_mul_right dp.pos
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r*a)]
  have fac : U^d+V^d = (U+V)*(d*q^(r*b)) := by
    rw [← qu, mul_comm (U+V), Nat.div_mul_cancel (od.nat_add_dvd_pow_add_pow _ _)]
  have ru := ramified_cofactor_residue (by omega : 0 < U+V) dp od dg dl fac
  have rv : V^(d-1) ≡ q^(r*b) [MOD U+V] := by
    simpa only [add_comm V U] using ramified_cofactor_residue
      (by omega : 0 < V+U) dp od dg (by simpa only [add_comm V U] using dl)
      (by simpa only [add_comm V U, add_comm (V^d) (U^d)] using fac)
  have dq : d ∣ q-1 := (dvd_mul_left d 2).trans qm
  have qg := qq.one_lt
  have dne : ¬ d ∣ q := fun dv => pq ((Nat.prime_dvd_prime_iff_eq dp qq).mp dv)
  let : Fact d.Prime := ⟨dp⟩
  have lte : padicValNat d (q^(r*b)-1) = padicValNat d (q-1) + padicValNat d (r*b) := by
    simpa only [one_pow] using padicValNat.pow_sub_pow od qg dq dne rb.ne'
  have qp : 1 < q^(r*b) := one_lt_pow₀ qg rb.ne'
  have prec (k : ℕ) (kl : k ≤ r*a-1) (kv : k ≤ padicValNat d (q-1) + padicValNat d (r*b)) :
      U^(d-1) ≡ 1 [MOD d^k] ∧ V^(d-1) ≡ 1 [MOD d^k] := by
    have dv : d^k ∣ U+V := lf ▸ pow_dvd_pow d kl
    have ev : d^k ∣ q^(r*b)-1 :=
      (padicValNat_dvd_iff_le (by omega : q^(r*b)-1 ≠ 0)).mpr (lte ▸ kv)
    have mo : q^(r*b) ≡ 1 [MOD d^k] := ((Nat.modEq_iff_dvd' qp.le).mpr ev).symm
    exact ⟨(ru.of_dvd dv).trans mo,(rv.of_dvd dv).trans mo⟩
  refine ⟨q,a,b,qq,pq,ap,bp,cf,lf,qm,ru,rv,prec,?_⟩
  intro hh
  apply prec 2 (by omega)
  have nn : q-1 ≠ 0 := by omega
  have q1 : 1 ≤ padicValNat d (q-1) :=
    (padicValNat_dvd_iff_le nn).mp (by simpa using dq : d^1 ∣ q-1)
  rcases hh with dr | dd2
  · have b1 := (padicValNat_dvd_iff_le rb.ne').mp (by simpa using dr : d^1 ∣ r*b)
    omega
  · have q2 := (padicValNat_dvd_iff_le nn).mp dd2
    omega

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- The exact exponent period of a positive principal unit modulo powers
of an odd prime, with an additional exponent r. -/
theorem principal_unit_exponent_period {d q r : ℕ} (dp : d.Prime) (od : Odd d)
    (qg : 1 < q) (dq : d ∣ q-1) (rp : 0 < r) (N j b : ℕ) :
    q^(r*j) ≡ q^(r*b) [MOD d^N] ↔
      j ≡ b [MOD d^(N - (padicValNat d (q-1) + padicValNat d r))] := by
  let : Fact d.Prime := ⟨dp⟩
  have dn : ¬ d ∣ q := by
    intro h
    have hh := Nat.dvd_sub h dq
    rw [show q-(q-1)=1 by omega] at hh
    exact dp.not_dvd_one hh
  have sorted (a k : ℕ) :
      q^(r*a) ≡ q^(r*(a+k)) [MOD d^N] ↔
        a ≡ a+k [MOD d^(N-(padicValNat d (q-1)+padicValNat d r))] := by
    by_cases kz : k=0
    · subst k
      exact ⟨fun _ => Nat.ModEq.rfl, fun _ => Nat.ModEq.rfl⟩
    have rk : r*k ≠ 0 := mul_ne_zero rp.ne' kz
    have qp : 0 < q^(r*a) := pow_pos (by omega) _
    have qk := one_lt_pow₀ qg rk
    have qpnd : ¬ d ∣ q^(r*a) := fun h => dn (dp.dvd_of_dvd_pow h)
    have diff : q^(r*(a+k))-q^(r*a) = q^(r*a)*(q^(r*k)-1) := by
      rw [Nat.mul_add, pow_add, Nat.mul_sub, mul_one]
    have posdiff : q^(r*k)-1 ≠ 0 := by omega
    have val : padicValNat d (q^(r*k)-1) =
        padicValNat d (q-1)+padicValNat d r+padicValNat d k := by
      have hh := padicValNat.pow_sub_pow od qg dq dn rk
      simpa only [one_pow, padicValNat.mul rp.ne' kz, add_assoc] using hh
    have le : q^(r*a) ≤ q^(r*(a+k)) := Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left r (by omega))
    rw [Nat.modEq_iff_dvd' le,Nat.modEq_iff_dvd' (show a ≤ a+k by omega),
      show a+k-a=k by omega, diff, padicValNat_dvd_iff_le (mul_ne_zero qp.ne' posdiff),
      padicValNat.mul qp.ne' posdiff, padicValNat.eq_zero_of_not_dvd qpnd,
      zero_add, val, padicValNat_dvd_iff_le kz]
    omega
  rcases le_total j b with jb | bj
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le jb
    exact sorted j k
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le bj
    exact ⟨fun h => ((sorted b k).mp h.symm).symm,fun h => ((sorted b k).mpr h.symm).symm⟩

/-- Exactly the same exponent residue class matches either ramified
summand modulo the full linear factor. -/
theorem two_prime_ramified_exponent_period {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧ ∀ j : ℕ,
      let M := d^((r*a-1)-(padicValNat d (q-1)+padicValNat d r))
      (q^(r*j) ≡ U^(d-1) [MOD U+V] ↔ j ≡ b [MOD M]) ∧
      (q^(r*j) ≡ V^(d-1) [MOD U+V] ↔ j ≡ b [MOD M]) := by
  obtain ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,ru,rv,_,_⟩ :=
    two_prime_ramified_precision up vp co dp od dg rg eq card dl
  refine ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,?_⟩
  intro j
  have hh := principal_unit_exponent_period dp od qq.one_lt ((dvd_mul_left d 2).trans qm)
    (by omega : 0 < r) (r*a-1) j b
  rw [← lf] at hh
  exact ⟨⟨fun h => hh.mp (h.trans ru),fun h => (hh.mpr h).trans ru.symm⟩,
    ⟨fun h => hh.mp (h.trans rv),fun h => (hh.mpr h).trans rv.symm⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem positive_power_sum_window {U V d : ℕ} (up : 0 < U) (vp : 0 < V)
    (dg : 2 ≤ d) :
    U^d+V^d < (U+V)^d ∧ (U+V)^d ≤ 2^(d-1)*(U^d+V^d) := by
  refine ⟨?_, add_pow_le (Nat.zero_le U) (Nat.zero_le V) d⟩
  have su : U^(d-1) < (U+V)^(d-1) := Nat.pow_lt_pow_left (by omega) (by omega)
  have sv : V^(d-1) < (U+V)^(d-1) := Nat.pow_lt_pow_left (by omega) (by omega)
  have step (x : ℕ) : x^d = x^(d-1)*x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [step U,step V,step (U+V),mul_add]
  exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right su up) (Nat.mul_lt_mul_of_pos_right sv vp)

/-- Within a multiplicative height window of width W, a congruence class
in the exponent selects at most one term when its growth factor reaches W. -/
theorem exponent_unique_in_height_window {q r T M W Z j b : ℕ} (qp : 0 < q)
    (room : W ≤ q^(r*M)) (jb : j ≡ b [MOD M])
    (jw : T*q^(r*j) < Z ∧ Z ≤ W*(T*q^(r*j)))
    (bw : T*q^(r*b) < Z ∧ Z ≤ W*(T*q^(r*b))) : j=b := by
  have apart {i k : ℕ} (lt : i < k) (hm : i ≡ k [MOD M])
      (ih : Z ≤ W*(T*q^(r*i))) (kh : T*q^(r*k) < Z) : False := by
    have step := hm.add_le_of_lt lt
    have h : W*(T*q^(r*i)) ≤ T*q^(r*k) := calc
      _ ≤ q^(r*M)*(T*q^(r*i)) := Nat.mul_le_mul_right _ room
      _ = T*q^(r*(i+M)) := by rw [Nat.mul_add, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right qp (Nat.mul_le_mul_left r step))
    exact (not_lt_of_ge (ih.trans h)) kh
  rcases lt_trichotomy j b with h | h | h
  · exact (apart h jb jw.2 bw.1).elim
  · exact h
  · exact (apart h jb.symm bw.2 jw.1).elim

/-- The real convexity window and the full ramified congruence recover
the integer exponent whenever q^(rM) reaches 2^(d-1). This includes
every case r ≥ d-1, even when q is 1 modulo high powers of d. -/
theorem two_prime_ramified_window_recovery {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      let M := d^((r*a-1)-(padicValNat d (q-1)+padicValNat d r))
      let Z := (U+V)^d
      let W := 2^(d-1)
      let A := fun j : ℕ => d^(r*a)*q^(r*j)
      let window := fun j : ℕ => A j < Z ∧ Z ≤ W*A j
      window b ∧ (W ≤ q^(r*M) → ∀ j : ℕ, window j →
        (q^(r*j) ≡ U^(d-1) [MOD U+V] ↔ j=b) ∧
        (q^(r*j) ≡ V^(d-1) [MOD U+V] ↔ j=b)) ∧
      (d-1 ≤ r*M → W ≤ q^(r*M)) ∧ (d-1 ≤ r → W ≤ q^(r*M)) := by
  obtain ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,period⟩ :=
    two_prime_ramified_exponent_period up vp co dp od dg rg eq card dl
  let M := d^((r*a-1)-(padicValNat d (q-1)+padicValNat d r))
  have actual : U^d+V^d = d^(r*a)*q^(r*b) := by
    rw [eq,cf,mul_pow,←pow_mul,←pow_mul,mul_comm a r,mul_comm b r]
  have win := positive_power_sum_window up vp (by omega : 2 ≤ d)
  rw [actual] at win
  have suff (h : d-1 ≤ r*M) : 2^(d-1) ≤ q^(r*M) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_le_pow_left qq.two_le _)
  refine ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,win,?_,suff,?_⟩
  · intro room j jw
    have test : j ≡ b [MOD M] ↔ j=b :=
      ⟨fun jb => exponent_unique_in_height_window qq.pos room jb jw win,fun e => e ▸ Nat.ModEq.rfl⟩
    exact ⟨(period j).1.trans test,(period j).2.trans test⟩
  · intro h
    have mp : 0 < M := pow_pos dp.pos _
    exact suff (h.trans (by simpa using Nat.mul_le_mul_left r mp))

end BealLayers.LocalGlobal

namespace BealLayers.ChordSupport

/-- Above the largest prime of the common odd index there is an output prime
whose Fermat difference is divisible by the entire output power of that prime. -/
theorem largest_index_prime_forces_fermat_divisor {z x d C r p : ℕ}
    (xp : 0<x) (xz : x<z) (co : z.Coprime x) (od : Odd d)
    (pp : p.Prime) (pd : p∣d) (largest : ∀ s, s.Prime → s∣d → s≤p)
    (rg : 3≤r) (eq : z^d+x^d=C^r) :
    ∃ q : ℕ, q.Prime ∧ q∣C ∧ 2*p∣q-1 ∧ p<q ∧ ¬q∣d ∧ q^r∣z^(q-1)-x^(q-1) := by
  have zp : 0<z := by omega
  have op := pp.odd_of_ne_two (fun e => od.not_two_dvd_nat (e ▸ pd))
  have pg : 3≤p := by have := pp.two_le; obtain ⟨k,hk⟩:=op; omega
  let u := z^(d/p)
  let v := x^(d/p)
  have hc : u.Coprime v := (co.pow_left _).pow_right _
  have he : u^p+v^p=C^r := by
    simp only [u,v,←pow_mul,Nat.div_mul_cancel pd]
    exact eq
  obtain ⟨q,qq,qc,fresh⟩ := OMA.R_BealConjecture_beal_conjecture_R3.exists_new_prime
    (pow_pos zp _) (pow_pos xp _) hc op pg (by omega) he
  have qsum : q∣C^r := dvd_pow qc (by omega)
  have residue : 2*p∣q-1 := by
    simpa using OMA.R_BealConjecture_beal_conjecture_R3.new_prime_congruence (k:=0) pp op qq hc
      (by simpa only [Nat.zero_add,pow_one,he] using qsum)
      (by simpa only [pow_zero,pow_one] using fresh)
  have qm : 0<q-1 := by have := qq.one_lt; omega
  have pq : p<q := by have := Nat.le_of_dvd qm residue; omega
  have nd : ¬q∣d := fun h => pq.not_ge (largest q qq h)
  refine ⟨q,qq,qc,residue,pq,nd,?_⟩
  have ord := fermat_sum_valuation xz co od qq (eq ▸ qsum)
  rw [if_neg (by omega : q≠2),Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at ord
  have gain := (qq.pow_dvd_iff_le_factorization (show z^d+x^d≠0 by positivity)).mp
    (eq ▸ pow_dvd_pow_of_dvd qc r)
  rw [ord] at gain
  exact (qq.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz qm.ne')).ne').mpr gain

/-- The largest-index prime and its supporting Fermat prime can be chosen together. -/
theorem exists_largest_index_fermat_divisor {z x d C r : ℕ} (xp : 0<x) (xz : x<z)
    (co : z.Coprime x) (od : Odd d) (dg : 3≤d) (rg : 3≤r) (eq : z^d+x^d=C^r) :
    ∃ p q : ℕ, p.Prime ∧ p∣d ∧ (∀ s, s.Prime → s∣d → s≤p) ∧
      q.Prime ∧ q∣C ∧ 2*p∣q-1 ∧ p<q ∧ ¬q∣d ∧ q^r∣z^(q-1)-x^(q-1) := by
  obtain ⟨s,ss,sd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have nonempty : d.primeFactors.Nonempty := ⟨s,ss.mem_primeFactors sd od.pos.ne'⟩
  let p := d.primeFactors.max' nonempty
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp (d.primeFactors.max'_mem nonempty)
  have largest (t : ℕ) (tp : t.Prime) (td : t∣d) : t≤p :=
    d.primeFactors.le_max' t (tp.mem_primeFactors td od.pos.ne')
  obtain ⟨q,hq⟩ := largest_index_prime_forces_fermat_divisor xp xz co od pp pd largest rg eq
  exact ⟨p,q,pp,pd,largest,hq⟩

end BealLayers.ChordSupport

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro s k
  constructor
  · intro root
    refine ⟨?_,?_⟩
    · rintro rfl
      by_contra! hk
      obtain ⟨a,ha⟩ := root
      simp [Nat.le_zero.mp hk] at ha
    · intro z x d plus xz co od eq
      cases plus
      · have ds : s=z^d-x^d := by simpa using eq
        rw [ds] at root ⊢
        simpa using (BealLayers.ChordSupport.odd_chord_integer_root_iff xz co od).mp root
      · have ds : s=z^d+x^d := by simpa using eq
        rw [ds] at root ⊢
        simpa using (BealLayers.ChordSupport.odd_sum_integer_root_iff xz co od).mp root
  · rintro ⟨zero,marks⟩
    by_cases sz : s=0
    · subst s
      exact ⟨0,(zero_pow (zero rfl).ne').symm⟩
    · have xz : 1<s+1 := by omega
      have ds : (s+1)^1-(1:ℕ)^1=s := by simp
      have marks' := marks (s+1) 1 1 false xz (by simp) (by decide) (by simp)
      apply ds ▸ (BealLayers.ChordSupport.odd_chord_integer_root_iff (r:=k) (d:=1) xz (by simp) (by decide)).mpr
      simpa only [ds, Bool.false_eq_true, false_and, if_false] using marks'
