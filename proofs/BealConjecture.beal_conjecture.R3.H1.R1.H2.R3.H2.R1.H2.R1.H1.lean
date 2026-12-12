import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1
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

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1.H1 :=
  fun _ _ _ _ _ _ _ hx xz co pp qp od pq pd hd hr he =>
    BealLayers.ChordSupport.mixed_chord_output_three hx xz co pp qp od pq pd hd hr he
