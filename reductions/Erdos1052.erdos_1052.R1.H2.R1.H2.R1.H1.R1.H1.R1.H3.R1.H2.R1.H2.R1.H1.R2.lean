import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Sqrt

/-! The full-order cyclotomic factor in the three-repeater branch with 137089.

Write a = 64t. For every nonunit divisor d of t, V = Φ_(128d)(2) is squarefree.
Each prime r dividing V occurs just once in n, has order 128d for the base 2,
and is 1 modulo 768d. The factor exceeds 2^(63 φ(d)). In particular at least
one such prime exceeds 768d times the square of the integer fourth root of d.

At d = t put s = floor(φ(t)^(1/4)). If all primes of V are at most 2^(9s),
then there are more than 7s³ of them. At most s³ of their odd half-shifts
(r+1)/2 are supported on the three repeated primes: all three exponents
are less than s. Every other half-shift uses a distinct simple prime of n
outside the binary shift. The two outstanding estimates bound the largest
full-order prime and the number of these exterior primes, respectively.

The LTE calculation at 67280421310721 is adapted from merged reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R2.
The argument for coprimality with the index adapts OddSourceLayers.index_coprime_source
to even indices with an odd shift. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R2

open Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 facts prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
  (prime_67280421310721 repeated_of_seed_mod_three)

lemma base_val : padicValNat 67280421310721 (2^64+1) = 1 := by
  let : Fact (Nat.Prime 67280421310721) := ⟨prime_67280421310721⟩
  rw [show (2:ℕ)^64+1 = 67280421310721*274177 by norm_num,padicValNat.mul (by decide) (by decide),
    padicValNat.self (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬67280421310721 ∣ 274177)]

lemma binary_val {a : ℕ} (ha : a%128=64) :
    padicValNat 67280421310721 (2^a+1) = 1 + padicValNat 67280421310721 (a/64) := by
  let : Fact (Nat.Prime 67280421310721) := ⟨prime_67280421310721⟩
  have he : Odd (a/64) := ⟨a/128,by omega⟩
  have hv := padicValNat.pow_add_pow (p:=67280421310721) (x:=2^64) (y:=1) (by decide) (by decide) (by decide) he
  rw [one_pow,←pow_mul,show 64*(a/64)=a by omega,base_val] at hv
  exact hv

/-- Removing exactly two copies of a prime which is 2 modulo 3 leaves another
prime of this residue class in an integer which is itself 2 modulo 3. -/
lemma other_prime_of_valuation_two {M q : ℕ} (prime : q.Prime) (qmod : q%3=2)
    (Mmod : M%3=2) (val : M.factorization q=2) :
    ∃ r : ℕ, r.Prime ∧ r∣M ∧ r%3=2 ∧ r≠q := by
  have M0 : M≠0 := by intro eq; simp [eq] at Mmod
  obtain ⟨d,eq⟩ := (prime.pow_dvd_iff_le_factorization (k:=2) M0).mpr val.ge
  have no : ¬ q∣d := by
    intro yes
    have cube : q^3∣M := by rw [eq,pow_succ q 2]; exact Nat.mul_dvd_mul_left _ yes
    have high := (prime.pow_dvd_iff_le_factorization M0).mp cube
    omega
  have sq : q^2%3=1 := by rw [Nat.pow_mod q 2 3,qmod]
  rw [eq,Nat.mul_mod,sq,one_mul,Nat.mod_mod] at Mmod
  obtain ⟨r,rp,rd,rm⟩ := exists_prime_mod3 d Mmod
  exact ⟨r,rp,eq ▸ rd.trans (dvd_mul_left _ _),rm,fun h => no (h ▸ rd)⟩

lemma missing_prime_of_prime_layer {x q : ℕ} (prime : q.Prime) (odd : Odd q)
    (qmod : q%3=2) (xmod : x%3=1) (val : padicValNat q (x+1)=1) :
    ∃ r : ℕ, r.Prime ∧ r∣x^q+1 ∧ r%3=2 ∧ r≠q := by
  have : Fact q.Prime := ⟨prime⟩
  have hit := dvd_of_one_le_padicValNat val.ge
  have cop : ¬q∣x := fun h => prime.not_dvd_one ((Nat.dvd_add_right h).mp hit)
  have v := padicValNat.pow_add_pow (p:=q) (x:=x) (y:=1) odd hit cop odd
  rw [one_pow,val,padicValNat.self prime.one_lt] at v
  have mod3 : (x^q+1)%3=2 := by
    rw [Nat.add_mod,Nat.pow_mod x q 3,xmod,one_pow]
    decide
  exact other_prime_of_valuation_two prime qmod mod3 ((Nat.factorization_def _ prime).trans v)

lemma odd_layer_dvd {x q t : ℕ} (odd : Odd t) (qt : q∣t) : x^q+1∣x^t+1 := by
  obtain ⟨u,eu⟩ := qt
  have ou := Odd.of_dvd_nat odd (eu ▸ dvd_mul_left u q)
  rw [eu,pow_mul]
  simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow (x^q) 1

lemma disjoint_odd_layer {x q t : ℕ} (prime : q.Prime) (qo : Odd q)
    (qmod : q%3=2) (xmod : x%3=1) (val : padicValNat q (x+1)=1) (odd : Odd t)
    (unique : ∀ r : ℕ, r.Prime → r∣x^t+1 → r%3=2 → r=q) : ¬q∣t := by
  intro qt
  obtain ⟨r,rp,rd,rm,ne⟩ := missing_prime_of_prime_layer prime qo qmod xmod val
  exact ne (unique r rp (rd.trans (odd_layer_dvd odd qt)) rm)

lemma dyadic_quotient {a : ℕ} (ha : a%128=64) : Odd (a/64) ∧ 64*(a/64)=a :=
  ⟨⟨a/128,by omega⟩,by omega⟩

/-- If 67280421310721 divided the odd cofactor, the smaller seed at index 64Q would have
exactly two copies of 67280421310721, hence would force a second repeated prime 2 mod 3. -/
lemma no_shared_Q {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hz : ∀ r∈S, 128 ≤ r)
    (ha : padicValNat 2 n%128=64) (five : 5∣n)
    (onlyQ : ∀ r∈S, r%3=2 → r=67280421310721) : ¬ 67280421310721∣padicValNat 2 n/64 := by
  obtain ⟨odd,scale⟩ := dyadic_quotient ha
  apply disjoint_odd_layer (x:=(2:ℕ)^64) prime_67280421310721 (by decide) (by decide)
    (by decide) base_val odd
  intro r rp rd rm
  rw [←pow_mul,scale] at rd
  exact onlyQ r (repeated_of_seed_mod_three hn hs hz ha five rp rd rm) rm

/-- The four possible primes p have v₂(p−1) at most three. An eighth power
cannot be minus one modulo such a prime. -/
lemma eighth_power_excluded {p x e : ℕ} (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769)
    (eight : 8∣e) : ¬p∣x^e+1 := by
  have different : (1:ZMod p)≠-1 := by rcases pc with rfl|rfl|rfl|rfl <;> decide
  have hp : p.Prime := by rcases pc with rfl|rfl|rfl|rfl <;> norm_num
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,odd,div⟩ : ∃ k : ℕ, Odd k ∧ p-1 ∣ 8*k := by
    rcases pc with rfl|rfl|rfl|rfl
    · exact ⟨1665,by decide,by decide⟩
    · exact ⟨1695,by decide,by decide⟩
    · exact ⟨927,by decide,by decide⟩
    · exact ⟨471,by decide,by decide⟩
  intro hit
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hit
  have neg : (x:ZMod p)^e = -1 := by linear_combination hit
  by_cases ez : e=0
  · rw [ez,pow_zero] at neg
    exact different neg
  have nz : (x:ZMod p)≠0 := by
    intro h
    rw [h,zero_pow ez] at neg
    exact (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0)) neg.symm
  obtain ⟨j,ej⟩ := div
  have period : (x:ZMod p)^(8*k)=1 := by
    rw [ej,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  obtain ⟨s,es⟩ := eight
  have ee : e*k=(8*k)*s := by rw [es]; ac_rfl
  apply different
  calc
    (1:ZMod p) = ((x:ZMod p)^(8*k))^s := by rw [period,one_pow]
    _ = ((x:ZMod p)^e)^k := by rw [←pow_mul,←pow_mul,ee]
    _ = -1 := by rw [neg,odd.neg_one_pow]

lemma odd_seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0<padicValNat 2 n) :
    (2^padicValNat 2 n+1) ∣ n := by
  have h2 := dvd_of_one_le_padicValNat ha
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have div := Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) mem
  rw [prod_eq_two_mul hn,Nat.factorization_def n Nat.prime_two,add_comm] at div
  have even : 2∣2^padicValNat 2 n := dvd_pow_self _ ha.ne'
  have cop : Nat.Coprime 2 (2^padicValNat 2 n+1) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by clear * - even; omega)
  exact cop.symm.dvd_of_dvd_mul_left div

lemma cofactor137089_no_binary {a : ℕ} (div : 64∣a) : ¬137089∣2^a+1 := by
  intro h
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h
  have neg : (2:ZMod 137089)^a = -1 := by linear_combination h
  obtain ⟨k,hk⟩ := div
  have exp : a*1071 = 68544*k := by omega
  have period : (2:ZMod 137089)^68544=1 := by reduce_mod_char
  have falseEq : (-1:ZMod 137089)^1071=1 := by rw [←neg,←pow_mul,exp,pow_mul,period,one_pow]
  rw [(by decide : Odd 1071).neg_one_pow] at falseEq
  exact (by decide : (-1:ZMod 137089)≠1) falseEq

theorem squarefree_binary {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hz : ∀ r∈S, 128≤r)
    (ha : padicValNat 2 n%128=64) (five : 5∣n) (shape : S={p,137089,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769) :
    Squarefree (2^padicValNat 2 n+1) := by
  have pos : 0<padicValNat 2 n := by clear * - ha; omega
  have oddSeed : Odd (2^padicValNat 2 n+1) := by
    have h : 2∣2^padicValNat 2 n := dvd_pow_self _ pos.ne'
    rw [Nat.odd_iff]
    clear * - h
    omega
  have onlyQ (r : ℕ) (hr : r∈S) (res : r%3=2) : r=67280421310721 := by
    have pd : p%3=1 := by rcases pc with rfl|rfl|rfl|rfl <;> decide
    rw [shape] at hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|h
    · exact False.elim ((by decide : (1:ℕ)≠2) (pd.symm.trans res))
    · exact False.elim ((by decide : (1:ℕ)≠2) ((by decide : 1=137089%3).trans res))
    · exact h
  have noQ := no_shared_Q hn hs hz ha five onlyQ
  have valQ := binary_val ha
  rw [padicValNat.eq_zero_of_not_dvd noQ,add_zero] at valQ
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r prime square
  rw [←pow_two] at square
  have d := (dvd_pow_self r (by decide : 2≠0)).trans square
  have r2 : r≠2 := by rintro rfl; exact oddSeed.not_two_dvd_nat d
  have mem := (hs r).mpr ⟨prime,r2,square.trans (odd_seed_dvd hn pos)⟩
  have high := (prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp square
  rw [Nat.factorization_def _ prime] at high
  rw [shape] at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact eighth_power_excluded pc (by clear * - ha; omega) d
  · exact cofactor137089_no_binary (by clear * - ha; omega) d
  · exact (by decide : ¬(2:ℕ)≤1) (high.trans valQ.le)

/-- The odd-prime argument in the merged `OddSourceLayers.index_coprime_source`
also applies for an even index whenever the entire shift is odd. -/
lemma index_coprime_odd_shift {x a : ℕ} (odd : Odd (x^a+1)) (sq : Squarefree (x^a+1)) :
    a.Coprime (x^a+1) := by
  by_contra notCop
  obtain ⟨r,prime,ra,rs⟩ := Nat.Prime.not_coprime_iff_dvd.mp notCop
  have : Fact r.Prime := ⟨prime⟩
  have ro := prime.odd_of_ne_two (fun eq => odd.not_two_dvd_nat (eq ▸ rs))
  obtain ⟨d,ed⟩ := ra
  let y := x^d
  have exp : x^a=y^r := by rw [ed,Nat.mul_comm,pow_mul]
  rw [exp] at rs sq
  have cast := (ZMod.natCast_eq_zero_iff (y^r+1) r).mpr rs
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,ZMod.pow_card] at cast
  have ry : r∣y+1 := (ZMod.natCast_eq_zero_iff (y+1) r).mp (by simpa using cast)
  have nz : ¬r∣y := fun h => prime.not_dvd_one ((Nat.dvd_add_right h).mp ry)
  have val := padicValNat.pow_add_pow (x:=y) (y:=1) ro ry nz ro
  rw [one_pow,padicValNat.self prime.one_lt] at val
  have low := one_le_padicValNat_of_dvd (Nat.succ_ne_zero y) ry
  have high : 2≤padicValNat r (y^r+1) := by rw [val]; exact Nat.succ_le_succ low
  have div := (padicValNat_dvd_iff_le (Nat.succ_ne_zero (y^r))).mpr high
  exact (Nat.squarefree_iff_prime_squarefree.mp sq r prime) (by simpa [pow_two] using div)

theorem coprime_binary {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hz : ∀ r∈S, 128≤r)
    (ha : padicValNat 2 n%128=64) (five : 5∣n) (shape : S={p,137089,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769) :
    (padicValNat 2 n).Coprime (2^padicValNat 2 n+1) := by
  refine index_coprime_odd_shift ?_ (squarefree_binary hn hs hz ha five shape pc)
  have pos : 0<padicValNat 2 n := by clear * - ha; omega
  have two : 2∣2^padicValNat 2 n := dvd_pow_self _ pos.ne'
  rw [Nat.odd_iff]
  clear * - two
  omega

lemma half_index_eval_dvd {k : ℕ} (pos : 0<k) :
    (cyclotomic (2*k) ℤ).eval 2 ∣ (2:ℤ)^k+1 := by
  have proper : k∈(2*k).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have ev := eval_dvd (x:=(2:ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,two_mul,pow_add] at ev
  rw [show (2:ℤ)^k*2^k-1=(2^k-1)*(2^k+1) by ring] at ev
  rw [←two_mul k] at ev
  exact (mul_dvd_mul_iff_left (sub_ne_zero.mpr (one_lt_pow₀ (by decide : 1<(2:ℤ)) pos.ne').ne')).mp ev

lemma twice_order_dvd {r d : ℕ} (rp : r.Prime) (r2 : r≠2)
    (order : orderOf (2:ZMod r)=128*d) : 256*d∣r-1 := by
  have : Fact r.Prime := ⟨rp⟩
  have twoNZ : (2:ZMod r)≠0 := by
    change ((2:ℕ):ZMod r)≠0
    exact fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have first := ZMod.orderOf_dvd_card_sub_one twoNZ
  rw [order] at first
  have eight := (dvd_mul_of_dvd_left (by decide : 8∣128) d).trans first
  have pos := rp.two_le
  have mod8 : r%8=1 := by clear * - eight pos; omega
  obtain ⟨u,us⟩ := (isSquare_iff_exists_sq _).mp ((ZMod.exists_sq_eq_two_iff r2).mpr (Or.inl mod8))
  have un : u≠0 := by rintro rfl; simpa using twoNZ (by simpa using us)
  have half : 2*((r-1)/2)=r-1 := by clear * - eight; omega
  have hp : (2:ZMod r)^((r-1)/2)=1 := by rw [us,←pow_mul,half,ZMod.pow_card_sub_one_eq_one un]
  obtain ⟨j,ej⟩ := order ▸ orderOf_dvd_of_pow_eq_one hp
  exact ⟨j,by rw [←half,ej]; ring⟩

lemma not_fermat_base {r d : ℕ} (order : orderOf (2:ZMod r)=128*d) (big : 1<d)
    (root : r∣2^64+1) : False := by
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at root
  have h : (2:ZMod r)^64 = -1 := by linear_combination root
  have whole : (2:ZMod r)^128=1 := by rw [show (128:ℕ)=64+64 by decide,pow_add,h]; norm_num
  have dvd := orderOf_dvd_of_pow_eq_one whole
  rw [order] at dvd
  have le := Nat.le_of_dvd (by decide : 0<128) dvd
  omega

lemma primitive_residue_three {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t, t∈S ↔ t.Prime ∧ t≠2 ∧ t^2∣n) (hz : ∀ t∈S, 128≤t)
    (ha : padicValNat 2 n%128=64) (five : 5∣n) (rp : r.Prime)
    (hit : r∣2^padicValNat 2 n+1) (once : n.factorization r=1) (wide : 256∣r-1) :
    r%3=1 := by
  have notTwo : r%3≠2 := by
    intro mod3
    have mem := repeated_of_seed_mod_three hn hs hz ha five rp hit mod3
    have hi := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs r).mp mem).2.2
    clear * - hi once
    omega
  have notZero : r%3≠0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero z)
    rw [←eq] at wide
    exact (by decide : ¬256∣(3:ℕ)-1) wide
  omega

theorem rebase_double {m : ℕ} (even : 2∣m) (j : ℕ) (x : ℤ) :
    (cyclotomic (m*2^j) ℤ).eval x = (cyclotomic m ℤ).eval (x^(2^j)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have dv := even.trans (dvd_mul_right m (2^j))
    rw [pow_succ 2 j,←mul_assoc,←cyclotomic_expand_eq_cyclotomic Nat.prime_two dv ℤ,
      expand_eval,ih,←pow_mul,Nat.mul_comm 2 (2^j)]

theorem layer_lower {d : ℕ} (odd : Odd d) :
    2^(63*d.totient) < ((cyclotomic (128*d) ℤ).eval 2).natAbs := by
  have pos := odd.pos
  have idx : 128*d=(2*d)*2^6 := by ring
  rw [idx,rebase_double (dvd_mul_right 2 d),pow_mul]
  have h := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (by omega : 1<2*d)
    (by decide : (2:ℕ)^64≠1)
  rw [Nat.totient_two_mul_of_odd odd] at h
  push_cast at h
  exact (Nat.pow_le_pow_left (by decide : (2:ℕ)^63 ≤ 2^64-1) d.totient).trans_lt h

/-- The loss in the Euler product is small for a number with no small prime factor. -/
theorem rough_totient (d : ℕ) (rough : ∀ q, q.Prime → q∣d → 41≤q) :
    d^3 ≤ d.totient^4 := by
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p n prime ih =>
    have hi := rough p prime (dvd_mul_right p n)
    have prev := ih (fun q qp qn => rough q qp (qn.trans (dvd_mul_left n p)))
    have pp : p^3 ≤ (p-1)^4 := by
      calc
        _ ≤ (2*(p-1))^3 := Nat.pow_le_pow_left (by omega) _
        _ = (p-1)^3*8 := by ring
        _ ≤ (p-1)^3*(p-1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have tp := Nat.totient_super_multiplicative p n
    rw [Nat.totient_prime prime] at tp
    rw [mul_pow]
    exact (Nat.mul_le_mul pp prev).trans (by simpa only [mul_pow] using Nat.pow_le_pow_left tp 4)

theorem layer_dvd_seed {a d : ℕ} (ha : a%128=64) (dt : d∣a/64) (dp : 0<d) :
    ((cyclotomic (128*d) ℤ).eval 2).natAbs ∣ 2^a+1 := by
  obtain ⟨odd,scale⟩ := dyadic_quotient ha
  have localDiv := half_index_eval_dvd (k:=64*d) (by positivity)
  rw [show 2*(64*d)=128*d by ring] at localDiv
  have ci : (((2:ℕ)^(64*d)+1 : ℕ) : ℤ) = (2:ℤ)^(64*d)+1 := by push_cast; rfl
  rw [←ci] at localDiv
  have part := Int.natAbs_dvd_natAbs.mpr localDiv
  rw [Int.natAbs_natCast] at part
  have full := odd_layer_dvd (x:=(2:ℕ)^64) odd dt
  rw [←pow_mul,←pow_mul,scale] at full
  exact part.trans full

theorem order_of_layer_factor {a d r : ℕ} (ha : a%128=64) (cop : a.Coprime (2^a+1))
    (dt : d∣a/64) (dp : 0<d) (rp : r.Prime)
    (dv : r∣((cyclotomic (128*d) ℤ).eval 2).natAbs) : orderOf (2:ZMod r)=128*d := by
  have : Fact r.Prime := ⟨rp⟩
  have seed := dv.trans (layer_dvd_seed ha dt dp)
  have r2 : r≠2 := by
    intro eq
    have two := dvd_pow_self 2 (by clear * - ha; omega : a≠0)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right two).mp (eq ▸ seed))
  have noIndex : ¬r∣128*d := by
    intro h
    rcases rp.dvd_mul.mp h with h128|hd
    · have div := rp.dvd_of_dvd_pow (by simpa using h128 : r∣2^7)
      exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp div)
    · have qa : a/64∣a := ⟨64,by rw [Nat.mul_comm,(dyadic_quotient ha).2]⟩
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,rp,(hd.trans dt).trans qa,seed⟩) cop
  have : NeZero ((128*d:ℕ):ZMod r) := ⟨fun h => noIndex ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have iv := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr dv)
  have root : IsRoot (cyclotomic (128*d) (ZMod r)) (2:ZMod r) := by
    have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod r)) (cyclotomic (128*d) ℤ) 2
    rw [Polynomial.map_cyclotomic_int] at lift
    simpa [IsRoot.def] using lift.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr iv)
  exact (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm

theorem layer_inventory {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hz : ∀ r∈S, 128≤r)
    (ha : padicValNat 2 n%128=64) (five : 5∣n) (shape : S={p,137089,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769) {d : ℕ} (dt : d∣padicValNat 2 n/64)
    (big : 1<d) (rough : ∀ q : ℕ, q.Prime → q∣d → 41≤q) :
    let V := ((cyclotomic (128*d) ℤ).eval 2).natAbs
    Squarefree V ∧ 2^(63*d.totient) < V ∧ ∀ r∈V.primeFactors, r.Prime ∧
      r∣2^padicValNat 2 n+1 ∧ r∣n ∧ n.factorization r=1 ∧ orderOf (2:ZMod r)=128*d ∧
      768*d∣r-1 := by
  have pos : 0<padicValNat 2 n := by clear * - ha; omega
  have dp : 0<d := by omega
  have seed := layer_dvd_seed ha dt dp
  have sq := squarefree_binary hn hs hz ha five shape pc
  have cop := coprime_binary hn hs hz ha five shape pc
  refine ⟨sq.squarefree_of_dvd seed,layer_lower (Odd.of_dvd_nat (dyadic_quotient ha).1 dt),?_⟩
  intro r hr
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hr
  have order := order_of_layer_factor ha cop dt dp prime dv
  have hit := dv.trans seed
  have rn := hit.trans (odd_seed_dvd hn pos)
  have r2 : r≠2 := by
    intro eq
    have two := dvd_pow_self 2 pos.ne'
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right two).mp (eq ▸ hit))
  have notS : r∉S := by
    rw [shape]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact eighth_power_excluded pc (by clear * - ha; omega) hit
    · exact cofactor137089_no_binary (by clear * - ha; omega) hit
    · exact not_fermat_base order big (by decide)
  have epos := prime.factorization_pos_of_dvd hn.2.ne' rn
  have small : ¬2≤n.factorization r := fun h =>
    notS ((hs r).mpr ⟨prime,r2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  have once : n.factorization r=1 := by clear * - small epos; omega
  have w := twice_order_dvd prime r2 order
  have c := primitive_residue_three hn hs hz ha five prime hit once ((dvd_mul_right 256 d).trans w)
  have no3 : ¬3∣d := fun h => (by decide : ¬41≤3) (rough 3 Nat.prime_three h)
  have rel := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => (Nat.prime_three.dvd_mul.mp h).elim (by decide : ¬3∣256) no3)
  have total := rel.mul_dvd_of_dvd_of_dvd (by clear * - c; omega : 3∣r-1) w
  rw [←mul_assoc,show (3:ℕ)*256=768 by decide] at total
  exact ⟨prime,hit,rn,once,order,total⟩

lemma fourth_root_window (d : ℕ) :
    let s := d.sqrt.sqrt
    s^4≤d ∧ d<(s+1)^4 := by
  let s := d.sqrt.sqrt
  have low := (Nat.pow_le_pow_left (Nat.sqrt_le' d.sqrt) 2).trans (Nat.sqrt_le' d)
  have up := (Nat.lt_succ_sqrt' d).trans_le (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' d.sqrt) 2)
  simpa only [←pow_mul] using And.intro low up

lemma exponent_floor {d s : ℕ} (low : s^4≤d) (rough : ∀ q, q.Prime → q∣d → 41≤q) :
    s^3≤d.totient := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  calc
    (s^3)^4 = (s^4)^3 := by ring
    _ ≤ d^3 := Nat.pow_le_pow_left low 3
    _ ≤ d.totient^4 := rough_totient d rough

lemma volume_dichotomy {V f s : ℕ} (sq : Squarefree V) (mass : 2^(63*f)<V) (low : s^3≤f) :
    s^2<V.primeFactors.card ∨ ∃ r∈V.primeFactors, 2^(63*s)<r := by
  by_cases many : s^2<V.primeFactors.card
  · exact Or.inl many
  right
  by_contra! cap
  have small : V≤2^(63*f) := by
    calc
      V = ∏ r∈V.primeFactors, r := (Nat.prod_primeFactors_of_squarefree sq).symm
      _ ≤ ∏ _r∈V.primeFactors, (2:ℕ)^(63*s) := Finset.prod_le_prod' fun r hr => cap r hr
      _ = ((2:ℕ)^(63*s))^V.primeFactors.card := by simp
      _ ≤ ((2:ℕ)^(63*s))^(s^2) := Nat.pow_le_pow_right (by positivity) (Nat.le_of_not_gt many)
      _ = 2^(63*s^3) := by rw [←pow_mul]; congr 1; ring
      _ ≤ 2^(63*f) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 63 low)
  exact (Nat.not_le_of_lt mass) small

lemma progression_count {T : Finset ℕ} {h m : ℕ} (hp : 0<h)
    (prog : ∀ r ∈ T, 1 < r ∧ h ∣ r-1) (cap : ∀ r ∈ T, r ≤ h*m) : T.card ≤ m := by
  let f (r : ℕ) := (r-1)/h
  have into : Set.MapsTo f T (Finset.range m) := by
    intro r hr
    have bound := cap r hr
    have pos := (prog r hr).1
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm]
    omega
  have inj : (T : Set ℕ).InjOn f := by
    intro r hr u hu eq
    have re := Nat.div_mul_cancel (prog r hr).2
    have ue := Nat.div_mul_cancel (prog u hu).2
    change f r*h=r-1 at re
    change f u*h=u-1 at ue
    rw [eq,ue] at re
    have rp := (prog r hr).1
    have up := (prog u hu).1
    omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f into inj

lemma aperture_cap {s d : ℕ} (sp : 0<s) (du : d<(s+1)^4) :
    768*d*s^2 ≤ 2^(63*s) := by
  have sl : s+1≤2^s := Nat.lt_pow_self (by decide : 1<(2:ℕ))
  have b : 768 ≤ (2:ℕ)^(10*s) := (by decide : 768≤(2:ℕ)^10).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have dBound := du.le.trans (Nat.pow_le_pow_left sl 4)
  have sBound := Nat.pow_le_pow_left (show s≤2^s by omega) 2
  have h := Nat.mul_le_mul (Nat.mul_le_mul b dBound) sBound
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem large_primitive_prime {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hz : ∀ r∈S, 128≤r)
    (ha : padicValNat 2 n%128=64) (five : 5∣n) (shape : S={p,137089,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769) {d : ℕ} (dt : d∣padicValNat 2 n/64)
    (big : 1<d) (rough : ∀ q : ℕ, q.Prime → q∣d → 41≤q) :
    ∃ r : ℕ, r.Prime ∧ r∣2^padicValNat 2 n+1 ∧ r∣n ∧ n.factorization r=1 ∧
      orderOf (2:ZMod r)=128*d ∧ 768*d∣r-1 ∧ 768*d*d.sqrt.sqrt^2 < r := by
  let V := ((cyclotomic (128*d) ℤ).eval 2).natAbs
  let s := d.sqrt.sqrt
  obtain ⟨sq,mass,roots⟩ := layer_inventory hn hs hz ha five shape pc dt big rough
  have win := fourth_root_window d
  have sp : 0<s := by
    by_contra! zero
    have z : s=0 := by omega
    change s^4≤d ∧ d<(s+1)^4 at win
    rw [z] at win
    simp at win
    omega
  have largest : ∃ r∈V.primeFactors, 768*d*s^2<r := by
    rcases volume_dichotomy sq mass (exponent_floor win.1 rough) with many|⟨r,hr,large⟩
    · by_contra! cap
      have prog (r : ℕ) (hr : r∈V.primeFactors) : 1<r ∧ 768*d∣r-1 :=
        ⟨(roots r hr).1.one_lt,(roots r hr).2.2.2.2.2⟩
      exact (Nat.not_le_of_lt many) (progression_count (by positivity) prog cap)
    · exact ⟨r,hr,(aperture_cap sp win.2).trans_lt large⟩
  obtain ⟨r,hr,large⟩ := largest
  obtain ⟨prime,seed,rn,once,order,modulus⟩ := roots r hr
  exact ⟨r,prime,seed,rn,once,order,modulus,large⟩

lemma three_prime_product {u p b q : ℕ} (hu : u≠0) (pb : p≠b) (pq : p≠q) (bq : b≠q)
    (inside : u.primeFactors ⊆ {p,b,q}) :
    u=p^u.factorization p*b^u.factorization b*q^u.factorization q := by
  have same := Finset.prod_subset (f:=fun z => z^u.factorization z) inside (by
    intro z _ absent
    have hz : u.factorization z=0 := Finsupp.notMem_support_iff.mp absent
    rw [hz,pow_zero])
  calc
    u = ∏ z∈u.primeFactors, z^u.factorization z := Nat.prod_primeFactors_pow_factorization hu
    _ = _ := by simpa [pb,pq,bq,mul_assoc] using same

lemma exponent_under_cap {g u s : ℕ} (base : 512≤g) (hu : 0<u) (cap : u<2^(9*s)) :
    u.factorization g<s := by
  by_contra! hi
  have powLe : 2^(9*s)≤u := by
    calc
      (2:ℕ)^(9*s) = (2^9)^s := pow_mul _ _ _
      _ ≤ g^s := Nat.pow_le_pow_left base s
      _ ≤ g^u.factorization g := Nat.pow_le_pow_right (by omega) hi
      _ ≤ u := Nat.le_of_dvd hu (Nat.ordProj_dvd u g)
  exact (Nat.not_le_of_lt cap) powLe

theorem few_smooth_shifts {T : Finset ℕ} {p b q s : ℕ}
    (pb : p≠b) (pq : p≠q) (bq : b≠q) (pLo : 512≤p) (bLo : 512≤b) (qLo : 512≤q)
    (odd : ∀ r∈T, Odd r) (pos : ∀ r∈T, 1<r) (cap : ∀ r∈T, r≤2^(9*s)) :
    (T.filter (fun r => ((r+1)/2).primeFactors ⊆ {p,b,q})).card ≤ s^3 := by
  classical
  let U := T.filter (fun r => ((r+1)/2).primeFactors ⊆ {p,b,q})
  let box := Finset.range s ×ˢ (Finset.range s ×ˢ Finset.range s)
  let val (v : ℕ × (ℕ × ℕ)) := 2*(p^v.1*b^v.2.1*q^v.2.2)-1
  have cover : U ⊆ box.image val := by
    intro r hr
    obtain ⟨rt,smooth⟩ := Finset.mem_filter.mp hr
    let u := (r+1)/2
    have rp := pos r rt
    have upper := cap r rt
    obtain ⟨k,parity⟩ := odd r rt
    have eq : r+1=2*u := by dsimp [u]; clear * - parity; omega
    have up : 0<u := by clear * - eq rp; omega
    have small : u<2^(9*s) := by clear * - eq rp upper; omega
    have shape := three_prime_product up.ne' pb pq bq smooth
    apply Finset.mem_image.mpr
    refine ⟨(u.factorization p,u.factorization b,u.factorization q),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (exponent_under_cap pLo up small),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (exponent_under_cap bLo up small),
          Finset.mem_range.mpr (exponent_under_cap qLo up small)⟩⟩
    · change 2*(p^u.factorization p*b^u.factorization b*q^u.factorization q)-1=r
      change u=p^u.factorization p*b^u.factorization b*q^u.factorization q at shape
      rw [←shape,←eq,Nat.add_sub_cancel]
  calc
    U.card ≤ (box.image val).card := Finset.card_le_card cover
    _ ≤ box.card := Finset.card_image_le
    _ = s^3 := by simp only [box,Finset.card_product,Finset.card_range]; ring

theorem exterior_children {n : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (h2 : 2∣n)
    (roots : ∀ r∈T, r.Prime ∧ r∣n ∧ n.factorization r=1 ∧ 256∣r-1) :
    (T.filter (fun r => ¬ ((r+1)/2).primeFactors ⊆ S)).card ≤
      ((n.primeFactors.erase 2).filter (fun u => n.factorization u=1 ∧ ¬u∣2^padicValNat 2 n+1 ∧
        (T.filter (fun r => u∣(r+1)/2)).Nonempty)).card := by
  classical
  let B := T.filter (fun r => ¬ ((r+1)/2).primeFactors ⊆ S)
  let E := (n.primeFactors.erase 2).filter (fun u => n.factorization u=1 ∧ ¬u∣2^padicValNat 2 n+1 ∧
    (T.filter (fun r => u∣(r+1)/2)).Nonempty)
  obtain ⟨K,K',P,hP,hK,_,_,bal,memP⟩ := setup7 hn hs h2
  obtain ⟨closed,_,unique,apart,_⟩ := facts hP hK bal
  have inP {r : ℕ} (hr : r∈T) : r∈P := by
    obtain ⟨pr,rn,once,wide⟩ := roots r hr
    have r2 : r≠2 := by rintro rfl; exact (by decide : ¬256∣(2:ℕ)-1) wide
    apply (memP r).mpr
    refine ⟨pr,r2,rn,?_⟩
    intro rs
    have hi := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs r).mp rs).2.2
    omega
  have pick (r : ℕ) (hr : r∈B) : ∃ u∈E, u.Prime ∧ u≠2 ∧ u∉S ∧ u∣r+1 := by
    obtain ⟨rt,notSub⟩ := Finset.mem_filter.mp hr
    obtain ⟨u,um,us⟩ := Finset.not_subset.mp notSub
    obtain ⟨prime,ud,_⟩ := Nat.mem_primeFactors.mp um
    obtain ⟨rp,_,_,wide⟩ := roots r rt
    have pos := rp.two_le
    have u2 : u≠2 := by
      intro eq
      have div := eq ▸ ud
      clear * - pos wide div
      omega
    have div : u∣r+1 := by
      have eq : r+1=((r+1)/2)*2 := by clear * - wide pos; omega
      apply ud.trans
      conv_rhs => rw [eq]
      exact dvd_mul_right _ _
    have rm := inP rt
    have up := closed u prime u2 us r rm div
    have un := ((memP u).mp up).2.2.1
    have ep := prime.factorization_pos_of_dvd hn.2.ne' un
    have small : ¬2≤n.factorization u := fun h =>
      us ((hs u).mpr ⟨prime,u2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    have once : n.factorization u=1 := by clear * - ep small; omega
    have noSeed : ¬u∣2^padicValNat 2 n+1 := fun h => apart u prime u2 us h r rm div
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨u2,Nat.mem_primeFactors.mpr
      ⟨prime,un,hn.2.ne'⟩⟩,once,noSeed,⟨r,Finset.mem_filter.mpr ⟨rt,ud⟩⟩⟩,prime,u2,us,div⟩
  let f (r : ℕ) := if h : r∈B then (pick r h).choose else 0
  have spec {r : ℕ} (h : r∈B) : f r∈E ∧ (f r).Prime ∧ f r≠2 ∧ f r∉S ∧ f r∣r+1 := by
    simpa only [f,dif_pos h] using (pick r h).choose_spec
  change B.card≤E.card
  apply Finset.card_le_card_of_injOn f (fun _ h => (spec h).1)
  intro r hr u hu eq
  obtain ⟨_,pr,ne,ns,rd⟩ := spec hr
  have ud := (spec hu).2.2.2.2
  rw [←eq] at ud
  exact unique _ pr ne ns r (inP (Finset.mem_filter.mp hr).1) u (inP (Finset.mem_filter.mp hu).1) rd ud

theorem many_under_cap {V f s : ℕ} (sq : Squarefree V) (vol : 2^(63*f)<V)
    (small : ∀ r∈V.primeFactors, r≤2^(9*s)) (floor : s^4≤f) : 7*s^3<V.primeFactors.card := by
  by_contra! few
  have upper : V≤2^(63*f) := by
    calc
      V = ∏ r∈V.primeFactors, r := (Nat.prod_primeFactors_of_squarefree sq).symm
      _ ≤ ∏ _r∈V.primeFactors, (2:ℕ)^(9*s) := Finset.prod_le_prod' fun r hr => small r hr
      _ = ((2:ℕ)^(9*s))^V.primeFactors.card := by simp
      _ ≤ ((2:ℕ)^(9*s))^(7*s^3) := Nat.pow_le_pow_right (by positivity) few
      _ = 2^(63*s^4) := by rw [←pow_mul]; congr 1; ring
      _ ≤ 2^(63*f) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 63 floor)
  exact (Nat.not_le_of_lt vol) upper

theorem exterior_alternative {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hz : ∀ r∈S, 128≤r)
    (ha : padicValNat 2 n%128=64) (five : 5∣n) (shape : S={p,137089,67280421310721})
    (pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769) {d : ℕ} (dt : d∣padicValNat 2 n/64)
    (big : 1<d) (rough : ∀ q : ℕ, q.Prime → q∣d → 41≤q) :
    let V := ((cyclotomic (128*d) ℤ).eval 2).natAbs
    let s := d.totient.sqrt.sqrt
    let M := V.primeFactors.filter (fun r => r≤2^(9*s))
    (∃ r∈V.primeFactors, 2^(9*s)<r) ∨ 6*s^3 <
      ((n.primeFactors.erase 2).filter (fun u => n.factorization u=1 ∧ ¬u∣2^padicValNat 2 n+1 ∧
        (M.filter (fun r => u∣(r+1)/2)).Nonempty)).card := by
  classical
  let V := ((cyclotomic (128*d) ℤ).eval 2).natAbs
  let R := V.primeFactors
  let s := d.totient.sqrt.sqrt
  obtain ⟨square,vol,stock⟩ := layer_inventory hn hs hz ha five shape pc dt big rough
  by_cases hit : ∃ r∈R, 2^(9*s)<r
  · exact Or.inl hit
  right
  have cap (r : ℕ) (hr : r∈R) : r≤2^(9*s) := Nat.le_of_not_gt (fun h => hit ⟨r,hr,h⟩)
  have many := many_under_cap square vol cap (fourth_root_window d.totient).1
  have roots (r : ℕ) (hr : r∈R) : r.Prime ∧ r∣n ∧ n.factorization r=1 ∧ 256∣r-1 := by
    obtain ⟨pr,_,rn,once,_,wide⟩ := stock r hr
    exact ⟨pr,rn,once,(dvd_mul_of_dvd_left (by decide : 256∣768) d).trans wide⟩
  have odd (r : ℕ) (hr : r∈R) : Odd r := by
    obtain ⟨pr,_,_,wide⟩ := roots r hr
    exact pr.odd_of_ne_two (fun eq => (by decide : ¬256∣(2:ℕ)-1) (eq ▸ wide))
  have bases : p≠137089 ∧ p≠67280421310721 ∧ 512≤p := by rcases pc with rfl|rfl|rfl|rfl <;> decide
  have smooth := few_smooth_shifts (T:=R) (s:=s) bases.1 bases.2.1
    (by decide : (137089:ℕ)≠67280421310721) bases.2.2 (by decide) (by decide) odd (fun r hr => (roots r hr).1.one_lt) cap
  rw [←shape] at smooth
  have two : 2∣n := dvd_of_one_le_padicValNat (by clear * - ha; omega : 1≤padicValNat 2 n)
  have children := exterior_children hn hs two roots
  have split := Finset.card_filter_add_card_filter_not (s:=R) (fun r => ((r+1)/2).primeFactors ⊆ S)
  change 7*s^3<R.card at many
  have low : 6*s^3<(R.filter (fun r => ¬ ((r+1)/2).primeFactors ⊆ S)).card := by
    clear * - many smooth split
    omega
  have simpM : R.filter (fun r => r≤2^(9*s))=R := Finset.filter_eq_self.mpr cap
  change 6*s^3 < ((n.primeFactors.erase 2).filter (fun u => n.factorization u=1 ∧ ¬u∣2^padicValNat 2 n+1 ∧
    ((R.filter (fun r => r≤2^(9*s))).filter (fun r => u∣(r+1)/2)).Nonempty)).card
  rw [simpM]
  exact low.trans_le children

/-- Exclude a single exceptionally large full-order prime beyond a dyadic threshold. -/
def H1 : Prop :=
  ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ),
    ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let t := a/64
    let e := n.factorization
    let Q : ℕ := 67280421310721
    let V := ((cyclotomic (128*t) ℤ).eval 2).natAbs
    let s := t.totient.sqrt.sqrt
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (e z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    a % 128 = 64 →
    (a.Coprime 39 ∧ ¬ 713 ∣ a) →
    S = {p,137089,Q} →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (Q ^ 8 ∣ n ∧ 8 ∣ e Q) →
    (137089 ^ 8 ∣ n ∧ 8 ∣ e 137089 ∧ Odd (e 274177)) →
    (∀ r : ℕ, r.Prime → r ∣ t → 41 ≤ r) →
    (256 ∣ e Q ∧ e 274177 = 1 ∧ 8192 ∣ e 137089) →
    2624 ≤ a →
    (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) → (16381 ∣ n ∧ ¬16381^2 ∣ n) →
    ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) →
    (Squarefree (2^a+1) ∧ a.Coprime (2^a+1)) →
    (Squarefree V ∧ 2^(63*t.totient)<V ∧ ∀ r∈V.primeFactors,
      e r=1 ∧ orderOf (2:ZMod r)=128*t ∧ 768*t∣r-1) →
    (∃ r : ℕ, r.Prime ∧ r∣2^a+1 ∧ e r=1 ∧ orderOf (2:ZMod r)=128*t ∧
      768*t*t.sqrt.sqrt^2<r) → A<a →
    ∀ r∈V.primeFactors, r≤2^(9*s)

/-- Bound distinct simple primes outside the binary shift that occur in the
half-shifts of the moderate full-order primes. -/
def H2 : Prop :=
  ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ),
    ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let t := a/64
    let e := n.factorization
    let Q : ℕ := 67280421310721
    let V := ((cyclotomic (128*t) ℤ).eval 2).natAbs
    let s := t.totient.sqrt.sqrt
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (e z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    a % 128 = 64 →
    (a.Coprime 39 ∧ ¬ 713 ∣ a) →
    S = {p,137089,Q} →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (Q ^ 8 ∣ n ∧ 8 ∣ e Q) →
    (137089 ^ 8 ∣ n ∧ 8 ∣ e 137089 ∧ Odd (e 274177)) →
    (∀ r : ℕ, r.Prime → r ∣ t → 41 ≤ r) →
    (256 ∣ e Q ∧ e 274177 = 1 ∧ 8192 ∣ e 137089) →
    2624 ≤ a →
    (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) → (16381 ∣ n ∧ ¬16381^2 ∣ n) →
    ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) →
    (Squarefree (2^a+1) ∧ a.Coprime (2^a+1)) →
    (Squarefree V ∧ 2^(63*t.totient)<V ∧ ∀ r∈V.primeFactors,
      e r=1 ∧ orderOf (2:ZMod r)=128*t ∧ 768*t∣r-1) →
    (∃ r : ℕ, r.Prime ∧ r∣2^a+1 ∧ e r=1 ∧ orderOf (2:ZMod r)=128*t ∧
      768*t*t.sqrt.sqrt^2<r) → A<a →
    let M := V.primeFactors.filter (fun r => r≤2^(9*s))
    ((n.primeFactors.erase 2).filter (fun u => e u=1 ∧ ¬u∣2^a+1 ∧
      (M.filter (fun r => u∣(r+1)/2)).Nonempty)).card ≤ 6*s^3

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro first second p pm
  obtain ⟨A,primeBound⟩ := first p pm
  obtain ⟨B,childBound⟩ := second p pm
  refine ⟨max A B,?_⟩
  intro n hn S hs hz upper res small core thick ha co shape mem least q8 c8
    rough powers floor h7927 h8191 h16381 companion
  by_contra! above
  let t := padicValNat 2 n/64
  let V := ((cyclotomic (128*t) ℤ).eval 2).natAbs
  have pc : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using pm
  have wall (z : ℕ) (h : z∈S) := (hz z h).1
  have big : 1<t := by dsimp [t]; clear * - floor; omega
  have seed := And.intro (squarefree_binary hn hs wall ha core.2.1 shape pc)
    (coprime_binary hn hs wall ha core.2.1 shape pc)
  obtain ⟨sq,vol,primes⟩ := layer_inventory hn hs wall ha core.2.1 shape pc (dvd_refl _) big rough
  have factsV : Squarefree V ∧ 2^(63*t.totient)<V ∧ ∀ r∈V.primeFactors,
      n.factorization r=1 ∧ orderOf (2:ZMod r)=128*t ∧ 768*t∣r-1 :=
    ⟨sq,vol,fun r hr => (primes r hr).2.2.2⟩
  obtain ⟨r,rp,hit,_,once,order,_,size⟩ :=
    large_primitive_prime hn hs wall ha core.2.1 shape pc (dvd_refl _) big rough
  have forced : ∃ r : ℕ, r.Prime ∧ r∣2^padicValNat 2 n+1 ∧ n.factorization r=1 ∧
      orderOf (2:ZMod r)=128*t ∧ 768*t*t.sqrt.sqrt^2<r := ⟨r,rp,hit,once,order,size⟩
  have high := primeBound n hn S hs hz upper res small core thick ha co shape mem least q8 c8
    rough powers floor h7927 h8191 h16381 companion seed factsV forced ((le_max_left A B).trans_lt above)
  have low := childBound n hn S hs hz upper res small core thick ha co shape mem least q8 c8
    rough powers floor h7927 h8191 h16381 companion seed factsV forced ((le_max_right A B).trans_lt above)
  rcases exterior_alternative hn hs wall ha core.2.1 shape pc (dvd_refl _) big rough with
    ⟨w,hw,great⟩ | numerous
  · exact (Nat.not_lt_of_ge (high w hw)) great
  · exact (Nat.not_lt_of_ge low) numerous

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R2
