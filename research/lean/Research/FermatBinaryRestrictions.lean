import Research.FibonacciBinaryException
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity
import Research.PrimePolynomialRange

/-!
# The exceptional prime on the binary row

A unique prime equal to two modulo three in an even-exponent binary row
is inherited from its Fermat factor with unchanged valuation. Comparing
the parity on two nested rows proves it cannot divide the exponent.
The finite layer calculation specializes this restriction to the 27-pair
branch through layer twelve. The two tripling families exhibit the scope
of the isolated binary-row conditions.

For the classical Fermat-number factorizations, see
[Brent on the factors through the eighth layer](https://maths-people.anu.edu.au/~brent/pd/rpb066a.pdf)
and [Brent on the tenth and eleventh layers](https://maths-people.anu.edu.au/~brent/pd/rpb161tr.pdf).
The particular divisibilities and prime certificates used below are all checked in Lean.
-/

namespace FermatBinaryCore

/-- Every prime divisor equal to two modulo three is prescribed. -/
def UniqueNegative (m l : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣m → p%3=2 → p=l

/-- An integer equal to two modulo three has a prime divisor in that class. -/
theorem exists_negative_factor {m : ℕ} (hm : m%3=2) :
    ∃ p, p.Prime ∧ p∣m ∧ p%3=2 := by
  by_contra! none
  have nz : m ≠ 0 := by omega
  have one (p : ℕ) (mem : p ∈ m.primeFactors) : (p : ZMod 3)=1 := by
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp mem
    have hp := none p prime div
    have nonzero : p%3≠0 := fun h => (by omega : ¬3∣m) ((Nat.dvd_of_mod_eq_zero h).trans div)
    rw [←ZMod.natCast_mod p 3,show p%3=1 by omega,Nat.cast_one]
  have prod : (m : ZMod 3) = ∏ p∈m.primeFactors, (p : ZMod 3)^(m.factorization p) := by
    exact_mod_cast (congrArg (Nat.castRingHom (ZMod 3)) (Nat.prod_primeFactors_pow_factorization nz))
  have contradict : (m : ZMod 3)=1 := by
    rw [prod]
    exact Finset.prod_eq_one fun p hp => by rw [one p hp,one_pow]
  rw [←ZMod.natCast_mod m 3,hm] at contradict
  exact (by decide : ((2:ℕ):ZMod 3)≠1) contradict

private theorem even_row_mod_three {e : ℕ} (he : Even e) : (2^e+1)%3=2 := by
  obtain ⟨j,rfl⟩ := he
  have eq : ((2^(j+j)+1 : ℕ) : ZMod 3) = (2 : ℕ) := by
    push_cast
    rw [show j+j=2*j by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
    decide
  exact (ZMod.natCast_eq_natCast_iff' _ 2 3).mp eq

private theorem odd_row_dvd (A : ℕ) {u : ℕ} (odd : Odd u) : A+1 ∣ A^u+1 := by
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow A 1

/-- The canonical inert prime attached to one Fermat layer. -/
noncomputable def layerPrime (s : ℕ) : ℕ :=
  let primes := (Nat.fermatNumber s).primeFactors.filter (fun p => p%3=2)
  if h : primes.Nonempty then primes.min' h else 0

private theorem layer_spec {s : ℕ} (hs : 0<s) :
    (layerPrime s).Prime ∧ layerPrime s∣Nat.fermatNumber s ∧ layerPrime s%3=2 := by
  have even : Even (2^s) := even_two.pow_of_ne_zero hs.ne'
  obtain ⟨p,prime,dvd,negative⟩ := exists_negative_factor (even_row_mod_three even)
  let primes := (Nat.fermatNumber s).primeFactors.filter (fun q => q%3=2)
  have nonempty : primes.Nonempty := ⟨p,Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨prime,dvd,by have := Nat.two_lt_fermatNumber s; omega⟩,negative⟩⟩
  have mem := Finset.min'_mem primes nonempty
  obtain ⟨fac,neg⟩ := Finset.mem_filter.mp mem
  simpa [layerPrime, primes, nonempty] using
    And.intro (Nat.prime_of_mem_primeFactors fac) (And.intro (Nat.dvd_of_mem_primeFactors fac) neg)

private theorem order_fermat {s l : ℕ} (prime : l.Prime) (notTwo : l ≠ 2)
    (div : l∣Nat.fermatNumber s) : orderOf (2 : ZMod l)=2^(s+1) := by
  let : Fact l.Prime := ⟨prime⟩
  let : Fact (2<l) := ⟨lt_of_le_of_ne prime.two_le notTwo.symm⟩
  have neg : (2 : ZMod l)^(2^s) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2^s)+1) l).mpr div
  apply orderOf_eq_prime_pow
  · rw [neg]; exact ZMod.neg_one_ne_one
  · rw [pow_succ,pow_mul,neg,neg_one_sq]

/-- The inert prime on a unique binary row depends only on its dyadic level.
It divides neither the exponent nor its odd part, and its entire row valuation
is already present in the Fermat factor. -/
theorem binary_fermat_core {s u l : ℕ} (hs : 0<s) (hu : Odd u)
    (unique : UniqueNegative (2^(2^s*u)+1) l) :
    l=layerPrime s ∧ l.Prime ∧ l%3=2 ∧ l∣Nat.fermatNumber s ∧
    orderOf (2 : ZMod l)=2^(s+1) ∧ ¬l∣2^s*u ∧
    (2^(2^s*u)+1).factorization l=(Nat.fermatNumber s).factorization l := by
  let A := 2^(2^s)
  have major : UniqueNegative (A^u+1) l := by simpa [A,pow_mul] using unique
  have rowdiv := odd_row_dvd A hu
  obtain ⟨lp,ld,ln⟩ := layer_spec hs
  have identify := unique (layerPrime s) lp (ld.trans (by simpa [A,pow_mul,Nat.fermatNumber] using rowdiv)) ln
  subst l
  let l := layerPrime s
  have prime : l.Prime := lp
  have div : l∣A+1 := ld
  have notTwo : l≠2 := fun h => (Nat.odd_fermatNumber s).not_two_dvd_nat (h ▸ ld)
  have odd := prime.odd_of_ne_two notTwo
  let : Fact l.Prime := ⟨prime⟩
  have notA : ¬ l∣A := fun h => prime.not_dvd_one ((Nat.dvd_add_iff_right h).mpr div)
  have even : Even (2^s) := even_two.pow_of_ne_zero hs.ne'
  have parity {k : ℕ} (hk : Odd k) (d : A^k+1∣A^u+1) : Odd (padicValNat l (A^k+1)) := by
    have em := even.mul_right k
    have md : (A^k+1)%3=2 := by simpa [A,pow_mul] using even_row_mod_three em
    rw [←Nat.factorization_def _ prime]
    exact FermatRowRecipients.unique_negative_odd md ln prime (div.trans (odd_row_dvd A hk))
      (fun p pp pd mod => major p pp (pd.trans d) mod)
  have notU : ¬l∣u := by
    rintro ⟨v,hv⟩
    have ov : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
    have d : A^l+1∣A^u+1 := by rw [hv,pow_mul]; exact odd_row_dvd _ ov
    have p0 := parity (k:=1) (by decide) (by simpa using rowdiv)
    have p1 := parity odd d
    have val := padicValNat.pow_add_pow odd div notA odd
    simp only [one_pow,padicValNat.self prime.one_lt] at val
    simp only [pow_one] at p0
    obtain ⟨i,hi⟩ := p0
    obtain ⟨j,hj⟩ := p1
    omega
  have val := padicValNat.pow_add_pow odd div notA hu
  simp only [one_pow,padicValNat.eq_zero_of_not_dvd notU,add_zero] at val
  refine ⟨rfl,lp,ln,ld,order_fermat prime notTwo ld,?_,?_⟩
  · intro h
    rcases prime.dvd_mul.mp h with h|h
    · exact notTwo ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
    · exact notU h
  · change (2^(2^s*u)+1).factorization l=(Nat.fermatNumber s).factorization l
    rw [Nat.factorization_def _ prime,Nat.factorization_def _ prime]
    simpa only [A,Nat.fermatNumber,pow_mul] using val

/-- At most one possible exception per layer in a bounded range. -/
theorem bounded_layer_support (B : ℕ) :
    ∃ P : Finset ℕ, P.card ≤ B-3 ∧ ∀ (s u l : ℕ), 4 ≤ s → s ≤ B → Odd u →
      UniqueNegative (2^(2^s*u)+1) l → l∈P := by
  refine ⟨(Finset.Icc 4 B).image layerPrime,?_,?_⟩
  · exact (Finset.card_image_le).trans (by rw [Nat.card_Icc]; omega)
  · intro s u l lo hi odd unique
    rw [(binary_fermat_core (by omega : 0<s) odd unique).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨lo,hi⟩)

end FermatBinaryCore

namespace FermatBinaryCore

private theorem prime2 : Nat.Prime 2 := by norm_num1

private theorem prime65537 : Nat.Prime 65537 :=
  PocklingtonBlocks.pk 65537 3 17 [(2,16)]
    ⟨prime2,trivial⟩ (by decide +kernel)

private theorem prime641 : Nat.Prime 641 := by norm_num1

private theorem prime16657 : Nat.Prime 16657 := by norm_num1

private theorem prime166571 : Nat.Prime 166571 :=
  PocklingtonBlocks.pk 166571 2 18 [(16657,1)]
    ⟨prime16657,trivial⟩ (by decide +kernel)

private theorem prime2998279 : Nat.Prime 2998279 :=
  PocklingtonBlocks.pk 2998279 2 22 [(166571,1)]
    ⟨prime166571,trivial⟩ (by decide +kernel)

private theorem prime373 : Nat.Prime 373 := by norm_num1

private theorem prime67280421310721 : Nat.Prime 67280421310721 :=
  PocklingtonBlocks.pk 67280421310721 3 46 [(2998279,1), (373,1)]
    ⟨prime2998279, prime373,trivial⟩ (by decide +kernel)

private theorem prime823 : Nat.Prime 823 := by norm_num1

private theorem prime52673 : Nat.Prime 52673 :=
  PocklingtonBlocks.pk 52673 2 16 [(823,1)]
    ⟨prime823,trivial⟩ (by decide +kernel)

private theorem prime1896229 : Nat.Prime 1896229 :=
  PocklingtonBlocks.pk 1896229 2 21 [(52673,1)]
    ⟨prime52673,trivial⟩ (by decide +kernel)

private theorem prime18533742247 : Nat.Prime 18533742247 :=
  PocklingtonBlocks.pk 18533742247 2 35 [(1896229,1)]
    ⟨prime1896229,trivial⟩ (by decide +kernel)

private theorem prime116503103764643 : Nat.Prime 116503103764643 :=
  PocklingtonBlocks.pk 116503103764643 2 47 [(18533742247,1)]
    ⟨prime18533742247,trivial⟩ (by decide +kernel)

private theorem prime59649589127497217 : Nat.Prime 59649589127497217 :=
  PocklingtonBlocks.pk 59649589127497217 3 56 [(116503103764643,1)]
    ⟨prime116503103764643,trivial⟩ (by decide +kernel)

private theorem prime16747 : Nat.Prime 16747 := by norm_num1

private theorem prime719 : Nat.Prime 719 := by norm_num1

private theorem prime3853149761 : Nat.Prime 3853149761 :=
  PocklingtonBlocks.pk 3853149761 2 32 [(16747,1), (719,1)]
    ⟨prime16747, prime719,trivial⟩ (by decide +kernel)

private theorem prime1238926361552897 : Nat.Prime 1238926361552897 :=
  PocklingtonBlocks.pk 1238926361552897 3 51 [(3853149761,1)]
    ⟨prime3853149761,trivial⟩ (by decide +kernel)

private theorem prime11131 : Nat.Prime 11131 := by norm_num1

private theorem prime45592577 : Nat.Prime 45592577 :=
  PocklingtonBlocks.pk 45592577 3 26 [(11131,1)]
    ⟨prime11131,trivial⟩ (by decide +kernel)


private theorem negative_pair_impossible {N l a b : ℕ} (unique : UniqueNegative N l)
    (ha : a∣N) (hb : b∣N) (ma : a%3=2) (mb : b%3=2) (cop : a.Coprime b) : False := by
  obtain ⟨p,pp,pd,pm⟩ := exists_negative_factor ma
  obtain ⟨q,qp,qd,qm⟩ := exists_negative_factor mb
  have eq := (unique p pp (pd.trans ha) pm).trans (unique q qp (qd.trans hb) qm).symm
  subst q
  exact pp.not_dvd_one (cop ▸ Nat.dvd_gcd pd qd)

/-- Each surviving layer through twelve has a single explicit possible large
exception under the previously established branch residues. -/
theorem bounded_fermat_layers {s l : ℕ} (lo : 4 ≤ s) (hi : s ≤ 12)
    (unique : UniqueNegative (Nat.fermatNumber s) l) (large : 63472 < l)
    (res : l%960 ∈ ({257,449,833} : Finset ℕ)) :
    (s=4 ∧ l=65537) ∨ (s=7 ∧ l=59649589127497217) ∨
      (s=8 ∧ l=1238926361552897) ∨ (s=10 ∧ l=45592577) := by
  interval_cases s
  · have h := unique 65537 prime65537 (by decide +kernel) (by decide)
    subst l
    decide
  · have h := unique 641 prime641 (by decide +kernel) (by decide)
    subst l
    omega
  · have h := unique 67280421310721 prime67280421310721 (by decide +kernel) (by decide)
    subst l
    exact (by decide : ¬(67280421310721%960 ∈ ({257,449,833} : Finset ℕ))) res |>.elim
  · have h := unique 59649589127497217 prime59649589127497217 (by decide +kernel) (by decide)
    subst l
    decide
  · have h := unique 1238926361552897 prime1238926361552897 (by decide +kernel) (by decide)
    subst l
    decide
  · exact (negative_pair_impossible (a:=2424833) (b:=7455602825647884208337395736200454918783366342657) unique
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)).elim
  · have h := unique 45592577 prime45592577 (by decide +kernel) (by decide)
    subst l
    decide
  · exact (negative_pair_impossible (a:=974849) (b:=3560841906445833920513) unique
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)).elim
  · exact (negative_pair_impossible (a:=114689) (b:=26017793) unique
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)).elim

end FermatBinaryCore

namespace FermatBinaryCore

private theorem cube_injective_at_one {q : ℕ} (prime : q.Prime) (neg : q%3=2)
    {x : ZMod q} (one : x^3=1) : x=1 := by
  let : Fact q.Prime := ⟨prime⟩
  have nonzero : x ≠ 0 := by intro h; simp [h] at one
  have card := ZMod.pow_card_sub_one_eq_one nonzero
  rw [show q-1=3*(q/3)+1 by omega,pow_succ,pow_mul,one,one_pow,one_mul] at card
  exact card

/-- Tripling a positive binary exponent preserves the entire valuation at
every prime equal to two modulo three. -/
theorem tripling_factorization {a q : ℕ} (pos : 0<a) (prime : q.Prime) (neg : q%3=2) :
    (2^(a*3)+1).factorization q=(2^a+1).factorization q := by
  let A := 2^a
  have sub : A+1∣A^3+1 := by simpa only [one_pow] using (by decide : Odd 3).nat_add_dvd_pow_add_pow A 1
  by_cases div : q∣A^3+1
  · have odd : Odd q := prime.odd_of_ne_two (by
      rintro rfl
      have ev : 2∣A^3 := (dvd_pow_self 2 pos.ne').trans (dvd_pow_self A (by decide : 3≠0))
      omega)
    let : Fact q.Prime := ⟨prime⟩
    have eq := (ZMod.natCast_eq_zero_iff (A^3+1) q).mpr div
    push_cast at eq
    have cube : (-(A:ZMod q))^3=1 := by linear_combination -eq
    have root := cube_injective_at_one prime neg cube
    have first : q∣A+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      push_cast
      linear_combination -root)
    have notA : ¬q∣A := fun h => prime.not_dvd_one ((Nat.dvd_add_iff_right h).mpr first)
    have notThree : ¬q∣3 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp h
      omega
    have v := padicValNat.pow_add_pow odd first notA (by decide : Odd 3)
    simp only [one_pow,padicValNat.eq_zero_of_not_dvd notThree,add_zero] at v
    simpa only [Nat.factorization_def _ prime,pow_mul,A] using v
  · have nodiv : ¬q∣A+1 := fun h => div (h.trans sub)
    simp only [pow_mul,A,Nat.factorization_eq_zero_of_not_dvd div,
      Nat.factorization_eq_zero_of_not_dvd nodiv]

/-- For the unbounded exponent family 16·3^k, every inert coordinate is
exactly the one at 65537, occurring to the first power. -/
theorem sharp_family {q : ℕ} (prime : q.Prime) (neg : q%3=2) (k : ℕ) :
    (2^(16*3^k)+1).factorization q = if q=65537 then 1 else 0 := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one,show 2^16+1=65537 by decide]
    have hp : Nat.Prime 65537 := by norm_num1
    by_cases eq : q=65537
    · subst q; simp [hp.factorization]
    · rw [if_neg eq,Nat.factorization_eq_zero_of_not_dvd (fun d =>
        eq ((Nat.prime_dvd_prime_iff_eq prime hp).mp d))]
  | succ k ih =>
    rw [pow_succ,←Nat.mul_assoc,tripling_factorization (by positivity) prime neg,ih]

end FermatBinaryCore

namespace FermatBinaryCore

private theorem prime1783 : Nat.Prime 1783 := by norm_num1

private theorem prime139 : Nat.Prime 139 := by norm_num1

private theorem prime6939437 : Nat.Prime 6939437 :=
  PocklingtonBlocks.pk 6939437 2 23 [(1783,1), (139,1)]
    ⟨prime1783, prime139,trivial⟩ (by decide +kernel)

private theorem prime55515497 : Nat.Prime 55515497 :=
  PocklingtonBlocks.pk 55515497 2 26 [(6939437,1)]
    ⟨prime6939437,trivial⟩ (by decide +kernel)

private theorem prime733803839347 : Nat.Prime 733803839347 :=
  PocklingtonBlocks.pk 733803839347 2 40 [(55515497,1)]
    ⟨prime55515497,trivial⟩ (by decide +kernel)

private theorem prime5704689200685129054721 : Nat.Prime 5704689200685129054721 :=
  PocklingtonBlocks.pk 5704689200685129054721 3 73 [(733803839347,1)]
    ⟨prime733803839347,trivial⟩ (by decide +kernel)

/-- The tripling construction also applies at a large exceptional prime of
the seventh Fermat layer. This is an arithmetic family of binary rows. -/
theorem sharp_family_seventh {q : ℕ} (prime : q.Prime) (neg : q%3=2) (k : ℕ) :
    (2^(128*3^k)+1).factorization q =
      if q=59649589127497217 then 1 else 0 := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one,show 2^128+1=59649589127497217*5704689200685129054721 by decide,
      Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply]
    have notRight : ¬q∣5704689200685129054721 := fun h => by
      have e := (Nat.prime_dvd_prime_iff_eq prime prime5704689200685129054721).mp h
      subst q
      norm_num at neg
    rw [Nat.factorization_eq_zero_of_not_dvd notRight,add_zero]
    by_cases eq : q=59649589127497217
    · subst q; simp [prime59649589127497217.factorization]
    · rw [if_neg eq,Nat.factorization_eq_zero_of_not_dvd (fun d =>
        eq ((Nat.prime_dvd_prime_iff_eq prime prime59649589127497217).mp d))]
  | succ k ih =>
    rw [pow_succ,←Nat.mul_assoc,tripling_factorization (by positivity) prime neg,ih]

end FermatBinaryCore

namespace FibonacciPairReservations.MaxPairFamily

open FermatBinaryCore FibonacciQuarticDirections

variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

/-- The exceptional fourth-power direction in the 27-pair case obeys the
Fermat layer and exact valuation conclusions with the actual binary exponent. -/
theorem actual_fermat_core (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l)
    (four : 4≤(J.lcm id).factorization l) :
    let a := n.factorization 2
    let s := a.factorization 2
    4 ≤ s ∧ l=layerPrime s ∧ l∣Nat.fermatNumber s ∧ orderOf (2 : ZMod l)=2^(s+1) ∧
      ¬l∣a ∧ (2^a+1).factorization l=(Nat.fermatNumber s).factorization l ∧
      UniqueNegative (Nat.fermatNumber s) l := by
  let a := n.factorization 2
  let s := a.factorization 2
  let u := a/2^s
  have pos : 0<a := Nat.prime_two.factorization_pos_of_dvd C.positive.ne'
    (Nat.dvd_of_mem_primeFactors two)
  have hs : 4 ≤ s := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp sixteen
  have decomp : 2^s*u=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have odd : Odd u := Nat.not_even_iff_odd.mp (by
    rw [even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two pos.ne')
  have unique : UniqueNegative (2^a+1) l := fun _ hp d m =>
    C.negative_binary_prime_unique two sixteen active large four hp d m
  have base : UniqueNegative (2^(2^s*u)+1) l := by rwa [decomp]
  obtain ⟨eq,_,_,div,ord,notD,val⟩ := binary_fermat_core (by omega : 0<s) odd base
  have row : Nat.fermatNumber s ∣ 2^a+1 := by
    rw [←decomp,pow_mul]
    exact (by simpa only [one_pow,Nat.fermatNumber] using odd.nat_add_dvd_pow_add_pow (2^(2^s)) 1)
  rw [decomp] at val notD
  exact ⟨hs,eq,div,ord,notD,val,fun q qp d m => unique q qp (d.trans row) m⟩

private theorem excluded_65537 (budget : (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000) :
    65537∉S := by
  intro mem
  let f := fun z : ℕ => 1+5/(z:ℚ)
  let T : Finset ℕ := {x,y,65537}
  have sub : T⊆S := Finset.insert_subset C.xMem (Finset.insert_subset C.yMem (Finset.singleton_subset_iff.mpr mem))
  have bound := Finset.prod_le_prod_of_subset_of_one_le (f:=f) sub
    (fun i _ => by dsimp [f]; positivity) (fun i _ _ => by dsimp [f]; exact le_add_of_nonneg_right (by positivity))
  have xhi := C.donorX.high
  have yhi := C.donorY.high
  have xy := C.distinct
  have h : (1+5/(65537:ℚ))^3 ≤ ∏ i∈T, f i := by
    rw [show T=insert x (insert y {65537}) by rfl]
    rw [Finset.prod_insert (by simp [xy,show x≠65537 by omega]),Finset.prod_insert (by simp [show y≠65537 by omega]), Finset.prod_singleton]
    dsimp [f]
    have low (z : ℕ) (pos : 0 < z) (le : z≤63472) : 1+5/(65537:ℚ) ≤ 1+5/(z:ℚ) := by
      gcongr
      exact_mod_cast (by omega : z≤65537)
    rw [pow_succ,pow_two,mul_assoc]
    exact mul_le_mul (low x C.donorX.prime.pos xhi)
      (mul_le_mul_of_nonneg_right (low y C.donorY.prime.pos yhi) (by positivity)) (by positivity) (by positivity)
  have impossible := h.trans (bound.trans budget)
  norm_num at impossible

/-- Through the twelfth dyadic layer the original reciprocal budget leaves
three explicit exceptional primes. In each case the binary row pays exactly once. -/
theorem actual_small_fermat_layers (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (budget : (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000) (upper : (n.factorization 2).factorization 2 ≤ 12) :
    let a := n.factorization 2
    let s := a.factorization 2
    ((s=7 ∧ l=59649589127497217) ∨ (s=8 ∧ l=1238926361552897) ∨
      (s=10 ∧ l=45592577)) ∧ (2^a+1).factorization l=1 := by
  let a := n.factorization 2
  let s := a.factorization 2
  obtain ⟨lo,_,div,_,_,val,unique⟩ := C.actual_fermat_core two sixteen active large four
  have res := (C.actual_binary_exception sixteen binary active large four).2.2.2.2.2
  have all := bounded_fermat_layers lo upper unique large res
  have mem : l∈S := (Finset.mem_sdiff.mp ((C.unique_unreserved active large four).symm ▸ Finset.mem_singleton_self l)).1
  have no := C.excluded_65537 budget
  have cases : ((s=7 ∧ l=59649589127497217) ∨ (s=8 ∧ l=1238926361552897) ∨
      (s=10 ∧ l=45592577)) := all.resolve_left (fun h => no (h.2 ▸ mem))
  refine ⟨cases,?_⟩
  change (2^a+1).factorization l=1
  rw [val]
  have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have nz : Nat.fermatNumber s≠0 := by have := Nat.two_lt_fermatNumber s; omega
  have low := prime.factorization_pos_of_dvd nz div
  have high : ¬l^2∣Nat.fermatNumber s := by
    rcases cases with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> decide +kernel
  have := mt (prime.pow_dvd_iff_le_factorization nz).mpr high
  change (Nat.fermatNumber s).factorization l=1
  omega

end FibonacciPairReservations.MaxPairFamily
