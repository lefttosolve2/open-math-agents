import Research.FermatBinaryRestrictions

/-!
# Propagating simple factors of the binary row

When a prime outside all repeated slots divides the binary row it must be
simple. Its successor divides the product of the unitary rows, forcing new
prime divisors into the candidate. A second payment to a prime of valuation
one rules out each of the three surviving small Fermat layers. Further
simple chains and incompatible inert divisors extend the exclusion through
layer nineteen, for every set of Fibonacci index directions.

The initial factors are from the classical Fermat number factorizations.
See [Brent on the factors through the eighth layer](https://maths-people.anu.edu.au/~brent/pd/rpb066a.pdf)
[Brent on the tenth layer](https://maths-people.anu.edu.au/~brent/pd/rpb161tr.pdf),
and [the Fermat Search factor catalogue](https://www.fermatsearch.org/factors/composite.php).
The primalities, successor divisibilities, and Fibonacci gaps below are checked in Lean.
-/

namespace FibonacciPairReservations.MaxPairFamily
open FermatBinaryCore FibonacciQuarticDirections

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

private theorem prime39929 : Nat.Prime 39929 := by norm_num1

private theorem prime1677019 : Nat.Prime 1677019 :=
  PocklingtonBlocks.pk 1677019 2 21 [(39929,1)]
    ⟨prime39929,trivial⟩ (by decide +kernel)

private theorem prime6761 : Nat.Prime 6761 := by norm_num1

private theorem prime933019 : Nat.Prime 933019 :=
  PocklingtonBlocks.pk 933019 2 20 [(6761,1)]
    ⟨prime6761,trivial⟩ (by decide +kernel)

private theorem prime324942424281449593 : Nat.Prime 324942424281449593 :=
  PocklingtonBlocks.pk 324942424281449593 2 59 [(1677019,1), (933019,1)]
    ⟨prime1677019, prime933019,trivial⟩ (by decide +kernel)

private theorem prime407477800048937789623 : Nat.Prime 407477800048937789623 :=
  PocklingtonBlocks.pk 407477800048937789623 2 69 [(324942424281449593,1)]
    ⟨prime324942424281449593,trivial⟩ (by decide +kernel)

private theorem prime59 : Nat.Prime 59 := by norm_num1

private theorem prime29 : Nat.Prime 29 := by norm_num1

private theorem prime283 : Nat.Prime 283 := by norm_num1

private theorem prime10948139 : Nat.Prime 10948139 :=
  PocklingtonBlocks.pk 10948139 2 24 [(29,2), (283,1)]
    ⟨prime29, prime283,trivial⟩ (by decide +kernel)

private theorem prime6130957841 : Nat.Prime 6130957841 :=
  PocklingtonBlocks.pk 6130957841 2 33 [(10948139,1)]
    ⟨prime10948139,trivial⟩ (by decide +kernel)

private theorem prime220714482277 : Nat.Prime 220714482277 :=
  PocklingtonBlocks.pk 220714482277 2 38 [(6130957841,1)]
    ⟨prime6130957841,trivial⟩ (by decide +kernel)

private theorem prime9243081088796207 : Nat.Prime 9243081088796207 :=
  PocklingtonBlocks.pk 9243081088796207 2 54 [(220714482277,1)]
    ⟨prime220714482277,trivial⟩ (by decide +kernel)

private theorem prime199 : Nat.Prime 199 := by norm_num1

private theorem prime3 : Nat.Prime 3 := by norm_num1

private theorem prime100297 : Nat.Prime 100297 :=
  PocklingtonBlocks.pk 100297 3 17 [(199,1), (3,2)]
    ⟨prime199, prime3,trivial⟩ (by decide +kernel)

private theorem prime1604753 : Nat.Prime 1604753 :=
  PocklingtonBlocks.pk 1604753 2 21 [(100297,1)]
    ⟨prime100297,trivial⟩ (by decide +kernel)

private theorem prime41723579 : Nat.Prime 41723579 :=
  PocklingtonBlocks.pk 41723579 2 26 [(1604753,1)]
    ⟨prime1604753,trivial⟩ (by decide +kernel)

private theorem prime83447159 : Nat.Prime 83447159 :=
  PocklingtonBlocks.pk 83447159 2 27 [(41723579,1)]
    ⟨prime41723579,trivial⟩ (by decide +kernel)

private theorem prime25353082741699 : Nat.Prime 25353082741699 :=
  PocklingtonBlocks.pk 25353082741699 2 45 [(83447159,1)]
    ⟨prime83447159,trivial⟩ (by decide +kernel)

private theorem prime1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 :=
  PocklingtonBlocks.pk 1057372046781162536274034354686893329625329 2 140 [(9243081088796207,1), (25353082741699,1)]
    ⟨prime9243081088796207, prime25353082741699,trivial⟩ (by decide +kernel)

private theorem prime93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 :=
  PocklingtonBlocks.pk 93461639715357977769163558199606896584051237541638188580280321 3 206 [(1057372046781162536274034354686893329625329,1)]
    ⟨prime1057372046781162536274034354686893329625329,trivial⟩ (by decide +kernel)

private theorem prime44987 : Nat.Prime 44987 := by norm_num1

private theorem prime32363 : Nat.Prime 32363 := by norm_num1

private theorem prime131032285291 : Nat.Prime 131032285291 :=
  PocklingtonBlocks.pk 131032285291 2 37 [(44987,1), (32363,1)]
    ⟨prime44987, prime32363,trivial⟩ (by decide +kernel)

private theorem prime6813678835133 : Nat.Prime 6813678835133 :=
  PocklingtonBlocks.pk 6813678835133 2 43 [(131032285291,1)]
    ⟨prime131032285291,trivial⟩ (by decide +kernel)

private theorem prime2 : Nat.Prime 2 := by norm_num1

private theorem prime41 : Nat.Prime 41 := by norm_num1

private theorem prime6487031809 : Nat.Prime 6487031809 :=
  PocklingtonBlocks.pk 6487031809 7 33 [(2,14), (41,1)]
    ⟨prime2, prime41,trivial⟩ (by decide +kernel)


private theorem outside_pairPool {p k : ℕ} {I : Finset ℕ}
    (lower : Nat.fastFib k<p) (upper : p<Nat.fastFib (k+1)) : p∉pairPool I := by
  rw [Nat.fastFib_eq] at lower upper
  have outside (j : ℕ) : j.fib ≠ p := by
    rcases le_or_gt j k with h|h
    · exact ne_of_lt ((Nat.fib_mono h).trans_lt lower)
    · exact ne_of_gt (upper.trans_le (Nat.fib_mono h))
  intro mem
  rcases Finset.mem_union.mp mem with h|h <;> obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
  · exact outside j e
  · exact outside (j+2) e

private theorem canonical_fermat_dvd {a : ℕ} (pos : 0<a) :
    (Nat.fermatNumber (a.factorization 2))∣2^a+1 := by
  let u := a/2^(a.factorization 2)
  have dec : 2^(a.factorization 2)*u=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have odd : Odd u := Nat.not_even_iff_odd.mp (by
    rw [even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two pos.ne')
  conv_rhs => rw [←dec,pow_mul]
  simpa only [Nat.fermatNumber,one_pow] using odd.nat_add_dvd_pow_add_pow (2^(2^(a.factorization 2))) 1

variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

private theorem paid_mem {b p : ℕ} (base : b∈n.primeFactors) (prime : p.Prime) (big : 2<p)
    (paid : p∣b^(n.factorization b)+1) : p∈n.primeFactors := by
  have row : b^(n.factorization b)+1∣2*n := C.balance ▸ Finset.dvd_prod_of_mem
    (fun z => z^(n.factorization z)+1) base
  have pn := (prime.dvd_mul.mp (paid.trans row)).resolve_left (fun d =>
    (not_le_of_gt big) (Nat.le_of_dvd (by decide : 0<2) d))
  exact Nat.mem_primeFactors.mpr ⟨prime,pn,C.positive.ne'⟩

private theorem forced_simple {p k : ℕ} (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (mem : p∈n.primeFactors) (big : 2<p) (zone : p<41249 ∨ 63472<p) (diff : p≠l)
    (lower : Nat.fastFib k<p) (upper : p<Nat.fastFib (k+1)) : n.factorization p=1 := by
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp mem
  have positive := prime.factorization_pos_of_dvd C.positive.ne' dvd
  by_contra bad
  have hs := C.repeated p prime big (by omega)
  have dis := outside_pairPool (I:=I) lower upper
  have hx := C.donorX.high
  have hy := C.donorY.high
  have lx := C.donorX.low
  have ly := C.donorY.low
  have h : p∈S \ insert x (insert y (pairPool I)) := Finset.mem_sdiff.mpr
    ⟨hs,by simp [show p≠x by omega,show p≠y by omega,dis]⟩
  rw [C.unique_unreserved active large four,Finset.mem_singleton] at h
  exact diff h

/-- With no assumption on negative index primes, the binary exponent in an
extremal candidate carrying a large fourth-power index is divisible by 8192. -/
theorem actual_binary_exponent_dvd_8192 (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (budget : (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000) : 8192∣n.factorization 2 := by
  let a := n.factorization 2
  let s := a.factorization 2
  have positive : 0<a := Nat.prime_two.factorization_pos_of_dvd C.positive.ne' (Nat.dvd_of_mem_primeFactors two)
  change 2^13 ∣ a
  apply (Nat.prime_two.pow_dvd_iff_le_factorization positive.ne').mpr
  change 13 ≤ s
  by_contra! small
  have cases := (C.actual_small_fermat_layers two sixteen binary active large four budget (by omega : s≤12)).1
  have initial {j p : ℕ} (level : s=j) (prime : p.Prime) (big : 2<p) (d : p∣Nat.fermatNumber j) : p∈n.primeFactors := by
    rw [←level] at d
    exact C.paid_mem two prime big (d.trans (canonical_fermat_dvd positive))
  have follow {b p : ℕ} (mem : b∈n.primeFactors) (simple : n.factorization b=1)
      (prime : p.Prime) (big : 2<p) (d : p ∣ b+1) : p∈n.primeFactors :=
    C.paid_mem mem prime big (by simpa [simple] using d)
  have conflict {p b r : ℕ} (mem : p∈n.primeFactors) (simple : n.factorization p=1)
      (rprime : r.Prime) (rbig : 2<r) (rtotal : n.factorization r=1) (bp : b.Prime)
      (bsimple : n.factorization b=1) (left : r∣p+1) (right : r∣b+1) (diff : p≠b) : False := by
    have hm : b∈n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨bp,Nat.dvd_of_factorization_pos (by omega),C.positive.ne'⟩
    exact diff (simple_row_unique C.positive rprime rbig rtotal C.balance mem hm
      (by simpa [simple] using left) (by simpa [bsimple] using right))
  rcases cases with ⟨level,rfl⟩|⟨level,rfl⟩|⟨level,rfl⟩
  · have m0 := initial (p:=5704689200685129054721) level prime5704689200685129054721 (by decide) (by decide +kernel)
    have v0 := C.forced_simple (k:=105) active large four m0 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have m1 := follow m0 v0 prime407477800048937789623 (by decide) (by decide +kernel)
    have v1 := C.forced_simple (k:=100) active large four m1 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have m2 := follow m1 v1 prime59 (by decide) (by decide +kernel)
    have v2 := C.forced_simple (k:=10) active large four m2 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    exact conflict m2 v2 (by decide : Nat.Prime 3) (by decide) C.three (by decide : Nat.Prime 5) C.five
      (by decide +kernel) (by decide) (by decide)
  · have m0 := initial (p:=93461639715357977769163558199606896584051237541638188580280321) level prime93461639715357977769163558199606896584051237541638188580280321 (by decide) (by decide +kernel)
    have v0 := C.forced_simple (k:=298) active large four m0 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have m1 := follow m0 v0 prime6813678835133 (by decide) (by decide +kernel)
    have v1 := C.forced_simple (k:=63) active large four m1 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    exact conflict m1 v1 (by decide : Nat.Prime 3) (by decide) C.three (by decide : Nat.Prime 5) C.five
      (by decide +kernel) (by decide) (by decide)
  · have m0 := initial (p:=6487031809) level prime6487031809 (by decide) (by decide +kernel)
    have v0 := C.forced_simple (k:=48) active large four m0 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    exact conflict m0 v0 (by decide : Nat.Prime 5) (by decide) C.five (by decide : Nat.Prime 19) C.nineteen
      (by decide +kernel) (by decide) (by decide)

omit C in
private theorem prime5227 : Nat.Prime 5227 := by norm_num1

omit C in
private theorem prime5613799 : Nat.Prime 5613799 :=
  PocklingtonBlocks.pk 5613799 2 23 [(5227,1)]
    ⟨prime5227,trivial⟩ (by decide +kernel)

omit C in
private theorem prime6269 : Nat.Prime 6269 := by norm_num1

omit C in
private theorem prime50153 : Nat.Prime 50153 :=
  PocklingtonBlocks.pk 50153 2 16 [(6269,1)]
    ⟨prime6269,trivial⟩ (by decide +kernel)

omit C in
private theorem prime643620696810643 : Nat.Prime 643620696810643 :=
  PocklingtonBlocks.pk 643620696810643 2 50 [(5613799,1), (50153,1)]
    ⟨prime5613799, prime50153,trivial⟩ (by decide +kernel)

omit C in
private theorem prime8717008205877092841673 : Nat.Prime 8717008205877092841673 :=
  PocklingtonBlocks.pk 8717008205877092841673 2 73 [(643620696810643,1)]
    ⟨prime643620696810643,trivial⟩ (by decide +kernel)

omit C in
private theorem prime1103 : Nat.Prime 1103 := by norm_num1

omit C in
private theorem prime518411 : Nat.Prime 518411 :=
  PocklingtonBlocks.pk 518411 2 19 [(1103,1)]
    ⟨prime1103,trivial⟩ (by decide +kernel)

omit C in
private theorem prime2937316727 : Nat.Prime 2937316727 :=
  PocklingtonBlocks.pk 2937316727 2 32 [(518411,1)]
    ⟨prime518411,trivial⟩ (by decide +kernel)

omit C in
private theorem prime761145015334071629 : Nat.Prime 761145015334071629 :=
  PocklingtonBlocks.pk 761145015334071629 2 60 [(2937316727,1)]
    ⟨prime2937316727,trivial⟩ (by decide +kernel)

omit C in
private theorem prime116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 :=
  PocklingtonBlocks.pk 116928085873074369829035993834596371340386703423373313 3 177 [(8717008205877092841673,1), (761145015334071629,1)]
    ⟨prime8717008205877092841673, prime761145015334071629,trivial⟩ (by decide +kernel)

omit C in
private theorem prime401 : Nat.Prime 401 := by norm_num1

omit C in
private theorem prime31 : Nat.Prime 31 := by norm_num1

omit C in
private theorem prime845309 : Nat.Prime 845309 :=
  PocklingtonBlocks.pk 845309 2 20 [(401,1), (31,1)]
    ⟨prime401, prime31,trivial⟩ (by decide +kernel)

omit C in
private theorem prime9661881871 : Nat.Prime 9661881871 :=
  PocklingtonBlocks.pk 9661881871 2 34 [(845309,1)]
    ⟨prime845309,trivial⟩ (by decide +kernel)

omit C in
private theorem prime1571 : Nat.Prime 1571 := by norm_num1

omit C in
private theorem prime1715533 : Nat.Prime 1715533 :=
  PocklingtonBlocks.pk 1715533 2 21 [(1571,1)]
    ⟨prime1571,trivial⟩ (by decide +kernel)

omit C in
private theorem prime603867617 : Nat.Prime 603867617 :=
  PocklingtonBlocks.pk 603867617 2 30 [(1715533,1)]
    ⟨prime1715533,trivial⟩ (by decide +kernel)

omit C in
private theorem prime1214251009 : Nat.Prime 1214251009 :=
  PocklingtonBlocks.pk 1214251009 7 31 [(2,21)]
    ⟨prime2,trivial⟩ (by decide +kernel)

omit C in
private theorem prime825753601 : Nat.Prime 825753601 :=
  PocklingtonBlocks.pk 825753601 11 30 [(2,19)]
    ⟨prime2,trivial⟩ (by decide +kernel)

omit C in
private theorem prime113 : Nat.Prime 113 := by norm_num1

omit C in
private theorem prime449 : Nat.Prime 449 := by norm_num1

omit C in
private theorem prime2821517 : Nat.Prime 2821517 :=
  PocklingtonBlocks.pk 2821517 2 22 [(1571,1), (449,1)]
    ⟨prime1571, prime449,trivial⟩ (by decide +kernel)

omit C in
private theorem prime31065037602817 : Nat.Prime 31065037602817 :=
  PocklingtonBlocks.pk 31065037602817 5 45 [(2821517,1), (2,19)]
    ⟨prime2821517, prime2,trivial⟩ (by decide +kernel)

omit C in
private theorem prime67 : Nat.Prime 67 := by norm_num1

omit C in
private theorem prime17 : Nat.Prime 17 := by norm_num1


/-- An integer in a gap between successive Fibonacci numbers is forced simple
when its size excludes both bounded donors and its residue excludes the exception. -/
structure SimpleNode (p : ℕ) : Prop where
  prime : p.Prime
  large : 2 < p
  location : p < 41249 ∨ 63472 < p
  residue : p%960 ∉ ({257,449,833} : Finset ℕ)
  gap : ∃ k : ℕ, Nat.fastFib k < p ∧ p < Nat.fastFib (k+1)

/-- A chain ending in a second payment to 3 or 5. Each step forces the
next prime to occur in the candidate's unitary product. -/
inductive SimpleObstruction : ℕ → Prop where
  | three {p : ℕ} (node : SimpleNode p) (different : p≠5) (divides : 3∣p+1) : SimpleObstruction p
  | five {p : ℕ} (node : SimpleNode p) (different : p≠19) (divides : 5∣p+1) : SimpleObstruction p
  | step {p q : ℕ} (node : SimpleNode p) (divides : q∣p+1)
      (tail : SimpleObstruction q) : SimpleObstruction p

omit C in
private theorem obstruction_node {p : ℕ} (h : SimpleObstruction p) : SimpleNode p := by
  cases h with
  | three node _ _ => exact node
  | five node _ _ => exact node
  | step node _ _ => exact node

/-- A finite obstruction chain rules its initial prime out of the entire candidate. -/
theorem simple_obstruction_not_mem {p : ℕ} (h : SimpleObstruction p)
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (res : l%960 ∈ ({257,449,833} : Finset ℕ)) : p∉n.primeFactors := by
  have simple {b : ℕ} (node : SimpleNode b) (mem : b∈n.primeFactors) : n.factorization b=1 := by
    obtain ⟨k,lower,upper⟩ := node.gap
    exact C.forced_simple active large four mem node.large node.location
      (fun e => node.residue (e ▸ res)) lower upper
  have terminal {p b r : ℕ} (node : SimpleNode p) (inN : p∈n.primeFactors) (diff : p≠b)
      (pp : r.Prime) (big : 2<r) (pay : n.factorization r=1)
      (bp : b.Prime) (bs : n.factorization b=1) (left : r∣p+1) (right : r∣b+1) : False := by
    have bm : b∈n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨bp,Nat.dvd_of_factorization_pos (by omega),C.positive.ne'⟩
    exact diff (simple_row_unique C.positive pp big pay C.balance inN bm
      (by simpa [simple node inN] using left) (by simpa [bs] using right))
  induction h with
  | three node diff d =>
    intro mem
    exact terminal node mem diff (by decide : Nat.Prime 3) (by decide) C.three
      (by decide : Nat.Prime 5) C.five d (by decide)
  | five node diff d =>
    intro mem
    exact terminal node mem diff (by decide : Nat.Prime 5) (by decide) C.five
      (by decide : Nat.Prime 19) C.nineteen d (by decide)
  | step node d tail ih =>
    intro mem
    exact ih (C.paid_mem mem (obstruction_node tail).prime (obstruction_node tail).large
      (by simpa [simple node mem] using d))

omit C in
private theorem incompatible_divisors {m l a b : ℕ} (unique : FermatBinaryCore.UniqueNegative m l)
    (da : a∣m) (db : b∣m) (ma : a%3=2) (mb : b%3=2) (cop : a.Coprime b) : False := by
  obtain ⟨p,pp,pd,pm⟩ := FermatBinaryCore.exists_negative_factor ma
  obtain ⟨q,qp,qd,qm⟩ := FermatBinaryCore.exists_negative_factor mb
  have eq := (unique p pp (pd.trans da) pm).trans (unique q qp (qd.trans db) qm).symm
  subst q
  exact pp.not_dvd_one (cop ▸ Nat.dvd_gcd pd qd)

omit C in
private theorem node603867617 : SimpleNode 603867617 :=
  ⟨prime603867617,by decide,by decide,by decide,⟨43,by decide +kernel,by decide +kernel⟩⟩

omit C in
private theorem node9661881871 : SimpleNode 9661881871 :=
  ⟨prime9661881871,by decide,by decide,by decide,⟨49,by decide +kernel,by decide +kernel⟩⟩

omit C in
private theorem node116928085873074369829035993834596371340386703423373313 : SimpleNode 116928085873074369829035993834596371340386703423373313 :=
  ⟨prime116928085873074369829035993834596371340386703423373313,by decide,by decide,by decide,⟨255,by decide +kernel,by decide +kernel⟩⟩

omit C in
private theorem block603867617 : SimpleObstruction 603867617 :=
  .three node603867617 (by decide) (by decide)

omit C in
private theorem block9661881871 : SimpleObstruction 9661881871 :=
  .step node9661881871 (by decide +kernel) block603867617

omit C in
private theorem block116928085873074369829035993834596371340386703423373313 : SimpleObstruction 116928085873074369829035993834596371340386703423373313 :=
  .step node116928085873074369829035993834596371340386703423373313 (by decide +kernel) block9661881871

omit C in
private theorem node1214251009 : SimpleNode 1214251009 :=
  ⟨prime1214251009,by decide,by decide,by decide,⟨45,by decide +kernel,by decide +kernel⟩⟩

omit C in
private theorem block1214251009 : SimpleObstruction 1214251009 :=
  .five node1214251009 (by decide) (by decide)

omit C in
private theorem node113 : SimpleNode 113 :=
  ⟨prime113,by decide,by decide,by decide,⟨11,by decide +kernel,by decide +kernel⟩⟩

omit C in
private theorem node825753601 : SimpleNode 825753601 :=
  ⟨prime825753601,by decide,by decide,by decide,⟨44,by decide +kernel,by decide +kernel⟩⟩

omit C in
private theorem block113 : SimpleObstruction 113 :=
  .three node113 (by decide) (by decide)

omit C in
private theorem block825753601 : SimpleObstruction 825753601 :=
  .step node825753601 (by decide +kernel) block113

omit C in
private theorem node17 : SimpleNode 17 :=
  ⟨prime17,by decide,by decide,by decide,⟨7,by decide +kernel,by decide +kernel⟩⟩

omit C in
private theorem node67 : SimpleNode 67 :=
  ⟨prime67,by decide,by decide,by decide,⟨10,by decide +kernel,by decide +kernel⟩⟩

omit C in
private theorem node31065037602817 : SimpleNode 31065037602817 :=
  ⟨prime31065037602817,by decide,by decide,by decide,⟨66,by decide +kernel,by decide +kernel⟩⟩

omit C in
private theorem block17 : SimpleObstruction 17 :=
  .three node17 (by decide) (by decide)

omit C in
private theorem block67 : SimpleObstruction 67 :=
  .step node67 (by decide +kernel) block17

omit C in
private theorem block31065037602817 : SimpleObstruction 31065037602817 :=
  .step node31065037602817 (by decide +kernel) block67

/-- All levels through nineteen are impossible even when every Fibonacci index
direction is positive. -/
theorem actual_binary_exponent_dvd_1048576 (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (budget : (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000) : 1048576∣n.factorization 2 := by
  let a := n.factorization 2
  let s := a.factorization 2
  have pos : 0<a := Nat.prime_two.factorization_pos_of_dvd C.positive.ne' (Nat.dvd_of_mem_primeFactors two)
  have lo : 13 ≤ s := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp
    (C.actual_binary_exponent_dvd_8192 two sixteen binary active large four budget)
  change 2^20 ∣ a
  apply (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr
  change 20 ≤ s
  by_contra! hi
  have unique : FermatBinaryCore.UniqueNegative (Nat.fermatNumber s) l :=
    (C.actual_fermat_core two sixteen active large four).2.2.2.2.2.2
  have res := (C.actual_binary_exception sixteen binary active large four).2.2.2.2.2
  have exclude {p : ℕ} (blocked : SimpleObstruction p) (div : p∣Nat.fermatNumber s) : False :=
    C.simple_obstruction_not_mem blocked active large four res
      (C.paid_mem two (obstruction_node blocked).prime (obstruction_node blocked).large
        (div.trans (canonical_fermat_dvd pos)))
  interval_cases s
  · exact incompatible_divisors (a:=2710954639361) (b:=2663848877152141313) unique (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact exclude block116928085873074369829035993834596371340386703423373313 (by decide +kernel)
  · exact exclude block1214251009 (by decide +kernel)
  · exact exclude block825753601 (by decide +kernel)
  · exact exclude block31065037602817 (by decide +kernel)
  · exact incompatible_divisors (a:=13631489) (b:=81274690703860512587777) unique (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact incompatible_divisors (a:=70525124609) (b:=37590055514133754286524446080499713) unique (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide +kernel)

end FibonacciPairReservations.MaxPairFamily
