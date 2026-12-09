import Research.ResidualPrimeCounts

namespace FibonacciPairReservations
open FibonacciRecipientPacking FibonacciQuarticDirections FibonacciInertPayments
open FibonacciPrimePowerLayers

private theorem no_index_prime_at_triple {l : ℕ} (lp : l.Prime) (big : 5<l) (e : ℕ) :
    ¬l ∣ (3*l^e).fib := by
  have frob : ∃ t : ℕ, l.Coprime t ∧ l∣t.fib := by
    by_cases s : l%5=1 ∨ l%5=4
    · refine ⟨l-1,?_,FibonacciSplitRanks.split_dvd_fib_predecessor lp (by omega) s⟩
      exact (Nat.coprime_self_sub_left (by omega : 1≤l)).mpr (by simp) |>.symm
    · have not5 : l%5≠0 := fun h => by
        have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) lp).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      exact ⟨l+1,by simp,inert_dvd_fib_successor lp (by omega) (by omega)⟩
  obtain ⟨t,cop,other⟩ := frob
  intro bad
  let g := (3*l^e).gcd t
  have shared : l∣g.fib := by dsimp [g]; rw [Nat.fib_gcd]; exact Nat.dvd_gcd bad other
  have c : g.Coprime (l^e) := (cop.symm.coprime_dvd_left (Nat.gcd_dvd_right ..)).pow_right e
  have small : g∣3 := c.dvd_mul_right.mp (Nat.gcd_dvd_left ..)
  have two : l ∣ Nat.fib 3 := shared.trans (Nat.fib_dvd _ _ small)
  have := Nat.le_of_dvd (by decide : 0<Nat.fib 3) two
  change l≤2 at this; omega

/-- For every prime l above five and every positive e, a Fibonacci prime appears
for the first time at index 3*l^e. -/
theorem primitive_tripled_prime_power {l : ℕ} (lp : l.Prime) (big : 5<l) {e : ℕ}
    (pos : 0<e) : ∃ q : ℕ, q.Prime ∧ 2<q ∧ PrimitiveAt q (3*l^e) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let a := 3*l^k
  let b := l^(k+1)
  let n := 3*b
  have pk : 0<l^k := pow_pos lp.pos _
  have ap : 0<a := Nat.mul_pos (by decide) pk
  have bp : 0<b := pow_pos lp.pos _
  have six : 5<b := big.trans_le (Nat.le_pow (by omega : 0<k+1))
  have eq : n=a*l := by dsimp [n,a,b]; rw [pow_succ]; ring
  have db : b.fib∣n.fib := Nat.fib_dvd _ _ (dvd_mul_left ..)
  have da : a.fib∣n.fib := Nat.fib_dvd _ _ (by rw [eq]; exact dvd_mul_right ..)
  let Q := n.fib/a.fib
  let R := n.fib/b.fib
  have qmul : a.fib*Q=n.fib := Nat.mul_div_cancel' da
  have rmul : b.fib*R=n.fib := Nat.mul_div_cancel' db
  have size : b.fib<Q := by
    have bound : a+b+1≤n := by
      dsimp [a,b,n]; rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (l^k) (show 6≤l by omega)]
    have near := Nat.fib_mono bound
    rw [Nat.fib_add] at near
    have more : 0<(a+1).fib*(b+1).fib := Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
    by_contra! wrong
    have bad := Nat.mul_le_mul_left a.fib wrong
    rw [qmul] at bad
    omega
  have both : ¬ Q.Coprime R := by
    intro cop
    have div : Q∣b.fib := cop.dvd_mul_right.mp (rmul ▸ (qmul ▸ dvd_mul_left Q a.fib))
    exact (Nat.not_le_of_gt size) (Nat.le_of_dvd (Nat.fib_pos.mpr bp) div)
  obtain ⟨q,qp,dQ,dR⟩ := Nat.Prime.not_coprime_iff_dvd.mp both
  have full : q∣n.fib := dQ.trans (qmul ▸ dvd_mul_left Q a.fib)
  have noa : ¬q∣a.fib := by
    intro hit
    have ql := common_quotient_prime qp ap hit (show q∣(a*l).fib/a.fib by rwa [←eq])
    have eqp := (Nat.prime_dvd_prime_iff_eq qp lp).mp ql
    rw [eqp] at hit
    exact no_index_prime_at_triple lp big k hit
  have nob : ¬q∣b.fib := by
    intro hit
    have q3 := common_quotient_prime qp bp hit (show q∣(b*3).fib/b.fib by simpa [R,n,mul_comm] using dR)
    have eqp := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp q3
    have prim : PrimitiveAt 3 4 := ⟨by decide,by decide,by intro t ht le; interval_cases t <;> decide⟩
    have dv := rank_dvd_index prim (eqp ▸ hit) bp
    have odd : Odd b := (lp.odd_of_ne_two (by omega)).pow
    obtain ⟨j,hj⟩ := odd
    omega
  have rank : PrimitiveAt q n := by
    refine ⟨Nat.mul_pos (by decide) bp,full,?_⟩
    intro t ht lt hit
    let g := t.gcd n
    have gd : g∣3*b := Nat.gcd_dvd_right ..
    have gl : g<n := (Nat.le_of_dvd ht (Nat.gcd_dvd_left ..)).trans_lt lt
    have fg : q∣g.fib := by dsimp [g]; rw [Nat.fib_gcd]; exact Nat.dvd_gcd hit full
    by_cases d3 : 3∣g
    · obtain ⟨v,hv⟩ := d3
      rw [hv] at gd gl
      have vb : v∣b := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) gd
      obtain ⟨j,jk,hj⟩ := (Nat.dvd_prime_pow lp).mp vb
      have notlast : j≠k+1 := by
        rintro rfl; rw [hj] at gl; exact lt_irrefl _ gl
      exact noa (fg.trans (Nat.fib_dvd _ _ (hv ▸ hj ▸ Nat.mul_dvd_mul_left 3 (pow_dvd_pow l (by omega : j≤k)))))
    · have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr d3).symm
      exact nob (fg.trans (Nat.fib_dvd _ _ (cop.dvd_mul_left.mp gd)))
  have gt : 2<q := by
    have ne : q≠2 := by
      rintro rfl
      exact rank.2.2 3 (by decide) (by dsimp [n]; omega) (by decide)
    have := qp.two_le; omega
  exact ⟨q,qp,gt,rank⟩

open FibonacciRecipientPacking FibonacciInertPayments FibonacciQuarticDirections FibonacciResidueRecipients

namespace MaxPairFamily
variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

private theorem full_source (actual : OnlyReducedIndices I J) {u : ℕ} (hu : u∈J) :
    ∃ b∈pairPool I, (3*u).fib∣b^2+1 := by
  obtain ⟨i,hi,h⟩ := actual u hu
  have br := C.branch i hi
  obtain ⟨left,right⟩ := odd_fibonacci_pair_rows (i:=i) (Nat.odd_iff.mpr (by omega)) (by omega)
  rcases h with rfl|rfl
  · refine ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi),?_⟩
    rw [left,show 3*((i-2)/3)=i-2 by omega]
    exact dvd_mul_right ..
  · refine ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),?_⟩
    rw [right,show 3*((i+4)/3)=i+4 by omega]
    exact dvd_mul_left ..

omit C in
private theorem rank_direction {q r : ℕ} (qp : q.Prime) (big : 5<q) (rank : PrimitiveAt q r) :
    (q%5=1 ∨ q%5=4) ∧ r∣q-1 ∨ (q%5=2 ∨ q%5=3) ∧ r∣q+1 := by
  by_cases split : q%5=1 ∨ q%5=4
  · exact Or.inl ⟨split,rank_dvd_index rank (FibonacciSplitRanks.split_dvd_fib_predecessor qp (by omega) split) (by omega)⟩
  have nz : q%5≠0 := fun h => by
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) qp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have inert : q%5=2 ∨ q%5=3 := by omega
  exact Or.inr ⟨inert,rank_dvd_index rank (FibonacciPrimePowerLayers.inert_dvd_fib_successor qp (by omega) inert) (by omega)⟩

/-- Any divisor at the tripled prime-power rank is a simple exterior prime in
the positive residue class. The saturated rows at five and nineteen force
splitting and then force the residue one modulo five. -/
theorem tripled_level_exterior (actual : OnlyReducedIndices I J)
    (two : 2∈n.primeFactors) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    {e q : ℕ} (pos : 0<e) (level : e≤(J.lcm id).factorization l)
    (qp : q.Prime) (rank : PrimitiveAt q (3*l^e)) :
    ExteriorNonseed n x y q ∧ 60*l^e∣q-1 := by
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have pl : l≤l^e := Nat.le_pow pos
  have big : 5<q := by
    by_contra! small
    have cases : ∀ i : Fin 6, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 := by decide
    rcases cases ⟨q,by omega⟩ qp with eq|eq|eq <;> change q=_ at eq <;> subst q
    · exact rank.2.2 3 (by decide) (by omega) (by decide)
    · exact rank.2.2 4 (by decide) (by omega) (by decide)
    · exact rank.2.2 5 (by decide) (by omega) (by decide)
  have dir := rank_direction qp big rank
  have size : 3*l^e≤q+1 := by
    rcases dir with h|h
    · exact (Nat.le_of_dvd (by omega) h.2).trans (by omega)
    · exact Nat.le_of_dvd (by omega) h.2
  have high : 126943<q := by omega
  have nz := Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne')
  obtain ⟨u,hu,du⟩ := lcm_level (j:=e-1) C.indexPos lp (show l^(e-1+1)∣J.lcm id by
    rw [show e-1+1=e by omega]; exact (lp.pow_dvd_iff_le_factorization nz).mpr level)
  rw [show e-1+1=e by omega] at du
  obtain ⟨b,bm,source⟩ := C.full_source actual hu
  have memB : b∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [C.exactTwo _ bm]; decide)
  have pay : q∣b^(n.factorization b)+1 := by
    rw [C.exactTwo _ bm]
    exact rank.2.1.trans ((Nat.fib_dvd _ _ (Nat.mul_dvd_mul_left 3 du)).trans source)
  have row := Finset.dvd_prod_of_mem (fun b => b^(n.factorization b)+1) memB
  rw [C.balance] at row
  have div := (qp.dvd_mul.mp (pay.trans row)).resolve_left (fun dv => by
    have := Nat.le_of_dvd (by decide : 0<2) dv; omega)
  have mem := Nat.mem_primeFactors.mpr ⟨qp,div,C.positive.ne'⟩
  have out : q∉pairPool I := by
    intro h
    have comp := Nat.not_prime_mul (by decide : 3≠1) (by omega : l^e≠1)
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      have br := C.branch i hi
      have eq := rank.unique (fibonacci_own_rank (i:=i) (by omega))
      exact comp (eq ▸ (C.pairPrimes i hi).1)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      have br := C.branch i hi
      have eq := rank.unique (fibonacci_own_rank (i:=i+2) (by omega))
      exact comp (eq ▸ (C.pairPrimes i hi).2)
  have simple : n.factorization q=1 := by
    have has := qp.factorization_pos_of_dvd C.positive.ne' div
    by_contra! h
    have ins := C.repeated q qp (by omega) (by omega)
    have hx := C.donorX.high
    have hy := C.donorY.high
    have ext : q∈S\insert x (insert y (pairPool I)) := Finset.mem_sdiff.mpr ⟨ins,by simpa [out] using (show q≠x ∧ q≠y by omega)⟩
    rw [C.unique_unreserved active large four,Finset.mem_singleton] at ext
    omega
  have outside : q∉({3,5,7,19,31,223,607,3967,8191,19423,2*x-1,2*y-1}:Finset ℕ) := by
    have := C.donorX.high
    have := C.donorY.high
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have off : ¬q∣2^(n.factorization 2)+1 := by
    intro seed
    have eq := simple_row_unique C.positive qp (by omega) simple C.balance memB two pay seed
    have := pairPool_large C.branch bm
    omega
  refine ⟨⟨mem,by omega,simple,outside,off⟩,?_⟩
  have five : 5∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [C.five]; decide)
  have nineteen : 19∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [C.nineteen]; decide)
  have no3 : ¬3∣q+1 := fun h => by
    have eq := simple_row_unique C.positive Nat.prime_three (by decide) C.three C.balance mem five
      (by simpa [simple] using h) (by rw [C.five]; decide)
    omega
  have no5 : ¬5∣q+1 := fun h => by
    have eq := simple_row_unique C.positive (by decide : Nat.Prime 5) (by decide) C.five C.balance mem nineteen
      (by simpa [simple] using h) (by rw [C.nineteen]; decide)
    omega
  rcases dir with ⟨sp,rd⟩|⟨_,rd⟩
  · have p5 : 5∣q-1 := by omega
    have odd := lp.odd_of_ne_two (by omega)
    have fourR := FibonacciSplitRanks.four_mul_odd_split_rank_dvd qp (by omega) sp
      ((by decide : Odd 3).mul (odd.pow (n:=e))) rank
    have co : Nat.Coprime 5 (4*(3*l^e)) := by
      have cl : Nat.Coprime 5 l := (Nat.coprime_primes (by decide : Nat.Prime 5) lp).mpr (by omega)
      exact (by decide : Nat.Coprime 5 4).mul_right ((by decide : Nat.Coprime 5 3).mul_right (cl.pow_right _))
    have h := co.mul_dvd_of_dvd_of_dvd p5 fourR
    convert h using 1; ring
  · exact (no3 ((dvd_mul_right 3 (l^e)).trans rd)).elim

/-- Each exceptional level has two different exterior nonseeds, one in each
of the residue classes minus one and plus one modulo the same prime power. -/
theorem opposite_exterior_level (covers : CoversReducedIndices I J) (actual : OnlyReducedIndices I J)
    (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    {e : ℕ} (lo : 2≤e) (hi : e≤(J.lcm id).factorization l) :
    ∃ p q : ℕ, p≠q ∧ ExteriorNonseed n x y p ∧ ExteriorNonseed n x y q ∧
      2*l^e∣p+1 ∧ 60*l^e∣q-1 := by
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  obtain ⟨f,_,family⟩ := C.upper_exterior_family covers actual two sixteen binary active large four
  have row := family (e-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [show e-1+1=e by omega] at row
  obtain ⟨q,qp,_,rank⟩ := primitive_tripled_prime_power lp (by omega) (e:=e) (by omega)
  obtain ⟨pos,upper⟩ := C.tripled_level_exterior actual two active large four (by omega) hi qp rank
  refine ⟨f (e-1),q,?_,row.1,pos,row.2.1,upper⟩
  intro eq
  have low := (dvd_mul_left (l^e) 2).trans row.2.1
  rw [eq] at low
  have up := (dvd_mul_left (l^e) 60).trans upper
  have small := Nat.dvd_sub low up
  rw [show q+1-(q-1)=2 by have := qp.two_le; omega] at small
  have limit := Nat.le_of_dvd (by decide : 0<2) small
  have base : l≤l^e := Nat.le_pow (by omega)
  omega

/-- With at most one exterior nonseed above B, the full highest power is
bounded, without any hypothesis on the set of negative index primes. -/
theorem opposite_exterior_cutoff (covers : CoversReducedIndices I J) (actual : OnlyReducedIndices I J)
    (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    {B : ℕ} (cut : AtMostOneExteriorAbove n x y B) :
    2*l^((J.lcm id).factorization l)≤B+1 := by
  obtain ⟨p,q,ne,pm,qm,lo,hi⟩ := C.opposite_exterior_level covers actual two sixteen binary active large four
    (e:=(J.lcm id).factorization l) (by omega) le_rfl
  have hq := qm.2.1
  have pmin := Nat.le_of_dvd (by omega : 0<p+1) lo
  have qmin := Nat.le_of_dvd (by omega : 0<q-1) hi
  by_contra! small
  exact ne (cut p q pm qm (by omega) (by omega))

/-- In the single-large-exterior case the dyadic exponent is at least
110^59 as soon as an active large prime has fourth power in the index lcm. -/
theorem opposite_exterior_exponent_lower (covers : CoversReducedIndices I J)
    (actual : OnlyReducedIndices I J) (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (budget : (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000)
    (cut : AtMostOneExteriorAbove n x y (2^(Nat.nthRoot 59 (n.factorization 2)))) :
    110^59≤n.factorization 2 := by
  let L := Nat.nthRoot 59 (n.factorization 2)
  have dy := (C.actual_large_binary_layer two sixteen binary active large four budget).2.2
  have res := (C.actual_binary_exception sixteen binary active large four).2.2.2.2.2
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have base := exceptional_prime_numerical_lower lp large dy res
  have amount := C.opposite_exterior_cutoff covers actual two sixteen binary active large four cut
  change 2*l^((J.lcm id).factorization l)≤2^L+1 at amount
  apply (Nat.le_nthRoot_iff (by decide : 59≠0)).mp
  change 110≤L
  by_contra! low
  have ceiling := Nat.pow_le_pow_right (by decide : 0<2) (show L≤109 by omega)
  have floor := (Nat.pow_le_pow_left base 4).trans (Nat.pow_le_pow_right lp.pos four)
  have no : 2*155189249^4 > 2^109+1 := by decide
  omega

end MaxPairFamily
end FibonacciPairReservations
