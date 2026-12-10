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

private theorem full_source {I : Finset ℕ} (branch : ∀ i∈I,i%90=89) {u : ℕ}
    (actual : ∃ i∈I,u=(i-2)/3 ∨ u=(i+4)/3) :
    ∃ b∈pairPool I, (3*u).fib∣b^2+1 := by
  obtain ⟨i,hi,h⟩ := actual
  have br := branch i hi
  obtain ⟨left,right⟩ := odd_fibonacci_pair_rows (i:=i) (Nat.odd_iff.mpr (by omega)) (by omega)
  rcases h with rfl|rfl
  · refine ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi),?_⟩
    rw [left,show 3*((i-2)/3)=i-2 by omega]
    exact dvd_mul_right ..
  · refine ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),?_⟩
    rw [right,show 3*((i+4)/3)=i+4 by omega]
    exact dvd_mul_left ..

private theorem rank_direction {q r : ℕ} (qp : q.Prime) (big : 5<q) (rank : PrimitiveAt q r) :
    (q%5=1 ∨ q%5=4) ∧ r∣q-1 ∨ (q%5=2 ∨ q%5=3) ∧ r∣q+1 := by
  by_cases split : q%5=1 ∨ q%5=4
  · exact Or.inl ⟨split,rank_dvd_index rank (FibonacciSplitRanks.split_dvd_fib_predecessor qp (by omega) split) (by omega)⟩
  have nz : q%5≠0 := fun h => by
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) qp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have inert : q%5=2 ∨ q%5=3 := by omega
  exact Or.inr ⟨inert,rank_dvd_index rank (FibonacciPrimePowerLayers.inert_dvd_fib_successor qp (by omega) inert) (by omega)⟩

/-- At a tripled rank from a genuine residual index, a primitive prime is
repeated outside the paired bases or has predecessor divisible by sixty
times the untripled rank. In the latter case it is exterior or a donor child. -/
theorem tripled_rank_recipient_alternatives {n x y : ℕ} {I S : Finset ℕ} (hn : 0<n) (branch : ∀i∈I,i%90=89)
    (primeIndices : ∀i∈I,i.Prime ∧ (i+2).Prime)
    (two : 2∈n.primeFactors) (th : n.factorization 3=1) (fi : n.factorization 5=1)
    (ni : n.factorization 19=1) (balance : (∏ b∈n.primeFactors,(b^(n.factorization b)+1))=2*n)
    (paired : ∀ b∈pairPool I,n.factorization b=2)
    (repeated : ∀ b : ℕ,b.Prime → 2<b → 2≤n.factorization b → b∈S)
    {d q : ℕ} (large : 7≤d) (odd : Odd d) (cop : Nat.Coprime 5 d)
    (source : ∃ u, (∃i∈I,u=(i-2)/3 ∨ u=(i+4)/3) ∧ d∣u)
    (qp : q.Prime) (rank : PrimitiveAt q (3*d)) :
    3*d≤q+1 ∧ (q∈S\pairPool I ∨ ((q=2*x-1 ∨ q=2*y-1 ∨ ExteriorNonseed n x y q) ∧ 60*d∣q-1)) := by
  have big : 5<q := by
    by_contra! small
    have cases : ∀ i : Fin 6, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 := by decide
    rcases cases ⟨q,by omega⟩ qp with eq|eq|eq <;> change q=_ at eq <;> subst q
    · exact rank.2.2 3 (by decide) (by omega) (by decide)
    · exact rank.2.2 4 (by decide) (by omega) (by decide)
    · exact rank.2.2 5 (by decide) (by omega) (by decide)
  have dir := rank_direction qp big rank
  have size : 3*d≤q+1 := by
    rcases dir with h|h
    · exact (Nat.le_of_dvd (by omega) h.2).trans (by omega)
    · exact Nat.le_of_dvd (by omega) h.2
  have high : 19<q := by omega
  obtain ⟨u,actual,du⟩ := source
  obtain ⟨b,bm,source⟩ := full_source branch actual
  have memB : b∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [paired _ bm]; decide)
  have pay : q∣b^(n.factorization b)+1 := by
    rw [paired _ bm]
    exact rank.2.1.trans ((Nat.fib_dvd _ _ (Nat.mul_dvd_mul_left 3 du)).trans source)
  have row := Finset.dvd_prod_of_mem (fun b => b^(n.factorization b)+1) memB
  rw [balance] at row
  have div := (qp.dvd_mul.mp (pay.trans row)).resolve_left (fun dv => by
    have := Nat.le_of_dvd (by decide : 0<2) dv; omega)
  have mem := Nat.mem_primeFactors.mpr ⟨qp,div,hn.ne'⟩
  have out : q∉pairPool I := by
    intro h
    have comp := Nat.not_prime_mul (by decide : 3≠1) (by omega : d≠1)
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      have br := branch i hi
      have eq := rank.unique (fibonacci_own_rank (i:=i) (by omega))
      exact comp (eq ▸ (primeIndices i hi).1)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      have br := branch i hi
      have eq := rank.unique (fibonacci_own_rank (i:=i+2) (by omega))
      exact comp (eq ▸ (primeIndices i hi).2)
  refine ⟨size,?_⟩
  by_cases simple : n.factorization q=1
  swap
  · have has := qp.factorization_pos_of_dvd hn.ne' div
    have ins := repeated q qp (by omega) (by omega)
    exact Or.inl (Finset.mem_sdiff.mpr ⟨ins,out⟩)
  right
  have ext : q=2*x-1 ∨ q=2*y-1 ∨ ExteriorNonseed n x y q := by
    by_cases hx : q=2*x-1
    · exact Or.inl hx
    by_cases hy : q=2*y-1
    · exact Or.inr (Or.inl hy)
    have mod4 := FibonacciSplitRanks.odd_index_prime_mod_four qp (by omega)
      ((by decide : Odd 3).mul odd) rank.2.1
    have outside : q∉({3,5,7,19,31,223,607,3967,8191,19423,2*x-1,2*y-1}:Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    have off : ¬q∣2^(n.factorization 2)+1 := by
      intro seed
      have eq := simple_row_unique hn qp (by omega) simple balance memB two pay seed
      have := pairPool_large branch bm
      omega
    exact Or.inr (Or.inr ⟨mem,by omega,simple,outside,off⟩)
  refine ⟨ext,?_⟩
  have five : 5∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [fi]; decide)
  have nineteen : 19∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [ni]; decide)
  have no3 : ¬3∣q+1 := fun h => by
    have eq := simple_row_unique hn Nat.prime_three (by decide) th balance mem five
      (by simpa [simple] using h) (by rw [fi]; decide)
    omega
  have no5 : ¬5∣q+1 := fun h => by
    have eq := simple_row_unique hn (by decide : Nat.Prime 5) (by decide) fi balance mem nineteen
      (by simpa [simple] using h) (by rw [ni]; decide)
    omega
  rcases dir with ⟨sp,rd⟩|⟨_,rd⟩
  · have p5 : 5∣q-1 := by omega
    have fourR := FibonacciSplitRanks.four_mul_odd_split_rank_dvd qp (by omega) sp
      ((by decide : Odd 3).mul odd) rank
    have co : Nat.Coprime 5 (4*(3*d)) := by
      exact (by decide : Nat.Coprime 5 4).mul_right ((by decide : Nat.Coprime 5 3).mul_right cop)
    have h := co.mul_dvd_of_dvd_of_dvd p5 fourR
    convert h using 1; ring
  · exact (no3 ((dvd_mul_right 3 (d)).trans rd)).elim

open scoped Classical in
/-- Across an arbitrary number of reciprocal-square pairs, count distinct
powers of index primes from all genuine residual rows together. Above B,
the only places outside the large exterior primes and the unreserved repeat
budget are the two donors and their children, subject to the rank size test. -/
theorem tripled_rank_family_budget {n x y B : ℕ} {I S D : Finset ℕ}
    (hn : 0<n) (branch : ∀i∈I,i%90=89) (primeIndices : ∀i∈I,i.Prime ∧ (i+2).Prime)
    (dx : BoundedDonor x) (dy : BoundedDonor y) (distinct : x≠y)
    (two : 2∈n.primeFactors) (th : n.factorization 3=1) (fi : n.factorization 5=1)
    (ni : n.factorization 19=1) (balance : (∏ b∈n.primeFactors,(b^(n.factorization b)+1))=2*n)
    (paired : ∀ b∈pairPool I,n.factorization b=2) (xm : x∈S) (ym : y∈S)
    (pairs : pairPool I⊆S) (cap : S.card≤57)
    (repeated : ∀ b : ℕ,b.Prime → 2<b → 2≤n.factorization b → b∈S)
    (levels : ∀d∈D, ∃ l e : ℕ, l.Prime ∧ 5<l ∧ 0<e ∧ d=l^e)
    (sources : ∀d∈D, ∃ u, (∃i∈I,u=(i-2)/3 ∨ u=(i+4)/3) ∧ d∣u)
    (large : ∀d∈D,B≤60*d) :
    let E := n.primeFactors.filter (fun q => ExteriorNonseed n x y q ∧ B<q)
    let K := ({x,y,2*x-1,2*y-1}:Finset ℕ).filter (fun q => ∃ d∈D,3*d≤q+1)
    D.card+2*I.card ≤ 55+E.card+K.card ∧
      (AtMostOneExteriorAbove n x y B → D.card+2*I.card ≤ 60 ∧
        ((∀d∈D,42315≤d) → D.card+2*I.card ≤ 56)) := by
  classical
  let R := insert x (insert y (pairPool I))
  let E := n.primeFactors.filter (fun q => ExteriorNonseed n x y q ∧ B<q)
  let K := ({x,y,2*x-1,2*y-1}:Finset ℕ).filter (fun q => ∃ d∈D,3*d≤q+1)
  have outside {a : ℕ} (lim : a≤63472) : a∉pairPool I := fun h => (not_lt_of_ge lim) (pairPool_large branch h)
  have rs : R⊆S := Finset.insert_subset xm (Finset.insert_subset ym pairs)
  have reserved : R.card=2*I.card+2 := by simp [R,distinct,outside dx.high,outside dy.high,pairPool_card I branch]
  let U := (S\R) ∪ E ∪ K
  have pick (d : ↥D) : ∃q∈U, PrimitiveAt q (3*d.val) := by
    obtain ⟨l,e,lp,lb,ep,power⟩ := levels d.val d.property
    obtain ⟨q,qp,_,rank⟩ := primitive_tripled_prime_power lp lb ep
    rw [←power] at rank
    have lower : 7≤l := by
      have ne : l≠6 := fun h => (by decide : ¬Nat.Prime 6) (h ▸ lp)
      omega
    have dlow : 7≤d.val := by rw [power]; exact lower.trans (Nat.le_pow ep)
    have cop := (Nat.coprime_primes (by decide : Nat.Prime 5) lp).mpr (show 5≠l by omega)
    obtain ⟨size,hq⟩ := tripled_rank_recipient_alternatives (x:=x) (y:=y) hn branch primeIndices two th fi ni balance
      paired repeated dlow (power ▸ (lp.odd_of_ne_two (by omega)).pow (n:=e)) (power ▸ cop.pow_right e)
      (sources d.val d.property) qp rank
    refine ⟨q,?_,rank⟩
    have inK (hk : q∈({x,y,2*x-1,2*y-1}:Finset ℕ)) : q∈U :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk,d.val,d.property,size⟩)
    rcases hq with rep|⟨kind,pay⟩
    · obtain ⟨ins,off⟩ := Finset.mem_sdiff.mp rep
      by_cases h : q=x ∨ q=y
      · rcases h with rfl|rfl <;> apply inK <;> simp
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨ins,by simpa [R,off,not_or] using h⟩))
    · rcases kind with rfl|rfl|ext
      · apply inK; simp
      · apply inK; simp
      · have big := ext.2.1
        have sz := Nat.le_of_dvd (by omega : 0<q-1) pay
        have bl := large d.val d.property
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ext.1,ext,by omega⟩))
  choose f fm spec using pick
  let g (d : ↥D) : ↥U := ⟨f d,fm d⟩
  have inj : Function.Injective g := by
    intro a b eq
    have same : f a=f b := congrArg Subtype.val eq
    have ra := spec a
    rw [same] at ra
    have ranks := ra.unique (spec b)
    exact Subtype.ext (by omega)
  have counted : D.card≤U.card := by simpa using Fintype.card_le_of_injective g inj
  have bound := Finset.card_union_le ((S\R)∪E) K
  have spare := Finset.card_union_le (S\R) E
  have exactR := Finset.card_sdiff_add_card_eq_card rs
  dsimp only [U] at counted
  have budget : D.card+2*I.card ≤ 55+E.card+K.card := by omega
  refine ⟨budget,?_⟩
  intro one
  have emax : E.card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    exact one p q (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1
      (Finset.mem_filter.mp hp).2.2 (Finset.mem_filter.mp hq).2.2
  have kmax : K.card≤4 := (Finset.card_filter_le _ _).trans Finset.card_le_four
  refine ⟨by omega,?_⟩
  intro allLarge
  have empty : K=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q member
    obtain ⟨which,d,hd,low⟩ := Finset.mem_filter.mp member
    have limit := allLarge d hd
    have bx := dx.high
    have by' := dy.high
    simp only [Finset.mem_insert,Finset.mem_singleton] at which
    omega
  rw [empty,Finset.card_empty] at budget
  omega

open scoped Classical in
/-- Counting every prime-power divisor of the lcm yields a bound for its
entire prime-factor multiplicity, with no cutoff and for any family size. -/
theorem full_index_multiplicity_exterior {n x y : ℕ} {I J S : Finset ℕ}
    (hn : 0<n) (branch : ∀i∈I,i%90=89) (primeIndices : ∀i∈I,i.Prime ∧ (i+2).Prime)
    (dx : BoundedDonor x) (dy : BoundedDonor y) (distinct : x≠y)
    (two : 2∈n.primeFactors) (th : n.factorization 3=1) (fi : n.factorization 5=1)
    (ni : n.factorization 19=1) (balance : (∏ b∈n.primeFactors,(b^(n.factorization b)+1))=2*n)
    (paired : ∀ b∈pairPool I,n.factorization b=2) (xm : x∈S) (ym : y∈S)
    (pairs : pairPool I⊆S) (cap : S.card≤57)
    (repeated : ∀ b : ℕ,b.Prime → 2<b → 2≤n.factorization b → b∈S)
    (actual : OnlyReducedIndices I J) :
    let M := J.lcm id
    (∑ l∈M.primeFactors,M.factorization l)+2*I.card ≤
      59+(n.primeFactors.filter (ExteriorNonseed n x y)).card := by
  classical
  let M := J.lcm id
  have small {u : ℕ} (hu : u∈J) : 0<u ∧ ¬2∣u ∧ ¬3∣u ∧ ¬5∣u := by
    obtain ⟨i,hi,h⟩ := actual u hu
    have br := branch i hi
    rcases h with rfl|rfl <;> omega
  have pos := Finset.lcm_ne_zero_iff.mpr (fun u hu => (small hu).1.ne')
  let A := M.primeFactors.sigma fun l => Finset.range (M.factorization l)
  let f (a : Σ _ : ℕ,ℕ) := a.1^(a.2+1)
  let D := A.image f
  have data {a : Σ _ : ℕ,ℕ} (ha : a∈A) :
      a.1.Prime ∧ 5<a.1 ∧ ∃u∈J,f a∣u := by
    obtain ⟨member,ex⟩ := Finset.mem_sigma.mp ha
    have lp := Nat.prime_of_mem_primeFactors member
    have fit := (lp.pow_dvd_iff_le_factorization pos).mpr (Nat.succ_le_of_lt (Finset.mem_range.mp ex))
    obtain ⟨u,hu,du⟩ := lcm_level (fun u hu => (small hu).1) lp fit
    have unit := (dvd_pow_self a.1 (Nat.succ_ne_zero a.2)).trans du
    have big : 5<a.1 := by
      have tab : ∀ j : Fin 6,j.val.Prime → j.val=2 ∨ j.val=3 ∨ j.val=5 := by decide
      by_contra! smallp
      have low := small hu
      rcases tab ⟨a.1,by omega⟩ lp with h|h|h <;> change a.1=_ at h <;> rw [h] at unit <;> tauto
    exact ⟨lp,big,u,hu,du⟩
  have inj : Set.InjOn f A := by
    intro a ha b hb same
    have eq := (data ha).1.pow_inj (data hb).1 same
    have exp := eq.2
    exact Sigma.ext eq.1 (heq_of_eq (by omega))
  have count : D.card=∑ l∈M.primeFactors,M.factorization l := by
    rw [show D.card=A.card from Finset.card_image_of_injOn inj]
    simp [A,Finset.card_sigma]
  have budget := tripled_rank_family_budget (B:=0) (D:=D) hn branch primeIndices dx dy distinct
    two th fi ni balance paired xm ym pairs cap repeated (fun d hd => by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
      exact ⟨a.1,a.2+1,(data ha).1,(data ha).2.1,Nat.succ_pos _,rfl⟩)
    (fun d hd => by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨u,hu,du⟩ := (data ha).2.2
      exact ⟨u,actual u hu,du⟩) (fun d _ => Nat.zero_le _)
  have ext : (n.primeFactors.filter (fun q => ExteriorNonseed n x y q ∧ 0<q)) ⊆
      n.primeFactors.filter (ExteriorNonseed n x y) := by
    intro q h
    obtain ⟨mem,p,_⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨mem,p⟩
  have e := Finset.card_le_card ext
  have k := (Finset.card_filter_le ({x,y,2*x-1,2*y-1}:Finset ℕ) (fun q => ∃d∈D,3*d≤q+1)).trans
    Finset.card_le_four
  have main := budget.1
  change (∑ l∈M.primeFactors,M.factorization l)+2*I.card ≤ _
  omega

namespace MaxPairFamily
variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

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
  have nz := Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne')
  obtain ⟨u,hu,du⟩ := lcm_level (j:=e-1) C.indexPos lp (show l^(e-1+1)∣J.lcm id by
    rw [show e-1+1=e by omega]; exact (lp.pow_dvd_iff_le_factorization nz).mpr level)
  rw [show e-1+1=e by omega] at du
  have cop := (Nat.coprime_primes (by decide : Nat.Prime 5) lp).mpr (show 5≠l by omega)
  obtain ⟨size,slots⟩ := tripled_rank_recipient_alternatives (x:=x) (y:=y) C.positive C.branch C.pairPrimes
    two C.three C.five C.nineteen C.balance C.exactTwo C.repeated (by omega : 7≤l^e)
    ((lp.odd_of_ne_two (by omega)).pow (n:=e)) (cop.pow_right _)
    ⟨u,actual u hu,du⟩ qp rank
  have hx := C.donorX.high
  have hy := C.donorY.high
  rcases slots with rep|⟨kind,pay⟩
  · obtain ⟨ins,out⟩ := Finset.mem_sdiff.mp rep
    have exc : q∈S\insert x (insert y (pairPool I)) := Finset.mem_sdiff.mpr
      ⟨ins,by simpa [out] using (show q≠x ∧ q≠y by omega)⟩
    rw [C.unique_unreserved active large four,Finset.mem_singleton] at exc
    omega
  · rcases kind with h|h|h
    · omega
    · omega
    · exact ⟨h,pay⟩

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
