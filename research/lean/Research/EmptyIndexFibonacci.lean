import Research.EmptyDonorParity

namespace FibonacciPairReservations.MaxPairFamily

open FibonacciQuarticDirections FibonacciResidueRecipients

/-- At any modulus dividing F_D, the Fibonacci quotient F_(Dk)/F_D is
zero exactly when k is zero. This applies in particular to squared primes. -/
theorem fibonacci_quotient_dvd_iff {b D k : ℕ} (hD : 0<D) (old : b∣D.fib) :
    b∣(D*k).fib / D.fib ↔ b∣k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  let U : ZMod b := d.fib
  let c (j : ℕ) := ((d+1)*j).fib / (d+1).fib
  have exactC (j : ℕ) : c j * (d+1).fib = ((d+1)*j).fib :=
    Nat.div_mul_cancel (Nat.fib_dvd _ _ (dvd_mul_right ..))
  have divRec (j : ℕ) : c (j+1) = d.fib*c j+((d+1)*j+1).fib := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.fib_pos.mpr hD)
    rw [exactC (j+1), show (d+1)*(j+1)=d+((d+1)*j)+1 by ring, Nat.fib_add, ←exactC j]
    ring
  have sv : (((d+1).fib : ℕ) : ZMod b)=0 := (ZMod.natCast_eq_zero_iff ..).mpr old
  have su : ((d+2).fib : ZMod b)=U := by rw [Nat.fib_add_two]; push_cast; simp [U,sv]
  have pair (j : ℕ) :
      ((((d+1)*j+1).fib : ℕ) : ZMod b)=U^j ∧ (c j : ZMod b)*U = j*U^j := by
    induction j with
    | zero => simp [c]
    | succ j ih =>
      constructor
      · rw [show (d+1)*(j+1)+1=(d+1)+(d+1)*j+1 by ring,Nat.fib_add]
        push_cast
        rw [sv,su,ih.1,pow_succ]
        ring
      · rw [divRec]
        push_cast
        rw [ih.1,pow_succ]
        change (U * (c j : ZMod b) + U^j) * U = ((j:ZMod b)+1) * (U^j * U)
        linear_combination U * ih.2
  have unit : IsUnit U := (ZMod.isUnit_iff_coprime d.fib b).mpr
    ((Nat.fib_coprime_fib_succ d).coprime_dvd_right old)
  change b∣c k ↔ b∣k
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff]
  calc
    (c k : ZMod b)=0 ↔ (c k : ZMod b)*U=0*U := unit.mul_left_inj.symm
    _ ↔ (k:ZMod b)*U^k=0*U^k := by rw [(pair k).2,zero_mul,zero_mul]
    _ ↔ (k:ZMod b)=0 := (unit.pow k).mul_left_inj

/-- If a prime divides a Fibonacci number and has even valuation in the
Fibonacci numbers at every divisor of the index, it is Fibonacci-Wieferich
and cannot also divide the index. -/
theorem fibonacci_wieferich_of_even_at_divisors {u l : ℕ} (up : 0<u)
    (lp : l.Prime) (large : 5<l) (paid : l∣u.fib)
    (even : ∀ d, d∣u → Even (d.fib.factorization l)) :
    ¬l∣u ∧ l^2∣(if l%5=1 ∨ l%5=4 then l-1 else l+1).fib := by
  let r := if l%5=1 ∨ l%5=4 then l-1 else l+1
  have fr : l∣r.fib := by
    dsimp [r]
    split_ifs with split
    · exact FibonacciSplitRanks.split_dvd_fib_predecessor lp (by omega) split
    · have nf : l%5≠0 := by
        intro z
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) lp).mp (Nat.dvd_of_mod_eq_zero z)
        omega
      exact FibonacciPrimePowerLayers.inert_dvd_fib_successor lp (by omega) (by omega)
  let d := Nat.gcd u r
  have du : d∣u := Nat.gcd_dvd_left ..
  have dr : d∣r := Nat.gcd_dvd_right ..
  have old : l∣d.fib := by dsimp [d]; rw [Nat.fib_gcd]; exact Nat.dvd_gcd paid fr
  have dp := Nat.pos_of_dvd_of_pos du up
  have fp := Nat.fib_pos.mpr dp
  have e := even d du
  have v := lp.factorization_pos_of_dvd fp.ne' old
  have sq : l^2∣d.fib := (lp.pow_dvd_iff_le_factorization fp.ne').mpr (by obtain ⟨k,hk⟩ := e; omega)
  refine ⟨?_,sq.trans (Nat.fib_dvd _ _ dr)⟩
  intro lu
  have cop : l.Coprime d := lp.coprime_iff_not_dvd.mpr (by
    intro bad
    have badr : l∣r := bad.trans dr
    dsimp [r] at badr
    split_ifs at badr with h
    · have := Nat.le_of_dvd (by omega : 0<l-1) badr
      omega
    · have : l∣1 := (Nat.dvd_add_right (dvd_refl l)).mp badr
      exact lp.not_dvd_one this)
  have lu' : d*l∣u := cop.symm.mul_dvd_of_dvd_of_dvd du lu
  have el := even (d*l) lu'
  let Q := (d*l).fib/d.fib
  have exactQ : Q*d.fib=(d*l).fib := Nat.div_mul_cancel (Nat.fib_dvd _ _ (dvd_mul_right d l))
  have big := Nat.fib_pos.mpr (Nat.mul_pos dp lp.pos)
  have qp : Q≠0 := by intro h; rw [h,zero_mul] at exactQ; omega
  have atLeast : l∣Q := (fibonacci_quotient_dvd_iff dp old).mpr (dvd_refl l)
  have atMost : ¬l^2∣Q := by
    intro h
    have dv := (fibonacci_quotient_dvd_iff dp sq).mp h
    have small := Nat.le_of_dvd lp.pos dv
    nlinarith [lp.two_le]
  have vlow := lp.factorization_pos_of_dvd qp atLeast
  have vhigh : ¬2≤Q.factorization l := fun h => atMost ((lp.pow_dvd_iff_le_factorization qp).mpr h)
  have vv : Q.factorization l=1 := by omega
  rw [←exactQ,Nat.factorization_mul qp fp.ne',Finsupp.add_apply,vv] at el
  have hh := Nat.even_iff.mp e
  have hh' := Nat.even_iff.mp el
  omega

variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

/-- Every divisor of a covered index prime to three is ±1 modulo eight in empty support. -/
theorem index_divisor_mod_eight {u : ℕ} (hu : u∈J) (empty : negativeIndexPrimes (J.lcm id)=∅)
    (three : ¬3∣u) {d : ℕ} (du : d∣u) : d%8=1 ∨ d%8=7 := by
  have uz := C.indexPos u hu
  have odd := C.indexOdd u hu
  have five := C.indexNotFive u hu
  have nz := Finset.lcm_ne_zero_iff.mpr (fun v hv => (C.indexPos v hv).ne')
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have dp : 0<d := Nat.pos_of_dvd_of_pos du uz
    by_cases prime : d.Prime
    · have nt : d≠2 := by rintro rfl; omega
      have nf : d≠5 := by rintro rfl; exact five (Nat.mod_eq_zero_of_dvd du)
      have nh : d≠3 := fun h => three (h ▸ du)
      have big : 5<d := by
        by_contra! small
        interval_cases d <;> contradiction
      have od := Nat.odd_iff.mp (prime.odd_of_ne_two nt)
      by_contra! h
      have neg : d%8=3 ∨ d%8=5 := by omega
      have mem : d∈negativeIndexPrimes (J.lcm id) := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime,du.trans (Finset.dvd_lcm (f:=id) hu),nz⟩,big,neg⟩
      simp [empty] at mem
    · by_cases one : d=1
      · simp [one]
      obtain ⟨v,w,hv,hw,eq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤d)).mp prime
      have a := ih v hv ((eq ▸ dvd_mul_right v w).trans du)
      have b := ih w hw ((eq ▸ dvd_mul_left w v).trans du)
      rw [←eq,Nat.mul_mod]
      rcases a with a|a <;> rcases b with b|b <;> simp [a,b]

/-- Every divisor of a reduced index coprime to three gives an even
exceptional-prime valuation in its Fibonacci number. -/
theorem empty_index_fibonacci_even (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (neg : l%3=2)
    {u d : ℕ} (hu : u∈J) (three : ¬3∣u) (du : d∣u) :
    Even (d.fib.factorization l) := by
  have good := C.index_divisor_mod_eight hu empty three du
  have pos := Nat.pos_of_dvd_of_pos du (C.indexPos u hu)
  have fpos := Nat.fib_pos.mpr pos
  have residue : d.fib%3=1 := by
    rw [fibonacci_mod_three]
    rcases good with h|h <;> rw [h] <;> decide
  have co (p : ℕ) (hp : p.Prime) (notD : ¬p∣d) :
      Nat.gcd d.fib p.fib=1 := by
    rw [←Nat.fib_gcd,(hp.coprime_iff_not_dvd.mpr notD).symm.gcd_eq_one]
    decide
  have nt : ¬2∣d.fib := by
    intro h
    have cop := co 3 Nat.prime_three (fun dv => three (dv.trans du))
    have dv := Nat.dvd_gcd h (show 2∣Nat.fib 3 by decide)
    rw [cop] at dv
    exact Nat.prime_two.not_dvd_one dv
  have nf : ¬5∣d.fib := by
    intro h
    have cop := co 5 (by decide) (fun dv => C.indexNotFive u hu (Nat.mod_eq_zero_of_dvd (dv.trans du)))
    have dv := Nat.dvd_gcd h (show 5∣Nat.fib 5 by decide)
    rw [cop] at dv
    exact (by decide : ¬5∣1) dv
  have ch := nat_mod_three_of_factor_support fpos.ne' neg (by omega : l≠2) (by
    intro p mem
    have pp := Nat.prime_of_mem_primeFactors mem
    have dv := Nat.dvd_of_mem_primeFactors mem
    have pN := C.rows p pp ⟨u,hu,dv.trans (Nat.fib_dvd _ _ du)⟩
    by_cases pn : p%3=2
    · rcases C.empty_negative_support covers empty active large four pp
          ((Nat.dvd_of_mem_primeFactors pN).trans (dvd_mul_left n 2)) pn with h|h|h
      · exact Or.inl h
      · exact False.elim (nf (h ▸ dv))
      · exact Or.inr (Or.inl h)
    · have n0 : p%3≠0 := fun h => by
        have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans dv)
        omega
      exact Or.inr (Or.inr (by omega)))
  have c : (d.fib:ZMod 3)=1 := by rw [←ZMod.natCast_mod d.fib 3,residue,Nat.cast_one]
  rw [c,Nat.factorization_eq_zero_of_not_dvd nt,zero_add] at ch
  exact (neg_one_pow_eq_one_iff_even (by decide : (-1:ZMod 3)≠1)).mp ch.symm

/-- If the exceptional prime divides a Fibonacci number in the reduced family,
then it is Fibonacci-Wieferich, and it cannot divide that index itself. -/
theorem empty_index_fibonacci_wieferich (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (neg : l%3=2)
    {u : ℕ} (hu : u∈J) (three : ¬3∣u) (paid : l∣u.fib) :
    ¬l∣u ∧ l^2∣(if l%5=1 ∨ l%5=4 then l-1 else l+1).fib := by
  exact fibonacci_wieferich_of_even_at_divisors (C.indexPos u hu)
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1) (by omega) paid
    (fun _ hd => C.empty_index_fibonacci_even covers empty active large four neg hu three hd)

/-- In particular these alternatives apply to both reduced indices of each
pair, without an extra coprimality assumption on either index. -/
theorem empty_reduced_pair_fibonacci_wieferich (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (neg : l%3=2)
    {i u : ℕ} (hi : i∈I) (side : u=(i-2)/3 ∨ u=(i+4)/3) (paid : l∣u.fib) :
    ¬l∣u ∧ l^2∣(if l%5=1 ∨ l%5=4 then l-1 else l+1).fib := by
  have branch := C.branch i hi
  obtain ⟨left,right⟩ := covers i hi
  rcases side with rfl|rfl
  · exact C.empty_index_fibonacci_wieferich covers empty active large four neg left (by omega) paid
  · exact C.empty_index_fibonacci_wieferich covers empty active large four neg right (by omega) paid

end FibonacciPairReservations.MaxPairFamily
