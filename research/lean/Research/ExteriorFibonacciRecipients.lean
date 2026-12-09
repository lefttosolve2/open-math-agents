import Research.EmptyPairedSquareRows
import Research.EmptyDonorRounding
import Research.FermatLayerExclusion
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace FibonacciPairReservations

open FibonacciQuarticDirections FibonacciRecipientPacking FibonacciResidueRecipients

/-- A simple odd nonseed outside the ten fixed simple primes and the two donor children. -/
def ExteriorNonseed (n x y p : ℕ) : Prop :=
  p∈n.primeFactors ∧ 2<p ∧ n.factorization p=1 ∧
    p∉({3,5,7,19,31,223,607,3967,8191,19423,2*x-1,2*y-1} : Finset ℕ) ∧
    ¬p∣2^(n.factorization 2)+1

/-- Every index in the lcm comes from one of the genuine reciprocal pairs. -/
def OnlyReducedIndices (I J : Finset ℕ) : Prop :=
  ∀ u∈J, ∃ i∈I, u=(i-2)/3 ∨ u=(i+4)/3

/-- At most one exterior nonseed is larger than the given cutoff. -/
def AtMostOneExteriorAbove (n x y B : ℕ) : Prop :=
  ∀ p q, ExteriorNonseed n x y p → ExteriorNonseed n x y q → B<p → B<q → p=q

namespace MaxPairFamily

variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

private theorem reduced_square_supplier (actual : OnlyReducedIndices I J) {u : ℕ} (hu : u∈J) :
    ∃ b∈n.primeFactors, b≠2 ∧ u.fib∣b^(n.factorization b)+1 := by
  obtain ⟨i,hi,side⟩ := actual u hu
  have br := C.branch i hi
  obtain ⟨left,right⟩ := odd_fibonacci_pair_rows (i:=i) (Nat.odd_iff.mpr (by omega)) (show 3 ≤ i by omega)
  have pl : i.fib∈pairPool I := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  have pr : (i+2).fib∈pairPool I := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  have factor {b : ℕ} (inPool : b∈pairPool I) : b∈n.primeFactors ∧ b≠2 := by
    have e := C.exactTwo b inPool
    have big := pairPool_large C.branch inPool
    have pos : n.factorization b ≠ 0 := by rw [e]; decide
    exact ⟨(Finsupp.mem_support_iff).mpr pos,by omega⟩
  rcases side with rfl|rfl
  · refine ⟨_,(factor pl).1,(factor pl).2,?_⟩
    rw [C.exactTwo _ pl,left]
    exact (Nat.fib_dvd _ _ (Nat.div_dvd_of_dvd (show 3∣i-2 by omega))).trans (dvd_mul_right ..)
  · refine ⟨_,(factor pr).1,(factor pr).2,?_⟩
    rw [C.exactTwo _ pr,right]
    exact (Nat.fib_dvd _ _ (Nat.div_dvd_of_dvd (show 3∣i+4 by omega))).trans (dvd_mul_left ..)

/-- For the actual pair indices the Catalan identities supply all full rows
needed by the strengthened exponent bound in the split residue class. -/
theorem actual_empty_power_bounds (covers : CoversReducedIndices I J) (actual : OnlyReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (two : 2∈n.primeFactors)
    (sixteen : 16∣n.factorization 2) (binary : BinaryWitness S (n.factorization 2))
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l) :
    l^12∣n ∧ (l%960=449 → l^22∣n) := by
  obtain ⟨basic,split⟩ := C.empty_twelve_and_twenty_two covers empty two sixteen binary active large four
  refine ⟨basic, fun res => split (Or.inl (by omega)) ?_⟩
  apply full_rows_of_unitary_factors C.balance
  intro u hu
  obtain ⟨b,mem,_,row⟩ := C.reduced_square_supplier actual hu
  exact ⟨b,mem,row⟩

/-- Each upper level gives a different exterior nonseed. Its successor is
divisible by twice the level power, rounded up to an even exponent when
the set of negative index primes is empty. -/
theorem upper_exterior_family (covers : CoversReducedIndices I J) (actual : OnlyReducedIndices I J)
    (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) :
    ∃ f : ℕ → ℕ, Set.InjOn f (Finset.Ico 1 ((J.lcm id).factorization l)) ∧
      ∀ j∈Finset.Ico 1 ((J.lcm id).factorization l), ExteriorNonseed n x y (f j) ∧
        2*l^(j+1)∣f j+1 ∧ (negativeIndexPrimes (J.lcm id)=∅ → 2*l^(2*((j+2)/2))∣f j+1) := by
  obtain ⟨f,inj,data⟩ := C.upper_level_payments active large four
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have nz := Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne')
  have l2 := (lp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)).symm
  refine ⟨f,inj,?_⟩
  intro j hj
  obtain ⟨one,top⟩ := Finset.mem_Ico.mp hj
  obtain ⟨mem,simple,rank,pay⟩ := data j hj
  have prime := Nat.prime_of_mem_primeFactors mem
  have powbound : l ≤ l^(j+1) := Nat.le_pow (by omega)
  have size := Nat.le_of_dvd (by omega : 0<f j+1) pay
  have big : 2<f j := by omega
  have dtwo : 2∣f j+1 := by have := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega)); omega
  have timesTwo {k : ℕ} (h : l^k∣f j+1) : 2*l^k∣f j+1 :=
    (l2.pow_right k).mul_dvd_of_dvd_of_dvd dtwo h
  have paired := timesTwo pay
  have dist := Nat.le_of_dvd (by omega : 0<f j+1) paired
  have low : 126943<f j := by omega
  obtain ⟨u,hu,du⟩ := lcm_level (j:=j) C.indexPos lp ((lp.pow_dvd_iff_le_factorization nz).mpr (Nat.succ_le_of_lt top))
  have sig := rank.2.1.trans (Nat.fib_dvd _ _ du)
  obtain ⟨b,bm,odd,supply⟩ := C.reduced_square_supplier actual hu
  have off : ¬f j∣2^(n.factorization 2)+1 := fun dv =>
    odd (simple_row_unique C.positive prime big simple C.balance bm two (sig.trans supply) dv)
  have bx := C.donorX.high
  have by' := C.donorY.high
  have outside : f j∉({3,5,7,19,31,223,607,3967,8191,19423,2*x-1,2*y-1}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  refine ⟨⟨mem,big,simple,outside,off⟩,paired,?_⟩
  intro empty
  have neg := (C.actual_binary_exception sixteen binary active large four).2.2.2.1
  have even := C.empty_fibonacci_payer_even covers empty active large four neg prime big hu sig
  rw [simple,pow_one] at even
  have lower := (lp.pow_dvd_iff_le_factorization (by omega : f j+1≠0)).mp pay
  apply timesTwo
  apply (lp.pow_dvd_iff_le_factorization (by omega : f j+1≠0)).mpr
  obtain ⟨h,hh⟩ := even
  omega

/-- The second-largest exterior nonseed is at least twice the penultimate
level's prime power minus one. With empty negative support its power rounds
up to the greatest even integer at most the top level. -/
theorem one_exterior_cutoff (covers : CoversReducedIndices I J) (actual : OnlyReducedIndices I J)
    (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    {B : ℕ} (cut : AtMostOneExteriorAbove n x y B) :
    let t := (J.lcm id).factorization l
    2*l^(t-1)≤B+1 ∧ (negativeIndexPrimes (J.lcm id)=∅ → 2*l^(2*(t/2))≤B+1) := by
  let t := (J.lcm id).factorization l
  have ht : 4≤t := four
  obtain ⟨f,inj,cert⟩ := C.upper_exterior_family covers actual two sixteen binary active large four
  have h1 : t-2∈Finset.Ico 1 t := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have h2 : t-1∈Finset.Ico 1 t := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have a := cert _ h1
  have b := cert _ h2
  have diff : f (t-2)≠f (t-1) := fun eq => by have := inj h1 h2 eq; omega
  have one : f (t-2)≤B ∨ f (t-1)≤B := by
    by_contra! both
    exact diff (cut _ _ a.1 b.1 both.1 both.2)
  have bound {k : ℕ} (d1 : 2*l^k∣f (t-2)+1) (d2 : 2*l^k∣f (t-1)+1) :
      2*l^k≤B+1 := by
    have e1 := Nat.le_of_dvd (by omega : 0<f (t-2)+1) d1
    have e2 := Nat.le_of_dvd (by omega : 0<f (t-1)+1) d2
    omega
  constructor
  · refine bound ?_ ?_
    · simpa only [show t-2+1=t-1 by omega] using a.2.1
    · exact (Nat.mul_dvd_mul_left 2 (pow_dvd_pow l (by omega : t-1≤t-1+1))).trans b.2.1
  · intro empty
    refine bound ?_ ?_
    · simpa only [show t-2+2=t by omega] using a.2.2 empty
    · exact (Nat.mul_dvd_mul_left 2 (pow_dvd_pow l (by omega : 2*(t/2)≤2*((t-1+2)/2)))).trans (b.2.2 empty)

omit C in
/-- The three allowed residue classes and the dyadic congruence exclude all
primes below 155189249. The seven surviving smaller candidates have explicit
proper factors. -/
theorem exceptional_prime_numerical_lower {l : ℕ} (lp : l.Prime) (large : 63472<l)
    (dyadic : 4194304∣l-1) (res : l%960∈({257,449,833}:Finset ℕ)) : 155189249≤l := by
  obtain ⟨k,hk⟩ := dyadic
  have eq : l=4194304*k+1 := by omega
  by_contra! small
  have lim : k<37 := by omega
  have table : ∀ j : Fin 37, (4194304*j.val+1)%960∈({257,449,833}:Finset ℕ) →
      97∣4194304*j.val+1 ∨ 37∣4194304*j.val+1 ∨ 17∣4194304*j.val+1 ∨
      11∣4194304*j.val+1 ∨ 13∣4194304*j.val+1 ∨ 3907∣4194304*j.val+1 ∨
      9871∣4194304*j.val+1 := by decide +kernel
  have dv := table ⟨k,lim⟩ (eq ▸ res)
  change 97∣4194304*k+1 ∨ 37∣4194304*k+1 ∨ 17∣4194304*k+1 ∨
    11∣4194304*k+1 ∨ 13∣4194304*k+1 ∨ 3907∣4194304*k+1 ∨ 9871∣4194304*k+1 at dv
  rw [←eq] at dv
  rcases dv with h|h|h|h|h|h|h <;> have := lp.eq_one_or_self_of_dvd _ h <;> omega

/-- At the one-exception cutoff 2^floor(a^(1/59)), a 27-pair fourth-power
candidate has a≥83^59. With empty negative-index support it has a≥110^59. -/
theorem one_large_exterior_exponent_lower (covers : CoversReducedIndices I J)
    (actual : OnlyReducedIndices I J) (two : 2∈n.primeFactors) (sixteen : 16∣n.factorization 2)
    (binary : BinaryWitness S (n.factorization 2)) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (budget : (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000)
    (cut : AtMostOneExteriorAbove n x y (2^(Nat.nthRoot 59 (n.factorization 2)))) :
    83^59≤n.factorization 2 ∧ (negativeIndexPrimes (J.lcm id)=∅ → 110^59≤n.factorization 2) := by
  let L := Nat.nthRoot 59 (n.factorization 2)
  let t := (J.lcm id).factorization l
  have dy := (C.actual_large_binary_layer two sixteen binary active large four budget).2.2
  have res := (C.actual_binary_exception sixteen binary active large four).2.2.2.2.2
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have base := exceptional_prime_numerical_lower lp large dy res
  obtain ⟨general,improved⟩ := C.one_exterior_cutoff covers actual two sixteen binary active large four cut
  change 2*l^(t-1) ≤ 2^L+1 at general
  have ht : 4≤t := four
  constructor
  · apply (Nat.le_nthRoot_iff (by decide : 59≠0)).mp
    change 83≤L
    by_contra! low
    have ceiling := Nat.pow_le_pow_right (by decide : 0<2) (show L≤82 by omega)
    have floor := (Nat.pow_le_pow_left base 3).trans (Nat.pow_le_pow_right lp.pos (show 3≤t-1 by omega))
    have no : 2*155189249^3 > 2^82+1 := by decide
    omega
  · intro empty
    apply (Nat.le_nthRoot_iff (by decide : 59≠0)).mp
    change 110≤L
    by_contra! low
    have ex := improved empty
    change 2*l^(2*(t/2))≤2^L+1 at ex
    have ceiling := Nat.pow_le_pow_right (by decide : 0<2) (show L≤109 by omega)
    have floor := (Nat.pow_le_pow_left base 4).trans (Nat.pow_le_pow_right lp.pos (show 4≤2*(t/2) by omega))
    have no : 2*155189249^4 > 2^109+1 := by decide
    omega

end MaxPairFamily
end FibonacciPairReservations
