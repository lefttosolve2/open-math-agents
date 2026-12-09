import Research.FibonacciSixteen
import Research.FermatRowRecipients
import Research.FibonacciRootDirections
import Research.FermatRowParity
import Research.FibonacciBinaryPayments

namespace FibonacciPairReservations

open FibonacciInertPayments FibonacciQuarticDirections FibonacciRecipientPacking FibonacciResidueRecipients

/-- The binary row required by the distinct-donor reduction, specialized to the
candidate's set of repeated odd primes. -/
def BinaryWitness (S : Finset ℕ) (a : ℕ) : Prop :=
  ∃ z∈S, z.Prime ∧ 2<z ∧ z%3=2 ∧ z∣2^a+1

/-- The quantified extension hypothesis of the original reduction supplies
this witness by taking the extension equal to `S`. -/
theorem binary_witness_of_extension {n a : ℕ} {S : Finset ℕ}
    (prime : ∀ z∈S, z.Prime) (large : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (cost : (∏ z∈S, ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (extension : ∀ N : Finset ℕ, S⊆N → (∀ z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏ z∈N, ((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097 →
      (∃ z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N, z%3=2 → Even (n.factorization z)) :
    BinaryWitness S a := by
  obtain ⟨z,hz,row,m⟩ := (extension S (by rfl) (fun z h => ⟨prime z h,large z h⟩) cost).1
  exact ⟨z,hz,prime z hz,by have := (large z hz).1; omega,m,row⟩

namespace MaxPairFamily

variable {n x y : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

private theorem remaining_card : (S \ insert x (insert y (pairPool I))).card ≤ 1 := by
  let B := insert x (insert y (pairPool I))
  have sub : B⊆S := Finset.insert_subset C.xMem (Finset.insert_subset C.yMem C.pairs)
  have outside (q : ℕ) (le : q≤63472) : q∉pairPool I := fun mem => (not_lt_of_ge le) (pairPool_large C.branch mem)
  have count : B.card=56 := by
    simp [B,C.distinct,outside x C.donorX.high,outside y C.donorY.high,pairPool_card I C.branch,C.count]
  have rest := Finset.card_sdiff_add_card_eq_card sub
  have cap := C.cap
  change (S \ B).card≤1
  omega

private theorem binary_outside {z a : ℕ} (zp : z.Prime) (big : 2<z) (neg : z%3=2)
    (row : z∣2^a+1) (sixteen : 16∣a) : z∉insert x (insert y (pairPool I)) := by
  have sixty := FermatRowRecipients.sixty_four_dvd zp big sixteen row
  have pairs := two_mod_three_one_sixteen_outside (I:=I) neg (by omega)
  have dx := C.donorX.residue
  have dy := C.donorY.residue
  simpa [show z≠x by omega,show z≠y by omega] using pairs

/-- The sole unreserved repeated slot is occupied by a prime from the binary row,
even when no fourth power has been specified in the reduced-index lcm. -/
theorem binary_occupies_slot {a : ℕ} (sixteen : 16∣a) (binary : BinaryWitness S a) :
    ∃ z : ℕ, S \ insert x (insert y (pairPool I)) = {z} ∧ z.Prime ∧
      z%3=2 ∧ z∣2^a+1 ∧ 64∣z-1 := by
  obtain ⟨z,mem,zp,big,neg,row⟩ := binary
  have out := C.binary_outside zp big neg row sixteen
  have one := Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨mem,out⟩)
  exact ⟨z,(Finset.eq_of_subset_of_card_le one (by simpa using C.remaining_card)).symm,zp,neg,row,
    FermatRowRecipients.sixty_four_dvd zp big sixteen row⟩

/-- Classification of the only possible large fourth-power exception under the
original binary-row hypothesis. Its candidate exponent is even. -/
theorem actual_binary_exception {a l : ℕ} (sixteen : 16∣a) (binary : BinaryWitness S a)
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l) :
    l∣2^a+1 ∧ 64∣l-1 ∧ (a.factorization 2)+2 ≤ (l-1).factorization 2 ∧ l%3=2 ∧
      Even (n.factorization l) ∧ l%960∈({257,449,833}:Finset ℕ) := by
  obtain ⟨z,eq,zp,neg,row,sixty⟩ := C.binary_occupies_slot sixteen binary
  rw [C.unique_unreserved active large four, Finset.singleton_inj] at eq
  subst z
  have gain := FermatRowRecipients.valuation_gain zp (by omega) row
  rw [if_pos (show 4∣a by omega)] at gain
  have residues := C.exceptional_residues active four
  simp only [Finset.mem_insert,Finset.mem_singleton] at residues ⊢
  exact ⟨row,sixty,gain,neg,(C.exceptional_even active large four (Or.inl neg)).1,by omega⟩

/-- If negative directions occur, the reduced root is also a divisor of the
odd part of the exceptional prime's predecessor or of its successor. -/
theorem actual_root_directions {a l : ℕ} (sixteen : 16∣a) (binary : BinaryWitness S a)
    (covers : CoversReducedIndices I J) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (hne : (negativeIndexPrimes (J.lcm id)).Nonempty) :
    let q := (negativeIndexPrimes (J.lcm id)).min' hne
    PrimitiveAt l q ∧ ((l%960=449 ∧ 64*q∣l-1) ∨ ((l%960=257 ∨ l%960=833) ∧ 6*q∣l+1)) := by
  let A := negativeIndexPrimes (J.lcm id)
  let q := A.min' hne
  have hq : q∈A := Finset.min'_mem A hne
  obtain ⟨pf,big,_⟩ := Finset.mem_filter.mp hq
  have qp := Nat.prime_of_mem_primeFactors pf
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  obtain ⟨_,sixty,_,_,_,res⟩ := C.actual_binary_exception sixteen binary active large four
  simp only [Finset.mem_insert,Finset.mem_singleton] at res
  obtain ⟨rank,sign⟩ := C.least_negative_rank_directions covers active large four hne
  refine ⟨rank,?_⟩
  rcases sign with ⟨split,_⟩|⟨cl,div⟩
  · have d := FibonacciSplitRanks.odd_split_rank_dvd_div_two_pow lp (by omega) (Or.inr (by omega))
      (qp.odd_of_ne_two (by omega)) rank (e:=6) sixty
    exact Or.inl ⟨by omega,by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd (show 2^6∣l-1 from sixty)).mp d⟩
  · exact Or.inr ⟨by omega,div⟩

/-- Every negative-modulo-three prime factor of the actual binary row is repeated,
since the simple row at five already supplies the candidate's one factor of three. -/
theorem negative_binary_prime_unique {l : ℕ} (two : 2∈n.primeFactors)
    (sixteen : 16∣n.factorization 2) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    {p : ℕ} (hp : p.Prime) (dvd : p∣2^(n.factorization 2)+1) (neg : p%3=2) : p=l := by
  have pos := Nat.prime_two.factorization_pos_of_dvd C.positive.ne' (Nat.dvd_of_mem_primeFactors two)
  have odd : ¬2∣2^(n.factorization 2)+1 := by
    have := dvd_pow_self 2 (show n.factorization 2≠0 by omega)
    omega
  have neTwo : p≠2 := fun eq => odd (eq ▸ dvd)
  have pb : 2<p := lt_of_le_of_ne hp.two_le neTwo.symm
  have sixty := FermatRowRecipients.sixty_four_dvd hp pb sixteen dvd
  let row (b : ℕ) := b^(n.factorization b)+1
  have total : row 2 ∣ 2*n := C.balance ▸ Finset.dvd_prod_of_mem row two
  have divides := hp.dvd_mul.mp (dvd.trans total)
  have pn := divides.resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  have mem := Nat.mem_primeFactors.mpr ⟨hp,pn,C.positive.ne'⟩
  have even : Even (n.factorization p) := by
    by_contra h
    have div : p+1∣p^(n.factorization p)+1 := by
      simpa only [one_pow] using (Nat.not_even_iff_odd.mp h).nat_add_dvd_pow_add_pow p 1
    have five : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,Nat.dvd_of_factorization_pos (by rw [C.five]; decide), C.positive.ne'⟩
    have eq : p=5 := simple_row_unique C.positive (r:=3) (by decide) (by decide) C.three C.balance mem five
      ((show 3∣p+1 by omega).trans div) (by rw [C.five]; decide)
    omega
  have v := hp.factorization_pos_of_dvd C.positive.ne' pn
  have s := C.repeated p hp pb (by obtain ⟨k,hk⟩ := even; omega)
  have inside := Finset.mem_sdiff.mpr ⟨s,C.binary_outside hp pb neg dvd sixteen⟩
  simpa only [C.unique_unreserved active large four,Finset.mem_singleton] using inside

/-- The only negative prime of the binary row has odd valuation there, although
its total valuation in the candidate is even. A different odd-base row also pays oddly. -/
theorem actual_binary_parity {l : ℕ} (two : 2∈n.primeFactors)
    (sixteen : 16∣n.factorization 2) (binary : BinaryWitness S (n.factorization 2))
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l) :
    Odd ((2^(n.factorization 2)+1).factorization l) ∧
      ∃ b∈n.primeFactors, b≠2 ∧ b≠l ∧ Odd ((b^(n.factorization b)+1).factorization l) := by
  obtain ⟨row,_,_,neg,even,_⟩ := C.actual_binary_exception sixteen binary active large four
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have odd := FermatRowRecipients.binary_unique_negative_odd (by exact Nat.even_iff.mpr (by omega)) lp neg row
    (fun _ hp div r => C.negative_binary_prime_unique two sixteen active large four hp div r)
  exact ⟨odd,FermatRowRecipients.odd_other_row C.positive lp (by omega) two C.balance even odd⟩

/-- In the actual 27-pair branch, the binary row supplies an additional disjoint
valuation contribution, and the quartic class has even total exponent. -/
theorem actual_binary_payments {l : ℕ} (two : 2∈n.primeFactors)
    (sixteen : 16∣n.factorization 2) (binary : BinaryWitness S (n.factorization 2))
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l) :
    let t := (J.lcm id).factorization l
    t*(t+1) ≤ 2*n.factorization l ∧ (l%960=449 → (∀ u∈J, u.fib∣2*n) →
      t*(t+1) ≤ n.factorization l ∧ l^20∣n) := by
  obtain ⟨row,_,_,_,even,_⟩ := C.actual_binary_exception sixteen binary active large four
  refine ⟨C.binary_single_triangular active large four two row,?_⟩
  intro residue full
  have quartic : l%20=9 ∨ l%20=11 := by omega
  exact ⟨C.binary_double_even_triangular active large four two row even quartic full,
    C.binary_twentieth_power active large four two row even quartic full⟩

end MaxPairFamily
end FibonacciPairReservations
