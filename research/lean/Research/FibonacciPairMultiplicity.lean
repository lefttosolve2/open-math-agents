import Research.FibonacciUpperLevels
import Research.FibonacciDonorRanks

namespace FibonacciPairReservations

open FibonacciInertPayments FibonacciQuarticDirections FibonacciRecipientPacking

/-- The bounded donors lie outside every reciprocal-square pair even at the
least permitted index. -/
theorem pairPool_large {I : Finset ℕ} (branch : ∀ i∈I,i%90=89) {b : ℕ} (hb : b∈pairPool I) :
    63472<b := by
  have low : 63472<Nat.fib 89 := by rw [←Nat.fastFib_eq]; decide +kernel
  rcases Finset.mem_union.mp hb with left|right
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp left
    have bound : 89 ≤ i := by have := Nat.mod_le i 90; rw [branch i hi] at this; exact this
    exact low.trans_le (Nat.fib_mono bound)
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp right
    have bound : 89 ≤ i+2 := by have := Nat.mod_le i 90; rw [branch i hi] at this; omega
    exact low.trans_le (Nat.fib_mono bound)

structure BoundedDonor (q : ℕ) : Prop where
  prime : q.Prime
  child : (2*q-1).Prime
  low : 41249≤q
  high : q≤63472
  residue : q%3=1

/-- For m distinct reciprocal-square pairs in one full-branch candidate, all
higher levels of active index primes absent or simple in the candidate share
at most 55−2m slots. The maximum possible pair count under these assumptions
is 27; at that count at most one higher occurrence remains. -/
theorem pair_count_and_high_multiplicity {n x y : ℕ} (hn : 0<n) (I J : Finset ℕ)
    (branch : ∀ i∈I,i%90=89) (primes : ∀ i∈I,i.Prime ∧ (i+2).Prime)
    (dx : BoundedDonor x) (dy : BoundedDonor y) (distinct : x≠y)
    (pos : ∀ u∈J, 0<u) (odd : ∀ u∈J, u%2=1) (no5 : ∀ u∈J, u%5≠0)
    (small3 : n.factorization 3=1) (small5 : n.factorization 5=1)
    (small19 : n.factorization 19=1)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (∃ u∈J,b∣u.fib) → b∈n.primeFactors)
    (squares : ∀ b : ℕ, b.Prime → 2<b → (∃u∈J,b∣u.fib) → b%4=1)
    (S : Finset ℕ) (cap : S.card≤57) (xm : x∈S) (ym : y∈S) (pairs : pairPool I ⊆ S)
    (repeated : ∀ b : ℕ, b.Prime → 2<b → 2≤n.factorization b → b∈S) :
    let M := J.lcm id
    let L := (activeIndexPrimes M).filter (fun l => n.factorization l≤1)
    I.card≤27 ∧ (∑ l∈L, (M.factorization l-1)) + 2*I.card ≤ 55 ∧
      (I.card=27 → (∑ l∈L,(M.factorization l-1)) ≤ 1) := by
  classical
  let B := insert x (insert y (pairPool I))
  have sub : B⊆S := Finset.insert_subset xm (Finset.insert_subset ym pairs)
  have outside (q : ℕ) (hq : q≤63472) : q∉pairPool I := fun h => (not_lt_of_ge hq) (pairPool_large branch h)
  have cB : B.card=2*I.card+2 := by simp [B,distinct,outside x dx.high,outside y dy.high,pairPool_card I branch]
  have full : B.card≤57 := (Finset.card_le_card sub).trans cap
  have saturation (b : ℕ) (bp : b.Prime) (_ : 2<b) (sig : ∃u∈J,b∣u.fib) (res : b%3=2 ∨ b%5=4) :
      Even (n.factorization b) := by
    obtain ⟨u,hu,hp⟩ := sig
    exact saturated_rows hn (odd u hu) (odd u hu) (no5 u hu) (no5 u hu) small3 small5 small19
      balance (fun q qp hd => rows q qp ⟨u,hu,hd.elim id id⟩) bp (Or.inl hp) res
  have count := upper_level_count hn J pos balance rows saturation S B cap sub repeated (by
    intro b hb l j lp sig
    have forbid (d : BoundedDonor b) := FibonacciDonorRanks.donor_not_upper_rank (j:=j) d.prime lp
      d.child d.low d.high d.residue (squares b d.prime (by have := d.low; omega) sig)
    rcases Finset.mem_insert.mp hb with rfl|others
    · exact forbid dx
    rcases Finset.mem_insert.mp others with rfl|paired
    · exact forbid dy
    · exact paired_not_upper branch primes paired lp)
  dsimp only at count ⊢
  omega


/-- Away from 29 modulo forty and the two bounded donors, every squared
active index needs one place as a higher-level witness or one place as a
repeated index base. At 27 pairs these two counts total at most two. -/
theorem squared_outside_pair_class {n M x y : ℕ} (I S : Finset ℕ)
    (branch : ∀ i∈I,i%90=89) (dx : BoundedDonor x) (dy : BoundedDonor y) (ne : x≠y)
    (cap : S.card≤57) (xm : x∈S) (ym : y∈S) (pairs : pairPool I⊆S)
    (repeated : ∀ l∈activeIndexPrimes M, 2≤n.factorization l → l∈S)
    (high : (∑ l∈(activeIndexPrimes M).filter (fun l => n.factorization l≤1),
      (M.factorization l-1))+2*I.card ≤ 55) :
    ((activeIndexPrimes M).filter (fun l =>
      l%40≠29 ∧ l≠x ∧ l≠y ∧ 2≤M.factorization l)).card + 4*I.card ≤ 110 := by
  classical
  let reserved := insert x (insert y (pairPool I))
  let simple := (activeIndexPrimes M).filter (fun l => n.factorization l≤1)
  let highSimple := simple.filter (fun l => 2≤M.factorization l)
  have sub : reserved⊆S := Finset.insert_subset xm (Finset.insert_subset ym pairs)
  have outside (q : ℕ) (h : q≤63472) : q∉pairPool I := fun both => (not_lt_of_ge h) (pairPool_large branch both)
  have size : reserved.card=2*I.card+2 := by
    simp [reserved,ne,outside x dx.high,outside y dy.high,pairPool_card I branch]
  have one : highSimple.card ≤ ∑ l∈highSimple,(M.factorization l-1) := by
    simpa using (Finset.sum_le_sum (s:=highSimple) (fun l hl =>
      show 1≤M.factorization l-1 by have := (Finset.mem_filter.mp hl).2; omega))
  have bounded := one.trans (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun l => M.factorization l-1)
    (show highSimple⊆simple from Finset.filter_subset _ _) (by intros; omega))
  let Q := (activeIndexPrimes M).filter (fun l => l%40≠29 ∧ l≠x ∧ l≠y ∧ 2≤M.factorization l)
  have all : Q ⊆ highSimple ∪ (S \ reserved) := by
    intro l hl
    obtain ⟨active,res,nx,ny,twice⟩ := Finset.mem_filter.mp hl
    by_cases rep : 2≤n.factorization l
    · have no1 := (Finset.mem_filter.mp active).2.2.1
      have no : l∉pairPool I := fun inside => by have := pairPool_values_forty branch inside; omega
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨repeated l active rep,by simp [reserved,nx,ny,no]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨active,by omega⟩,twice⟩)
  have count := (Finset.card_le_card all).trans (Finset.card_union_le ..)
  have remaining := Finset.card_sdiff_add_card_eq_card sub
  change Q.card+4*I.card ≤ 110
  change (∑ l∈simple,(M.factorization l-1)) + 2*I.card ≤ 55 at high
  omega

end FibonacciPairReservations
#print axioms FibonacciPairReservations.pair_count_and_high_multiplicity
#print axioms FibonacciPairReservations.squared_outside_pair_class
