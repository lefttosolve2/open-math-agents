import Research.FibonacciNegativeUpperLevels

namespace FibonacciPairReservations

open FibonacciInertPayments FibonacciQuarticDirections FibonacciRecipientPacking

/-- The extremal specialization of the hypotheses for the pair and multiplicity bounds. -/
structure MaxPairFamily (n x y : ℕ) (I J S : Finset ℕ) : Prop where
  positive : 0 < n
  branch : ∀ i ∈ I, i % 90 = 89
  pairPrimes : ∀ i ∈ I, i.Prime ∧ (i + 2).Prime
  count : I.card = 27
  donorX : BoundedDonor x
  donorY : BoundedDonor y
  distinct : x ≠ y
  indexPos : ∀ u ∈ J, 0 < u
  indexOdd : ∀ u ∈ J, u % 2 = 1
  indexNotFive : ∀ u ∈ J, u % 5 ≠ 0
  three : n.factorization 3 = 1
  five : n.factorization 5 = 1
  nineteen : n.factorization 19 = 1
  balance : (∏ b ∈ n.primeFactors, (b ^ (n.factorization b) + 1)) = 2 * n
  rows : ∀ b : ℕ, b.Prime → (∃ u ∈ J, b ∣ u.fib) → b ∈ n.primeFactors
  squares : ∀ b : ℕ, b.Prime → 2 < b → (∃ u ∈ J, b ∣ u.fib) → b % 4 = 1
  cap : S.card ≤ 57
  xMem : x ∈ S
  yMem : y ∈ S
  pairs : pairPool I ⊆ S
  exactTwo : ∀ b ∈ pairPool I, n.factorization b = 2
  repeated : ∀ b : ℕ, b.Prime → 2 < b → 2 ≤ n.factorization b → b ∈ S

namespace MaxPairFamily

variable {n x y : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)

include C

private theorem saturation {b : ℕ} (bp : b.Prime) (sig : ∃ u ∈ J, b ∣ u.fib)
    (res : b % 3 = 2 ∨ b % 5 = 4) : Even (n.factorization b) := by
  obtain ⟨u, hu, hd⟩ := sig
  exact saturated_rows C.positive (C.indexOdd u hu) (C.indexOdd u hu)
    (C.indexNotFive u hu) (C.indexNotFive u hu) C.three C.five C.nineteen C.balance
    (fun q hq h => C.rows q hq ⟨u, hu, h.elim id id⟩) bp (Or.inl hd) res

/-- The large fourth-power prime occupies the unique unreserved repeated slot. -/
theorem unique_unreserved {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472 < l) (four : 4 ≤ (J.lcm id).factorization l) :
    S \ insert x (insert y (pairPool I)) = {l} := by
  classical
  let E := S \ insert x (insert y (pairPool I))
  obtain ⟨_, excess, _⟩ := pair_count_and_global_excess C.positive I J C.branch C.pairPrimes
    C.donorX C.donorY C.distinct C.indexPos C.indexOdd C.indexNotFive C.three C.five C.nineteen
    C.balance C.rows C.squares S C.cap C.xMem C.yMem C.pairs C.repeated
  obtain ⟨size, _, outside⟩ := max_pairs_concentration I S C.branch C.count C.donorX C.donorY
    C.distinct C.cap C.xMem C.yMem C.pairs C.exactTwo (by
      intro b hb h
      obtain ⟨pf, big, _⟩ := Finset.mem_filter.mp hb
      exact C.repeated b (Nat.prime_of_mem_primeFactors pf) (by omega) h) excess
  have mem : l ∈ E := by
    by_contra h
    have term := Finset.single_le_sum (f := fun q : ℕ => (J.lcm id).factorization q - 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨active, large, h⟩ :
        l ∈ (activeIndexPrimes (J.lcm id)).filter (fun q => 63472 < q ∧ q ∉ E))
    change (∑ q ∈ (activeIndexPrimes (J.lcm id)).filter (fun q => 63472 < q ∧ q ∉ E),
      ((J.lcm id).factorization q - 2)) ≤ 1 at outside
    omega
  change E = {l}
  exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr mem) (by simpa [E] using size) |>.symm

/-- Every primitive prime of each upper layer of the exceptional prime is simple in the candidate. -/
theorem upper_row_simple {l b j : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472 < l) (four : 4 ≤ (J.lcm id).factorization l)
    (level : j+2 ≤ (J.lcm id).factorization l) (bp : b.Prime) (big : 2 < b)
    (rank : PrimitiveAt b (l^(j+2))) : n.factorization b = 1 := by
  obtain ⟨pf, _, _⟩ := Finset.mem_filter.mp active
  have lp := Nat.prime_of_mem_primeFactors pf
  have nz := Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne')
  obtain ⟨u, hu, hd⟩ := lcm_level (j := j+1) C.indexPos lp ((lp.pow_dvd_iff_le_factorization nz).mpr level)
  have sig : ∃ u ∈ J, b ∣ u.fib := ⟨u, hu, rank.2.1.trans (Nat.fib_dvd _ _ hd)⟩
  have positive := bp.factorization_pos_of_dvd C.positive.ne' (Nat.dvd_of_mem_primeFactors (C.rows b bp sig))
  by_contra h
  have mem := C.repeated b bp big (by omega)
  have donor (d : BoundedDonor b) := FibonacciDonorRanks.donor_not_upper_rank d.prime lp d.child
    d.low d.high d.residue (C.squares b bp big sig) rank
  have other : b ∉ insert x (insert y (pairPool I)) := by
    intro hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact donor C.donorX
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact donor C.donorY
    exact paired_not_upper C.branch C.pairPrimes hb lp rank
  have own := Finset.mem_sdiff.mpr ⟨mem, other⟩
  rw [C.unique_unreserved active large four, Finset.mem_singleton] at own
  exact FibonacciPrimePowerLayers.prime_not_dvd_own_index lp (lp.odd_of_ne_two (by omega)) (by omega) (j+2)
    (own ▸ rank.2.1)

/-- Every level from two through the full index valuation pays into a distinct simple row. -/
theorem upper_level_payments {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472 < l) (four : 4 ≤ (J.lcm id).factorization l) :
    ∃ f : ℕ → ℕ, Set.InjOn f (Finset.Ico 1 ((J.lcm id).factorization l)) ∧
      ∀ j ∈ Finset.Ico 1 ((J.lcm id).factorization l), f j ∈ n.primeFactors ∧
        n.factorization (f j) = 1 ∧ PrimitiveAt (f j) (l^(j+1)) ∧ l^(j+1) ∣ f j+1 := by
  classical
  obtain ⟨pf, big, lo, hi⟩ := Finset.mem_filter.mp active
  have lp := Nat.prime_of_mem_primeFactors pf
  let signal (b : ℕ) := ∃ u ∈ J, b ∣ u.fib
  have witness := active_witness lp big lo hi signal (fun b bp _ h r => C.saturation bp h r)
  choose f prime gt _ rank pay using witness
  refine ⟨f, fun j _ k _ eq => ?_, ?_⟩
  · have r := rank j
    rw [eq] at r
    have eqPow := r.unique (rank k)
    have := (lp.pow_inj lp eqPow).2
    omega
  · intro j hj
    obtain ⟨one, top⟩ := Finset.mem_Ico.mp hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have simple := C.upper_row_simple active large four top (prime (k+1)) (gt (k+1)) (rank (k+1))
    have nz := Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne')
    obtain ⟨u, hu, hd⟩ := lcm_level C.indexPos lp ((lp.pow_dvd_iff_le_factorization nz).mpr top)
    have sig : signal (f (k+1)) := ⟨u, hu, (rank (k+1)).2.1.trans (Nat.fib_dvd _ _ hd)⟩
    exact ⟨C.rows _ (prime _) sig, simple, rank _, pay _ sig (by rw [simple]; decide)⟩

/-- If `t` is the index valuation, at least `2+3+⋯+t` copies of `l` divide the candidate. -/
theorem triangular_valuation {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472 < l) (four : 4 ≤ (J.lcm id).factorization l) :
    let t := (J.lcm id).factorization l
    t*(t+1) ≤ 2*(n.factorization l+1) := by
  classical
  let t := (J.lcm id).factorization l
  obtain ⟨f, injective, cert⟩ := C.upper_level_payments active large four
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have bound := paid_valuation C.positive lp (by omega) C.balance (Finset.Ico 1 t) f injective
    (fun j h => (cert j h).1) (fun j h => by rw [(cert j h).2.1]; decide) (fun j h => (cert j h).2.2.2)
  have sum (k : ℕ) : 2*(∑ j ∈ Finset.range k, (j+1)) = k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring
  have split := Finset.sum_range_add_sum_Ico (fun j : ℕ => j+1) (show 1≤t by dsimp [t]; omega)
  simp at split
  change t*(t+1) ≤ 2*(n.factorization l+1)
  rw [← sum, ← split]
  omega

/-- The first admissible exceptional level already forces nine copies of the prime. -/
theorem fourth_power_dvd_ninth {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472 < l) (four : 4 ≤ (J.lcm id).factorization l) : l^9 ∣ n := by
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  apply (lp.pow_dvd_iff_le_factorization C.positive.ne').mpr
  have ht := C.triangular_valuation active large four
  dsimp only at ht
  have prod : 4 * (4+1) ≤ (J.lcm id).factorization l * ((J.lcm id).factorization l + 1) :=
    Nat.mul_le_mul four (Nat.add_le_add_right four 1)
  omega

/-- If the exceptional prime is minus one modulo three or five, its own exponent is even. -/
theorem exceptional_even {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472 < l) (four : 4 ≤ (J.lcm id).factorization l)
    (res : l%3=2 ∨ l%5=4) : Even (n.factorization l) ∧ l^10 ∣ n := by
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have nine := (lp.pow_dvd_iff_le_factorization C.positive.ne').mp (C.fourth_power_dvd_ninth active large four)
  have mem (p : ℕ) (hp : p.Prime) (pos : 0 < n.factorization p) :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos pos.ne', C.positive.ne'⟩
  have even : Even (n.factorization l) := by
    by_contra h
    have div : l+1 ∣ l^(n.factorization l)+1 := by
      simpa only [one_pow] using (Nat.not_even_iff_odd.mp h).nat_add_dvd_pow_add_pow l 1
    rcases res with h3 | h5
    · have eq : l=5 := simple_row_unique C.positive (r:=3) (by decide) (by decide) C.three C.balance
        (mem l lp (by omega)) (mem 5 (by decide) (by rw [C.five]; decide))
        ((show 3 ∣ l+1 by omega).trans div) (by rw [C.five]; decide)
      omega
    · have eq : l=19 := simple_row_unique C.positive (r:=5) (by decide) (by decide) C.five C.balance
        (mem l lp (by omega)) (mem 19 (by decide) (by rw [C.nineteen]; decide))
        ((show 5 ∣ l+1 by omega).trans div) (by rw [C.nineteen]; decide)
      omega
  refine ⟨even, (lp.pow_dvd_iff_le_factorization C.positive.ne').mpr ?_⟩
  obtain ⟨k, hk⟩ := even
  omega

/-- At 27 pairs, the only free occurrence in a negative direction is the first at a paired rank. -/
theorem negative_occurrence_budget :
    let M := J.lcm id
    (∑ l ∈ FibonacciResidueRecipients.negativeIndexPrimes M,
      (M.factorization l - (if l ∈ pairRanks I then 1 else 0))) ≤ 1 := by
  have budget := pair_count_and_negative_unreserved C.positive I J S C.branch C.pairPrimes C.donorX
    C.donorY C.distinct C.indexPos C.three C.five C.balance C.rows C.xMem C.yMem C.pairs C.repeated
  dsimp only at budget ⊢
  have count := C.count
  have cap := C.cap
  omega

/-- Across both negative classes there are no cubes and at most one squared prime, at every size. -/
theorem negative_square_and_cube :
    let M := J.lcm id
    ((FibonacciResidueRecipients.negativeIndexPrimes M).filter (fun l => 2 ≤ M.factorization l)).card ≤ 1 ∧
      ∀ l ∈ FibonacciResidueRecipients.negativeIndexPrimes M, M.factorization l ≤ 2 :=
  negative_powers_under_one_slot (negative_budget_restrictions I C.negative_occurrence_budget).2

/-- The only possible residues of the exceptional active prime modulo forty. -/
theorem exceptional_residues {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (four : 4 ≤ (J.lcm id).factorization l) : l%40 ∈ ({7,9,17,23,31,33} : Finset ℕ) := by
  obtain ⟨pf, big, lo, hi⟩ := Finset.mem_filter.mp active
  have lp := Nat.prime_of_mem_primeFactors pf
  have neg : ¬ (l%8=3 ∨ l%8=5) := by
    intro h
    have cap := C.negative_square_and_cube.2 l (Finset.mem_filter.mpr ⟨pf,big,h⟩)
    omega
  have odd := Nat.odd_iff.mp (lp.odd_of_ne_two (by omega))
  have no5 : l%5 ≠ 0 := by
    intro e
    exact (lp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero e)).elim (by omega) (by omega)
  have all : ∀ r : Fin 40, r.val%2=1 → r.val%5≠0 → r.val≠1 → r.val≠39 →
      ¬ (r.val%8=3 ∨ r.val%8=5) → r.val ∈ ({7,9,17,23,31,33} : Finset ℕ) := by decide +kernel
  apply all ⟨l%40, Nat.mod_lt _ (by decide)⟩
  all_goals simp only [Nat.mod_mod_of_dvd l (by decide : 2 ∣ 40),Nat.mod_mod_of_dvd l (by decide : 5 ∣ 40),
    Nat.mod_mod_of_dvd l (by decide : 8 ∣ 40)]
  all_goals assumption

end MaxPairFamily
end FibonacciPairReservations
