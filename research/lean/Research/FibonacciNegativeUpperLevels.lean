import Research.FibonacciPairMultiplicity

namespace FibonacciPairReservations

open FibonacciRecipientPacking FibonacciResidueRecipients FibonacciQuarticDirections

/-- Each level above a prime-dependent reservation in a negative index direction
requires a distinct recipient. -/
theorem negative_unreserved_level_budget {M : ℕ} (pos : 0 < M) (E : Finset ℕ) (reserved : ℕ → ℕ)
    (paid : ∀ l j b : ℕ, l.Prime → 5 < l → l^(j+reserved l+1) ∣ M → b.Prime → 2 < b → b%3=2 →
      PrimitiveAt b (l^(j+reserved l+1)) → b ∈ E) :
    (∑ l ∈ negativeIndexPrimes M, (M.factorization l-reserved l)) ≤ E.card := by
  classical
  let A := (negativeIndexPrimes M).sigma (fun l => Finset.range (M.factorization l-reserved l))
  have data (a : A) : a.val.1.Prime ∧ 5 < a.val.1 ∧ (a.val.1%8=3 ∨ a.val.1%8=5) ∧
      a.val.1^(a.val.2+reserved a.val.1+1) ∣ M := by
    obtain ⟨hl,hj⟩ := Finset.mem_sigma.mp a.property
    obtain ⟨pf,big,neg⟩ := Finset.mem_filter.mp hl
    have prime := Nat.prime_of_mem_primeFactors pf
    have lim := Finset.mem_range.mp hj
    exact ⟨prime,big,neg,(prime.pow_dvd_iff_le_factorization pos.ne').mpr (by omega)⟩
  have witness (a : A) : ∃ b ∈ E, PrimitiveAt b (a.val.1^(a.val.2+reserved a.val.1+1)) := by
    obtain ⟨lp,big,neg,dv⟩ := data a
    obtain ⟨b,bp,large,res,pr⟩ := negative_primitive lp big neg (a.val.2+reserved a.val.1)
    exact ⟨b,paid _ _ b lp big dv bp large res pr,pr⟩
  let f (a : A) : E := ⟨(witness a).choose,(witness a).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro a b eq
    have same := congrArg Subtype.val eq
    change (witness a).choose = (witness b).choose at same
    have first := (witness a).choose_spec.2
    rw [same] at first
    have val := (data a).1.pow_inj (data b).1 (first.unique (witness b).choose_spec.2)
    have exponents := val.2
    rw [val.1] at exponents
    exact Subtype.ext (Sigma.ext val.1 (heq_of_eq (by omega)))
  simpa [A,Finset.card_sigma] using Fintype.card_le_of_injective f inj

/-- A negative primitive recipient above rank five has even exponent whenever
5 already accounts for the simple factor 3 in the unitary product. -/
theorem negative_primitive_even {n b r : ℕ} (hn : 0<n)
    (small3 : n.factorization 3=1) (small5 : n.factorization 5=1)
    (balance : (∏ q ∈ n.primeFactors, (q^(n.factorization q)+1)) = 2*n)
    (mem : b∈n.primeFactors) (negative : b%3=2) (large : 5<r) (pr : PrimitiveAt b r) :
    Even (n.factorization b) := by
  by_contra he
  have dvd : b+1 ∣ b^(n.factorization b)+1 := by
    simpa only [one_pow] using (Nat.not_even_iff_odd.mp he).nat_add_dvd_pow_add_pow b 1
  have five : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,Nat.dvd_of_factorization_pos (by omega),hn.ne'⟩
  have eq := simple_row_unique hn (r:=3) (by decide) (by decide) small3 balance mem five
    ((show 3 ∣ b+1 by omega).trans dvd) (by rw [small5]; decide)
  subst b
  exact pr.2.2 5 (by decide) large (by decide)

/-- The two prime Fibonacci ranks associated with each reciprocal pair. -/
def pairRanks (I : Finset ℕ) : Finset ℕ := I ∪ I.image (fun i => i+2)

theorem paired_rank_mem {I : Finset ℕ} (branch : ∀ i∈I,i%90=89) {b : ℕ} (pair : b∈pairPool I) :
    ∃ r∈pairRanks I, PrimitiveAt b r := by
  rcases Finset.mem_union.mp pair with left|right
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp left
    exact ⟨i,Finset.mem_union_left _ hi,fibonacci_own_rank (by have := branch i hi; omega)⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp right
    exact ⟨i+2,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),
      fibonacci_own_rank (by have := branch i hi; omega)⟩

/-- All negative layers, except for a first occurrence at an actual paired rank,
share the places left after reserving the reciprocal pairs and both donors. -/
theorem pair_count_and_negative_unreserved {n x y : ℕ} (hn : 0<n) (I J S : Finset ℕ)
    (branch : ∀ i∈I,i%90=89) (primes : ∀ i∈I,i.Prime ∧ (i+2).Prime)
    (dx : BoundedDonor x) (dy : BoundedDonor y) (distinct : x≠y)
    (pos : ∀ u∈J,0<u) (small3 : n.factorization 3=1) (small5 : n.factorization 5=1)
    (balance : (∏ q ∈ n.primeFactors, (q^(n.factorization q)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (∃ u∈J,b∣u.fib) → b∈n.primeFactors)
    (xm : x∈S) (ym : y∈S) (pairs : pairPool I ⊆ S)
    (repeated : ∀ b : ℕ, b.Prime → 2<b → 2≤n.factorization b → b∈S) :
    let M := J.lcm id
    (∑ l ∈ negativeIndexPrimes M, (M.factorization l-(if l∈pairRanks I then 1 else 0))) + 2*I.card + 2 ≤ S.card := by
  classical
  let B := insert x (insert y (pairPool I))
  have sub : B ⊆ S := Finset.insert_subset xm (Finset.insert_subset ym pairs)
  have away (q : ℕ) (hq : q≤63472) : q∉pairPool I := fun h => (not_lt_of_ge hq) (pairPool_large branch h)
  have count : B.card = 2*I.card+2 := by
    simp [B,distinct,away x dx.high,away y dy.high,pairPool_card I branch]
  have mp : 0 < J.lcm id := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun u hu => (pos u hu).ne'))
  let base (l : ℕ) := if l∈pairRanks I then 1 else 0
  have budget := negative_unreserved_level_budget mp (S \ B) base (by
    intro l j b lp llarge power bp big neg pr
    obtain ⟨u,hu,dvd⟩ := lcm_level (j:=j+base l) pos lp power
    have mem := rows b bp ⟨u,hu,pr.2.1.trans (Nat.fib_dvd _ _ dvd)⟩
    have expo := bp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors mem)
    have large : 5 < l^(j+base l+1) := llarge.trans_le
      (by simpa using Nat.pow_le_pow_right lp.pos (by omega : 1 ≤ j+base l+1))
    have even := negative_primitive_even hn small3 small5 balance mem neg large pr
    refine Finset.mem_sdiff.mpr ⟨repeated b bp big (by obtain ⟨z,hz⟩ := even; omega),?_⟩
    intro hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · have := dx.residue; omega
    rcases Finset.mem_insert.mp h with rfl | pair
    · have := dy.residue; omega
    by_cases first : j+base l=0
    · obtain ⟨r,hr,same⟩ := paired_rank_mem branch pair
      have eq := pr.unique same
      rw [first] at eq
      simp only [zero_add,pow_one] at eq
      have memR : l∈pairRanks I := eq.symm ▸ hr
      simp [base,memR] at first
    · apply paired_not_upper (j:=j+base l-1) branch primes pair lp
      convert pr using 1
      congr 1
      omega)
  have remain := Finset.card_sdiff_add_card_eq_card sub
  dsimp only [base] at budget
  dsimp only
  omega

/-- A simple second-rank layer cannot lie over a prime which reverses the
nonzero Fibonacci residues modulo three. -/
theorem simple_second_rank_mod_eight {n l : ℕ} (lp : l.Prime) (big : 5<l)
    (simple : ∀ b : ℕ, b.Prime → 2 < b → PrimitiveAt b (l^2) → n.factorization b = 1)
    (even : ∀ b : ℕ, b.Prime → 2 < b → b%3=2 → PrimitiveAt b (l^2) → Even (n.factorization b)) :
    l%8 = 1 ∨ l%8 = 7 := by
  have odd := Nat.odd_iff.mp (lp.odd_of_ne_two (by omega))
  by_contra bad
  obtain ⟨b,bp,large,res,pr⟩ := negative_primitive lp big (by omega) 1
  obtain ⟨k,hk⟩ := even b bp large res pr
  have one := simple b bp large pr
  omega

/-- Every negative occurrence outside the paired ranks, and every second or
later negative occurrence anywhere, contributes to the same budget. -/
theorem negative_budget_restrictions (I : Finset ℕ) {M : ℕ} {k : ℕ}
    (budget : (∑ l ∈ negativeIndexPrimes M, (M.factorization l-(if l∈pairRanks I then 1 else 0))) ≤ k) :
    (∑ l ∈ (negativeIndexPrimes M) \ pairRanks I, M.factorization l) ≤ k ∧
    (∑ l ∈ negativeIndexPrimes M, (M.factorization l-1)) ≤ k := by
  classical
  constructor
  · apply le_trans _ budget
    calc
      _ = ∑ l ∈ (negativeIndexPrimes M) \ pairRanks I,
          (M.factorization l-(if l∈pairRanks I then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [(Finset.mem_sdiff.mp hl).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by intros; omega)
  · apply le_trans _ budget
    apply Finset.sum_le_sum
    intro l _
    split_ifs <;> omega

/-- Outside the two possible residues of a paired rank, every occurrence of
a negative index prime is charged, including the first. -/
theorem negative_nonpair_residue_budget (I : Finset ℕ) (branch : ∀ i∈I,i%90=89) {M k : ℕ}
    (budget : (∑ l ∈ (negativeIndexPrimes M) \ pairRanks I, M.factorization l) ≤ k) :
    (∑ l ∈ (negativeIndexPrimes M).filter (fun l => l%90≠89 ∧ l%90≠1), M.factorization l) ≤ k := by
  classical
  apply le_trans _ budget
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
  intro l hl
  obtain ⟨mem,left,right⟩ := Finset.mem_filter.mp hl
  refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
  intro hr
  rcases Finset.mem_union.mp hr with lo|hi
  · exact left (branch l lo)
  · obtain ⟨i,member,rfl⟩ := Finset.mem_image.mp hi
    have := branch i member
    omega

/-- With one free base, at most one negative-class index prime may occur
squared, and no such prime may occur cubed. -/
theorem negative_powers_under_one_slot {M : ℕ}
    (budget : (∑ l ∈ negativeIndexPrimes M, (M.factorization l-1)) ≤ 1) :
    ((negativeIndexPrimes M).filter (fun l => 2 ≤ M.factorization l)).card ≤ 1 ∧
      ∀ l ∈ negativeIndexPrimes M, M.factorization l ≤ 2 := by
  classical
  constructor
  · calc
      _ = ∑ _l ∈ (negativeIndexPrimes M).filter (fun l => 2 ≤ M.factorization l), 1 := by simp
      _ ≤ ∑ l ∈ (negativeIndexPrimes M).filter (fun l => 2 ≤ M.factorization l), (M.factorization l-1) :=
        Finset.sum_le_sum (fun _ hl => by have := (Finset.mem_filter.mp hl).2; omega)
      _ ≤ ∑ l ∈ negativeIndexPrimes M, (M.factorization l-1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
      _ ≤ 1 := budget
  · intro l hl
    have single := Finset.single_le_sum (f:=fun l => M.factorization l-1)
      (fun _ _ => Nat.zero_le _) hl
    omega

end FibonacciPairReservations
