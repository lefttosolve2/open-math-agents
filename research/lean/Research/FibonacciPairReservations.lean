import Research.FibonacciFamilyQuotient

namespace FibonacciPairReservations

open FibonacciInertPayments FibonacciQuarticDirections FibonacciRecipientPacking

private theorem fib_twelve (n : ℕ) : (n+12).fib % 8 = n.fib % 8 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    rw [show (n+2)+12 = (n+12)+2 by omega, Nat.fib_add_two (n:=n+12), Nat.fib_add_two (n:=n),
      Nat.add_mod, a, show n+12+1=n+1+12 by omega,b,← Nat.add_mod]

private theorem fib_period (n : ℕ) : n.fib%8=(n%12).fib%8 := by
  have rem (k r : ℕ) : (12*k+r).fib%8=r.fib%8 := by
    induction k with
    | zero => simp
    | succ k ih => rw [show 12*(k+1)+r=12*k+r+12 by omega,fib_twelve,ih]
  conv_lhs => rw [show n=12*(n/12)+n%12 by omega]
  exact rem ..

/-- Neither base in a reciprocal pair is inert modulo 5, at any index size. -/
theorem pair_values_split {i : ℕ} (branch : i%90=89) :
    (i.fib%5=1 ∧ (i+2).fib%5=1) ∨ (i.fib%5=4 ∧ (i+2).fib%5=4) := by
  have odd : i%2=1 := by omega
  have res : i%5=4 := by omega
  rw [fibonacci_quartic odd,fibonacci_quartic (n:=i+2) (by omega)]
  split_ifs <;> omega

/-- Both prime bases in a pair have the same residue modulo forty, either
one or twenty-nine. -/
theorem pair_values_forty {i : ℕ} (branch : i%90=89) :
    (i.fib%40=1 ∧ (i+2).fib%40=1) ∨ (i.fib%40=29 ∧ (i+2).fib%40=29) := by
  have f5 := fibonacci_quartic (n:=i) (by omega)
  have t5 := fibonacci_quartic (n:=i+2) (by omega)
  have f8 := fib_period i
  have t8 := fib_period (i+2)
  have split : i%12=5 ∨ i%12=11 := by omega
  rcases split with x|x
  · rw [x] at f8
    rw [show (i+2)%12=7 by omega] at t8
    norm_num at f8 t8
    split_ifs at f5 t5 <;> omega
  · rw [x] at f8
    rw [show (i+2)%12=1 by omega] at t8
    norm_num at f8 t8
    split_ifs at f5 t5 <;> omega

/-- At seven modulo eight both Fibonacci ranks and both paired bases lie
outside the fourteen active classes. -/
theorem pair_outside_forty {i : ℕ} (branch : i%90=89) (seven : i%8=7) :
    i%40=39 ∧ (i+2)%40=1 ∧ i.fib%40=1 ∧ (i+2).fib%40=1 := by
  have i12 : i%12=11 := by omega
  have j12 : (i+2)%12=1 := by omega
  have f8 : i.fib%8=1 := by rw [fib_period,i12]; decide
  have t8 : (i+2).fib%8=1 := by rw [fib_period,j12]; decide
  have f5 : i.fib%5=1 := by rw [fibonacci_quartic (by omega : i%2=1)]; split_ifs <;> omega
  have t5 : (i+2).fib%5=1 := by rw [fibonacci_quartic (by omega : (i+2)%2=1)]; split_ifs <;> omega
  omega

/-- Every split repeated base is unavailable for an even-exponent inert rank
witness, including all paired Fibonacci primes. The cap is shared across an
arbitrary finite family without a height restriction on its reserved bases. -/
theorem shared_inert_reservations {n : ℕ} (hn : 0<n) (J : Finset ℕ) (pos : ∀ u ∈ J, 0<u)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (∃ u ∈ J, b∣u.fib) → b∈n.primeFactors)
    (S B : Finset ℕ) (cap : S.card ≤ 57) (included : B⊆S)
    (split : ∀ b∈B, b%5=1 ∨ b%5=4)
    (repeated : ∀ b : ℕ, b.Prime → 2<b → 2≤n.factorization b → b∈S) :
    let M := J.lcm id
    ∃ d : ℕ → ℕ, (∑ l ∈ inertIndexPrimes M, d l) + B.card ≤ 57 ∧
      ∀ l ∈ inertIndexPrimes M, d l ≤ M.factorization l ∧
        (M.factorization l-d l)*(M.factorization l-d l+1) ≤ 2*n.factorization l := by
  classical
  let M := J.lcm id
  have mp : 0 < M := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun u hu => (pos u hu).ne'))
  let signal (b : ℕ) := ∃u∈J,b∣u.fib
  have facts {l : ℕ} (hl : l∈inertIndexPrimes M) : l.Prime ∧ 5<l ∧ (l%5=2 ∨ l%5=3) := by
    obtain ⟨div,rest⟩ := Finset.mem_filter.mp hl
    exact ⟨Nat.prime_of_mem_primeFactors div,rest⟩
  obtain ⟨d,budget,cost⟩ := joint_index_budget hn mp signal balance rows (inertIndexPrimes M) (S \ B)
    (fun b => b%5=2 ∨ b%5=3) (fun l hl => ⟨(facts hl).1,by have := (facts hl).2.1; omega⟩)
    (by
      intro l hl j b power pr
      obtain ⟨u,hu,hp⟩ := lcm_level pos (facts hl).1 power
      exact ⟨u,hu,pr.2.1.trans (Nat.fib_dvd _ _ hp)⟩)
    (by
      intro l hl j
      obtain ⟨lp,big,res⟩ := facts hl
      obtain ⟨q,qp,large,inert,pr,paid⟩ := inert_primitive lp big res j
      exact ⟨q,qp,large,inert,pr,fun _ _ => paid⟩)
    (by
      intro b bp big inert sig even
      have expo := bp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors (rows b bp sig))
      exact Finset.mem_sdiff.mpr ⟨repeated b bp big (by rcases even with ⟨z,eq⟩; omega),
        fun mem => by have := split b mem; omega⟩)
  have count := Finset.card_sdiff_add_card_eq_card included
  exact ⟨d,by change (∑ l ∈ inertIndexPrimes M, d l) + B.card ≤ 57; omega,cost⟩


def pairPool (I : Finset ℕ) : Finset ℕ := I.image Nat.fib ∪ I.image (fun i => (i+2).fib)

private theorem fib_injective {a b : ℕ} (ha : 2≤a) (hb : 2≤b) (h : a.fib=b.fib) : a=b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact ((Nat.fib_lt_fib ha).mpr lt).ne h |>.elim
  · exact eq
  · exact ((Nat.fib_lt_fib hb).mpr gt).ne h.symm |>.elim

/-- Distinct branch indices give disjoint pairs since their prime indices have
different residues modulo ninety on the first and second sides. -/
theorem pairPool_card (I : Finset ℕ) (branch : ∀ i∈I,i%90=89) : (pairPool I).card=2*I.card := by
  classical
  have big {i : ℕ} (hi : i∈I) : 2 ≤ i := by have := branch i hi; omega
  have dis : Disjoint (I.image Nat.fib) (I.image (fun i => (i+2).fib)) := by
    apply Finset.disjoint_left.mpr
    intro z one two
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp one
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp two
    have clash := fib_injective (a:=j+2) (b:=i) (by omega) (big hi) eq
    have a := branch i hi
    have b := branch j hj
    omega
  have injA : Set.InjOn Nat.fib I := fun _ hi _ hj eq => fib_injective (big hi) (big hj) eq
  have injB : Set.InjOn (fun i : ℕ => (i+2).fib) I := by
    intro i _ j _ eq
    have val := fib_injective (a:=i+2) (b:=j+2) (by omega) (by omega) eq
    omega
  rw [pairPool,Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn injA,
    Finset.card_image_of_injOn injB]; omega

theorem pairPool_split {I : Finset ℕ} (branch : ∀ i∈I,i%90=89) {b : ℕ} (hb : b∈pairPool I) :
    b%5=1 ∨ b%5=4 := by
  rcases Finset.mem_union.mp hb with left|right
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp left
    exact (pair_values_split (branch _ hi)).imp And.left And.left
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp right
    exact (pair_values_split (branch _ hi)).imp And.right And.right

/-- A largest-index reservation also applies to any smaller-index pair whose
two prime ranks are inactive. A competing direction at a prime rank would have
to be the first level at precisely that index prime. -/
theorem cannot_reuse_rank {b r l j u : ℕ} (fixed : PrimitiveAt b r)
    (selected : PrimitiveAt b (l^(j+1))) (lp : l.Prime) (active : l%40≠1 ∧ l%40≠39)
    (level : l^(j+1) ∣ u) (pos : 0<u)
    (exclude : u<r ∨ (r.Prime ∧ (r%40=1 ∨ r%40=39))) : False := by
  have eq := selected.unique fixed
  rcases exclude with more|⟨prime,res⟩
  · rw [eq] at level
    exact (not_le_of_gt more) (Nat.le_of_dvd pos level)
  · have div : l∣r := by rw [←eq]; exact dvd_pow_self l (by omega)
    have same := (Nat.prime_dvd_prime_iff_eq lp prime).mp div
    omega

theorem pairPool_values_forty {I : Finset ℕ} (branch : ∀ i∈I,i%90=89) {b : ℕ}
    (hb : b∈pairPool I) : b%40=1 ∨ b%40=29 := by
  rcases Finset.mem_union.mp hb with left|right
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp left
    exact (pair_values_forty (branch _ hi)).imp And.left And.left
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp right
    exact (pair_values_forty (branch _ hi)).imp And.right And.right

end FibonacciPairReservations
#print axioms FibonacciPairReservations.pair_values_split
#print axioms FibonacciPairReservations.pair_outside_forty
#print axioms FibonacciPairReservations.shared_inert_reservations
#print axioms FibonacciPairReservations.pairPool_card
#print axioms FibonacciPairReservations.pairPool_split
#print axioms FibonacciPairReservations.cannot_reuse_rank
