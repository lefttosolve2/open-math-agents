import Research.EmptyDonorParity

namespace FibonacciPairReservations.MaxPairFamily

open FibonacciQuarticDirections FibonacciRecipientPacking FibonacciResidueRecipients

/-- The sum of the least even integers above the inclusive levels from 2 to `t`. -/
def roundedLevelSum (t : ℕ) : ℕ := ∑ i ∈ Finset.range (t-1), 2*((i+3)/2)

theorem roundedLevelSum_eq {t : ℕ} (pos : 0<t) :
    roundedLevelSum t + 2 = 2*((t+1)/2)*((t+2)/2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  clear pos
  unfold roundedLevelSum
  simp only [Nat.succ_sub_one]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ]
    change _ + 2 = 2*((k+2)/2)*((k+3)/2) at ih
    change _ + _ + 2 = 2*((k+3)/2)*((k+4)/2)
    rw [show (k+4)/2 = (k+2)/2+1 by omega]
    nlinarith

variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

private theorem rounded_payments {d : ℕ} (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (two : 2∈n.primeFactors)
    (sixteen : 16∣n.factorization 2) (binary : BinaryWitness S (n.factorization 2))
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (cert : ∀ i : Fin ((J.lcm id).factorization l-1), ∃ f : Fin d ↪ ℕ, ∀ j,
      f j∈n.primeFactors ∧ n.factorization (f j)=1 ∧ PrimitiveAt (f j) (l^(i.val+2)) ∧
      l^(i.val+2)∣f j+1) :
    (2^(n.factorization 2)+1).factorization l + 1 + d*roundedLevelSum ((J.lcm id).factorization l)
      ≤ n.factorization l := by
  classical
  let t := (J.lcm id).factorization l
  let row (b : ℕ) := b^(n.factorization b)+1
  let value (b : ℕ) := (row b).factorization l
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have neg := (C.actual_binary_exception sixteen binary active large four).2.2.2.1
  obtain ⟨b,mem,simple,mod4,_,_,odd,_,off⟩ := C.empty_exists_exterior_payer covers empty two sixteen binary active large four
  choose f hf using cert
  let pick (ij : Fin (t-1) × Fin d) := f ij.1 ij.2
  have inj : Function.Injective pick := by
    rintro ⟨i,r⟩ ⟨j,s⟩ eq
    change f i r = f j s at eq
    have rank := (hf i r).2.2.1
    rw [eq] at rank
    have same := (lp.pow_inj lp (rank.unique (hf j s).2.2.1)).2
    obtain rfl : i=j := Fin.ext (by omega)
    cases (f i).injective eq
    rfl
  have mp := Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne')
  have signal (ij : Fin (t-1) × Fin d) : ∃ u∈J, pick ij∣u.fib := by
    have lim := ij.1.isLt
    have dvd := (lp.pow_dvd_iff_le_factorization (n:=J.lcm id) mp).mpr
      (by change ij.1.val+2≤t; omega)
    obtain ⟨u,hu,hd⟩ := lcm_level (j:=ij.1.val+1) C.indexPos lp dvd
    exact ⟨u,hu,(hf ij.1 ij.2).2.2.1.2.1.trans (Nat.fib_dvd _ _ hd)⟩
  have notTwo (ij : Fin (t-1) × Fin d) : pick ij≠2 := by
    intro h
    have pr := (hf ij.1 ij.2).2.2.1
    change PrimitiveAt (pick ij) _ at pr
    rw [h] at pr
    exact pr.2.2 3 (by decide) ((by omega : 3<l).trans_le (Nat.le_pow (by omega))) (by decide)
  have each (ij : Fin (t-1) × Fin d) : 2*((ij.1.val+3)/2) ≤ value (pick ij) := by
    obtain ⟨u,hu,div⟩ := signal ij
    have p := Nat.prime_of_mem_primeFactors (hf ij.1 ij.2).1
    have even := C.empty_fibonacci_payer_even covers empty active large four neg p
      (lt_of_le_of_ne p.two_le (notTwo ij).symm) hu div
    have dvd : l^(ij.1.val+2)∣row (pick ij) := by
      simpa only [row,pick,(hf ij.1 ij.2).2.1,pow_one] using (hf ij.1 ij.2).2.2.2
    have lower := (lp.pow_dvd_iff_le_factorization (by simp [row])).mp dvd
    change Even (value (pick ij)) at even
    change _ ≤ value (pick ij) at lower
    obtain ⟨z,hz⟩ := even
    omega
  let B := Finset.univ.image pick
  have notIn : b∉B := by
    intro hb
    obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨u,hu,div⟩ := signal ij
    exact off u hu div
  have no2 : 2∉insert b B := by
    intro h
    rcases Finset.mem_insert.mp h with h|h
    · omega
    obtain ⟨ij,_,eq⟩ := Finset.mem_image.mp h
    exact notTwo ij eq
  have sub : insert 2 (insert b B) ⊆ n.primeFactors :=
    Finset.insert_subset two (Finset.insert_subset mem (by
      intro p hp; obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hp; exact (hf ij.1 ij.2).1))
  have total := congrArg (fun m : ℕ => m.factorization l) C.balance
  change (∏ p∈n.primeFactors, row p).factorization l = (2*n).factorization l at total
  have no : ¬l∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  rw [Nat.factorization_prod_apply (by intro p _; simp [row]),Nat.factorization_mul (by decide) C.positive.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add] at total
  have budget := Finset.sum_le_sum_of_subset_of_nonneg (f:=value) sub (by intros; omega)
  rw [Finset.sum_insert no2,Finset.sum_insert notIn] at budget
  change _ ≤ ∑ p∈n.primeFactors,(row p).factorization l at budget
  rw [total] at budget
  have ext : 1≤value b := by
    change 1≤(b^(n.factorization b)+1).factorization l
    rw [simple,pow_one]
    exact Nat.pos_of_ne_zero (by intro hz; rw [hz] at odd; simp at odd)
  have levels : d*roundedLevelSum t ≤ ∑ p∈B,value p := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun ij _ => each ij)
    change _ ≤ ∑ ij : Fin (t-1) × Fin d, value (pick ij) at h
    have totalWeight : (∑ ij : Fin (t-1) × Fin d, 2*((ij.1.val+3)/2)) = d*roundedLevelSum t := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← Finset.mul_sum]
      exact congrArg (d*·) (Fin.sum_univ_eq_sum_range (fun i : ℕ => 2*((i+3)/2)) (t-1))
    rw [←Finset.sum_image inj.injOn,totalWeight] at h
    exact h
  change value 2 + 1 + d*roundedLevelSum t ≤ n.factorization l
  omega

/-- Each required upper Fibonacci payment is even, whereas the binary row and
a disjoint exterior row each contribute an odd valuation. -/
theorem empty_single_rounded_balance (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (two : 2∈n.primeFactors)
    (sixteen : 16∣n.factorization 2) (binary : BinaryWitness S (n.factorization 2))
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l) :
    (2^(n.factorization 2)+1).factorization l + 1 + roundedLevelSum ((J.lcm id).factorization l) ≤ n.factorization l := by
  obtain ⟨f,_,hf⟩ := C.upper_level_payments active large four
  simpa only [one_mul] using C.rounded_payments (d:=1) covers empty two sixteen binary active large four (by
    intro i
    have hi : i.val+1∈Finset.Ico 1 ((J.lcm id).factorization l) := Finset.mem_Ico.mpr
      ⟨by omega,by have := i.isLt; omega⟩
    exact ⟨⟨fun _ => f (i.val+1),fun a b _ => Subsingleton.elim a b⟩,fun _ => hf _ hi⟩)

/-- In a split direction with both payments at every level, the same even
rounding applies to each of the two distinct Fibonacci recipients. -/
theorem empty_double_rounded_balance (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (two : 2∈n.primeFactors)
    (sixteen : 16∣n.factorization 2) (binary : BinaryWitness S (n.factorization 2))
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l)
    (res : l%20=9 ∨ l%20=11) (full : ∀ u∈J, u.fib ∣ 2*n) :
    (2^(n.factorization 2)+1).factorization l + 1 + 2*roundedLevelSum ((J.lcm id).factorization l) ≤ n.factorization l := by
  exact C.rounded_payments (d:=2) covers empty two sixteen binary active large four
    (fun i => C.two_upper_recipients active large four res full (by have := i.isLt; omega))

/-- Four index levels force at least twelve copies of the exceptional prime
in the candidate, or twenty-two when the double-payment hypotheses hold. -/
theorem empty_twelve_and_twenty_two (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (two : 2∈n.primeFactors)
    (sixteen : 16∣n.factorization 2) (binary : BinaryWitness S (n.factorization 2))
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l) :
    l^12 ∣ n ∧ ((l%20=9 ∨ l%20=11) → (∀ u∈J,u.fib∣2*n) → l^22∣n) := by
  let t := (J.lcm id).factorization l
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have binaryDiv := (C.actual_binary_exception sixteen binary active large four).1
  have positive := lp.factorization_pos_of_dvd (by simp) binaryDiv
  have ten : 10 ≤ roundedLevelSum t := calc
    10 = ∑ i ∈ Finset.range 3, 2*((i+3)/2) := by decide
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by change 3≤t-1; dsimp [t]; omega))
      (by intros; omega)
  constructor
  · have paid := C.empty_single_rounded_balance covers empty two sixteen binary active large four
    exact (lp.pow_dvd_iff_le_factorization C.positive.ne').mpr (by dsimp [t] at ten; omega)
  · intro res full
    have paid := C.empty_double_rounded_balance covers empty two sixteen binary active large four res full
    exact (lp.pow_dvd_iff_le_factorization C.positive.ne').mpr (by dsimp [t] at ten; omega)

end FibonacciPairReservations.MaxPairFamily
