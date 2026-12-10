import Research.FibonacciDoublePayments

namespace FibonacciPairReservations.MaxPairFamily

open FibonacciInertPayments FibonacciQuarticDirections FibonacciRecipientPacking

variable {n x y : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

private theorem binary_bundle {l t d : ℕ} (lp : l.Prime) (big : 5<l)
    (twoMem : 2∈n.primeFactors) (cert : ∀ i : Fin (t-1), ∃ f : Fin d ↪ ℕ,
      ∀ a, f a ∈ n.primeFactors ∧ n.factorization (f a)=1 ∧
        PrimitiveAt (f a) (l^(i.val+2)) ∧ l^(i.val+2)∣f a+1) :
    (2^(n.factorization 2)+1).factorization l + d*(∑ i ∈ Finset.range (t-1), (i+2))
      ≤ n.factorization l := by
  classical
  choose f hf using cert
  let pick (ij : Fin (t-1) × Fin d) := f ij.1 ij.2
  let weight (ij : Fin (t-1) × Fin d) := ij.1.val+2
  let row (b : ℕ) := b^(n.factorization b)+1
  have inject : Function.Injective pick := by
    rintro ⟨i,r⟩ ⟨j,s⟩ eq
    change f i r=f j s at eq
    have rank := (hf i r).2.2.1
    rw [eq] at rank
    have eqExp := (lp.pow_inj lp (rank.unique (hf j s).2.2.1)).2
    have h : i=j := Fin.ext (by omega)
    subst j
    cases (f i).injective eq
    rfl
  have localRow (ij : Fin (t-1) × Fin d) (_ : ij∈Finset.univ) :
      l^(weight ij)∣row (pick ij) := by
    simpa only [row,pick,(hf ij.1 ij.2).2.1,pow_one] using (hf ij.1 ij.2).2.2.2
  have prod := Finset.prod_dvd_prod_of_dvd _ _ localRow
  rw [Finset.prod_pow_eq_pow_sum, ←Finset.prod_image inject.injOn] at prod
  let B := Finset.univ.image pick
  have sub : B ⊆ n.primeFactors := by
    intro b h
    obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp h
    exact (hf ij.1 ij.2).1
  have fresh : 2 ∉ B := by
    intro mem
    obtain ⟨ij,_,eq⟩ := Finset.mem_image.mp mem
    have pr := (hf ij.1 ij.2).2.2.1
    change f ij.1 ij.2 = 2 at eq
    rw [eq] at pr
    have len : 3 < l^(ij.1.val+2) := (by omega : 3<l).trans_le (Nat.le_pow (by omega))
    exact pr.2.2 3 (by decide) len (by decide)
  let v := (row 2).factorization l
  have powDiv : l^v∣row 2 := (lp.pow_dvd_iff_le_factorization (by simp [row])).mpr le_rfl
  have both : l^(v + ∑ ij,weight ij) ∣ ∏ b ∈ insert 2 B,row b := by
    rw [pow_add,Finset.prod_insert fresh]
    exact Nat.mul_dvd_mul powDiv prod
  have div := both.trans (Finset.prod_dvd_prod_of_subset _ _ row (Finset.insert_subset twoMem sub))
  change l^(v + ∑ ij,weight ij) ∣ ∏ b ∈ n.primeFactors, (b^(n.factorization b)+1) at div
  rw [C.balance] at div
  have noTwo : ¬l∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have ex := (lp.pow_dvd_iff_le_factorization C.positive.ne').mp
    ((lp.coprime_pow_of_not_dvd (m:=v + ∑ ij,weight ij) noTwo).symm.dvd_mul_left.mp div)
  have ew : (∑ ij,weight ij) = d*(∑ i ∈ Finset.range (t-1), (i+2)) := by
    simp only [weight,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i : ℕ => i+2)]
    simp
  simpa only [ew] using ex

omit C in
private theorem triangular_sum (t : ℕ) (h : 1≤t) :
    2*(∑ i ∈ Finset.range (t-1), (i+2))+2 = t*(t+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  clear h
  simp only [Nat.add_one_sub_one]
  induction k with
  | zero => decide
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

/-- The full multiplicity in the binary row adds to one payment of each
upper level. The factor two clears the triangular sum denominator. -/
theorem binary_single_balance {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (twoMem : 2∈n.primeFactors) :
    let t := (J.lcm id).factorization l
    t*(t+1) + 2*((2^(n.factorization 2)+1).factorization l) ≤ 2*n.factorization l+2 := by
  classical
  let t := (J.lcm id).factorization l
  obtain ⟨f,_,hf⟩ := C.upper_level_payments active large four
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have b := C.binary_bundle (t:=t) (d:=1) lp (by omega) twoMem (by
    intro i
    have hi : i.val+1∈Finset.Ico 1 t := Finset.mem_Ico.mpr ⟨by omega,by have := i.isLt; omega⟩
    exact ⟨⟨fun _ => f (i.val+1), fun a b _ => Subsingleton.elim a b⟩, fun _ => hf _ hi⟩)
  simp only [one_mul] at b
  have h := triangular_sum t (by dsimp [t]; omega)
  change t*(t+1) + 2*((2^(n.factorization 2)+1).factorization l) ≤ 2*n.factorization l+2
  omega

/-- In either split direction the binary row adds to two distinct payments
of every upper level. -/
theorem binary_double_balance {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (twoMem : 2∈n.primeFactors)
    (res : l%20=9 ∨ l%20=11) (full : ∀ u ∈ J, u.fib ∣ 2*n) :
    let t := (J.lcm id).factorization l
    t*(t+1) + (2^(n.factorization 2)+1).factorization l ≤ n.factorization l+2 := by
  let t := (J.lcm id).factorization l
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have b := C.binary_bundle (t:=t) (d:=2) lp (by omega) twoMem (by
    intro i
    exact C.two_upper_recipients (j:=i.val) active large four res full
      (by change i.val+2≤t; have := i.isLt; omega))
  have h := triangular_sum t (by dsimp [t]; omega)
  change t*(t+1) + (2^(n.factorization 2)+1).factorization l ≤ n.factorization l+2
  omega

theorem binary_single_triangular {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (twoMem : 2∈n.primeFactors)
    (binary : l ∣ 2^(n.factorization 2)+1) :
    let t := (J.lcm id).factorization l
    t*(t+1) ≤ 2*n.factorization l := by
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have pos := lp.factorization_pos_of_dvd (by simp) binary
  have bound := C.binary_single_balance active large four twoMem
  dsimp only at bound ⊢
  omega

theorem binary_double_even_triangular {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (twoMem : 2∈n.primeFactors)
    (binary : l ∣ 2^(n.factorization 2)+1) (even : Even (n.factorization l))
    (res : l%20=9 ∨ l%20=11) (full : ∀ u ∈ J, u.fib ∣ 2*n) :
    let t := (J.lcm id).factorization l
    t*(t+1) ≤ n.factorization l := by
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have pos := lp.factorization_pos_of_dvd (by simp) binary
  have bound := C.binary_double_balance active large four twoMem res full
  dsimp only at bound ⊢
  obtain ⟨u,hu⟩ := Nat.even_mul_succ_self ((J.lcm id).factorization l)
  obtain ⟨v,hv⟩ := even
  omega

theorem binary_twentieth_power {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (twoMem : 2∈n.primeFactors)
    (binary : l ∣ 2^(n.factorization 2)+1) (even : Even (n.factorization l))
    (res : l%20=9 ∨ l%20=11) (full : ∀ u ∈ J, u.fib ∣ 2*n) : l^20∣n := by
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  apply (lp.pow_dvd_iff_le_factorization C.positive.ne').mpr
  have bound := C.binary_double_even_triangular active large four twoMem binary even res full
  exact (Nat.mul_le_mul four (Nat.add_le_add_right four 1)).trans bound

end FibonacciPairReservations.MaxPairFamily

#print axioms FibonacciPairReservations.MaxPairFamily.binary_single_balance
#print axioms FibonacciPairReservations.MaxPairFamily.binary_double_balance
#print axioms FibonacciPairReservations.MaxPairFamily.binary_single_triangular
#print axioms FibonacciPairReservations.MaxPairFamily.binary_double_even_triangular
#print axioms FibonacciPairReservations.MaxPairFamily.binary_twentieth_power
