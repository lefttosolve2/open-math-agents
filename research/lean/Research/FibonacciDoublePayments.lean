import Research.FibonacciSelfPayments
import Mathlib.Data.Nat.Squarefree

namespace FibonacciPairReservations

open FibonacciInertPayments FibonacciQuarticDirections FibonacciRecipientPacking

/-- Four modulo five has two distinct inert factors if the number is squarefree
and all prime factors avoid four modulo five. -/
theorem two_inert_factors {c : ℕ} (sq : Squarefree c) (hc : c % 5 = 4)
    (avoid : ∀ p ∈ c.primeFactors, p % 5 ≠ 4) :
    ∃ p ∈ c.primeFactors, ∃ q ∈ c.primeFactors, p ≠ q ∧
      (p % 5 = 2 ∨ p % 5 = 3) ∧ (q % 5 = 2 ∨ q % 5 = 3) := by
  classical
  have prod_one (s : Finset ℕ) (one : ∀ p ∈ s, p % 5 = 1) : (∏ p ∈ s, p) % 5 = 1 := by
    induction s using Finset.induction_on with
    | empty => decide
    | @insert p s h ih =>
      rw [Finset.prod_insert h, Nat.mul_mod, one p (Finset.mem_insert_self ..),
        ih (fun q hq => one q (Finset.mem_insert_of_mem hq))]
  have eqc := Nat.prod_primeFactors_of_squarefree sq
  have cases5 (p : ℕ) (hp : p ∈ c.primeFactors) :
      p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 := by
    have hz : p % 5 ≠ 0 := by
      intro z
      have div := (Nat.dvd_of_mod_eq_zero z).trans (Nat.dvd_of_mem_primeFactors hp)
      have := Nat.mod_eq_zero_of_dvd div
      omega
    have := avoid p hp
    omega
  have first : ∃ p ∈ c.primeFactors, p % 5 = 2 ∨ p % 5 = 3 := by
    by_contra! h
    have all := prod_one c.primeFactors (fun p hp => (cases5 p hp).resolve_right (by
      have := h p hp
      omega))
    omega
  obtain ⟨p,hp,ip⟩ := first
  by_contra! fail
  have rest := prod_one (c.primeFactors.erase p) (by
    intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    rcases cases5 q mem with one|inert
    · exact one
    · exact False.elim (by have := fail p hp q mem ne.symm ip; omega))
  have eq := Finset.mul_prod_erase c.primeFactors (fun z : ℕ => z) hp
  change p*(∏ z ∈ c.primeFactors.erase p, z) = _ at eq
  rw [eqc] at eq
  rw [←eq, Nat.mul_mod, rest] at hc
  omega

/-- An odd factor of the unitary product is squarefree when every prime
dividing it has exponent one in the candidate. -/
theorem squarefree_simple_row_divisor {c n : ℕ} (hn : 0<n) (full : c ∣ 2*n)
    (simple : ∀ q : ℕ, q.Prime → q∣c → 2<q ∧ n.factorization q=1) : Squarefree c := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q qp sq
  obtain ⟨big,once⟩ := simple q qp ((dvd_mul_right q q).trans sq)
  have no : ¬q∣2 := fun d => by have := Nat.le_of_dvd (by decide : 0<2) d; omega
  have dv : q^2∣2*n := by simpa only [pow_two] using sq.trans full
  have bounds := (qp.pow_dvd_iff_le_factorization hn.ne').mp
    ((qp.coprime_pow_of_not_dvd (m:=2) no).symm.dvd_mul_left.mp dv)
  omega

/-- Full row divisibility follows if each index row divides the unitary factor of
one prime base. This premise records the actual donor's integer row identity. -/
theorem full_rows_of_unitary_factors {n : ℕ} {J : Finset ℕ}
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1))=2*n)
    (rows : ∀ u ∈ J, ∃ p ∈ n.primeFactors, u.fib∣p^(n.factorization p)+1) :
    ∀ u ∈ J, u.fib ∣ 2*n := by
  intro u hu
  obtain ⟨p,mem,dv⟩ := rows u hu
  exact balance ▸ dv.trans (Finset.dvd_prod_of_mem (fun b => b^(n.factorization b)+1) mem)

/-- For a reciprocal pair with the two Fibonacci cofactor identities, every
divisor index of either cofactor index gives a full divisor of a square row. -/
theorem full_rows_of_reciprocal_pair {n i p q : ℕ}
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1))=2*n)
    (pm : p∈n.primeFactors) (qm : q∈n.primeFactors)
    (pe : n.factorization p=2) (qe : n.factorization q=2)
    (qd : q∣p^2+1) (pd : p∣q^2+1)
    (left : (i-2).fib=(p^2+1)/q) (right : (i+4).fib=(q^2+1)/p)
    {u : ℕ} (index : u∣i-2 ∨ u∣i+4) : u.fib∣2*n := by
  have row (b : ℕ) (bm : b∈n.primeFactors) (be : n.factorization b=2) : b^2+1∣2*n := by
    rw [← balance, ← be]
    exact Finset.dvd_prod_of_mem (fun r => r^(n.factorization r)+1) bm
  rcases index with h|h
  · refine (Nat.fib_dvd _ _ h).trans (?_ : (i-2).fib ∣ 2*n)
    rw [left]
    exact (show (p^2+1)/q ∣ p^2+1 from ⟨q,(Nat.div_mul_cancel qd).symm⟩).trans (row p pm pe)
  · refine (Nat.fib_dvd _ _ h).trans (?_ : (i+4).fib ∣ 2*n)
    rw [right]
    exact (show (q^2+1)/p ∣ q^2+1 from ⟨p,(Nat.div_mul_cancel pd).symm⟩).trans (row q qm qe)

namespace MaxPairFamily
variable {n x y : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

/-- Every upper level of the two split-index classes has two distinct simple
recipients, under divisibility of the whole Fibonacci rows. -/
theorem two_upper_recipients {l j : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472 < l) (four : 4 ≤ (J.lcm id).factorization l)
    (res : l%20=9 ∨ l%20=11) (full : ∀ u ∈ J, u.fib ∣ 2*n)
    (level : j+2 ≤ (J.lcm id).factorization l) :
    ∃ f : Fin 2 ↪ ℕ, ∀ i, f i ∈ n.primeFactors ∧ n.factorization (f i)=1 ∧
      PrimitiveAt (f i) (l^(j+2)) ∧ l^(j+2)∣f i+1 := by
  classical
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have odd := lp.odd_of_ne_two (by omega)
  have nz : l^(j+1)%5≠0 := by
    intro h
    have d := Nat.prime_five.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    obtain h|h := lp.eq_one_or_self_of_dvd _ d <;> omega
  let a := (l^(j+2)).fib
  let b := (l^(j+1)).fib
  let c := a/b
  have dv : b∣a := Nat.fib_dvd _ _ (pow_dvd_pow l (by omega))
  have ca : c∣a := ⟨b,Nat.div_mul_cancel dv |>.symm⟩
  have hc := quartic_layer (Nat.odd_iff.mp (odd.pow (n:=j+1))) nz res
  rw [←pow_succ] at hc
  change c%5=4 at hc
  have nzM := Finset.lcm_ne_zero_iff.mpr (fun u hu => (C.indexPos u hu).ne')
  obtain ⟨u, hu, lu⟩ := lcm_level (j := j+1) C.indexPos lp ((lp.pow_dvd_iff_le_factorization nzM).mpr level)
  have du : c∣u.fib := ca.trans (Nat.fib_dvd _ _ lu)
  have facts {p : ℕ} (hp : p.Prime) (d : p∣c) :
      2<p ∧ n.factorization p=1 ∧ PrimitiveAt p (l^(j+2)) := by
    have rank := FibonacciPrimePowerLayers.prime_power_layer_primitive lp odd (by omega) (j+1) hp d
    have big : 2<p := by
      have hm := lp.one_le
      have sz : 3 < l^(j+2) := lt_of_lt_of_le (by omega : 3<l) (Nat.le_pow (by omega))
      have two := hp.two_le
      by_contra! h
      have eq : p=2 := by omega
      exact rank.2.2 3 (by decide) sz (by rw [eq]; decide)
    exact ⟨big,C.upper_row_simple active large four level hp big rank,rank⟩
  have sq := squarefree_simple_row_divisor C.positive (du.trans (full u hu))
    (fun p hp d => ⟨(facts hp d).1,(facts hp d).2.1⟩)
  have avoid (p : ℕ) (mem : p∈c.primeFactors) : p%5≠4 := by
    intro r
    have hp := Nat.prime_of_mem_primeFactors mem
    have dv := Nat.dvd_of_mem_primeFactors mem
    have e := saturated_rows C.positive (C.indexOdd u hu) (C.indexOdd u hu)
       (C.indexNotFive u hu) (C.indexNotFive u hu) C.three C.five C.nineteen C.balance
       (fun q hq h => C.rows q hq ⟨u,hu,h.elim id id⟩) hp (Or.inl (dv.trans du)) (Or.inr r)
    rw [(facts hp dv).2.1] at e
    exact (by decide : ¬ Even (1:ℕ)) e
  obtain ⟨p,hp,q,hq,ne,ip,iq⟩ := two_inert_factors sq hc avoid
  let f : Fin 2 → ℕ := ![p,q]
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine ⟨⟨f,inj⟩,?_⟩
  intro i
  have mem : f i ∈ c.primeFactors := by fin_cases i <;> assumption
  have inert : f i%5=2 ∨ f i%5=3 := by fin_cases i <;> assumption
  have hp := Nat.prime_of_mem_primeFactors mem
  have dv := Nat.dvd_of_mem_primeFactors mem
  obtain ⟨big,once,rank⟩ := facts hp dv
  exact ⟨C.rows _ hp ⟨u,hu,dv.trans du⟩,once,rank,
    rank_dvd_index rank (FibonacciPrimePowerLayers.inert_dvd_fib_successor hp big inert) (by omega)⟩

/-- When a complete Fibonacci row divides the unitary product, the two
recipients at every upper level double the required exponent. -/
theorem double_triangular_valuation {l : ℕ} (active : l ∈ activeIndexPrimes (J.lcm id))
    (large : 63472 < l) (four : 4 ≤ (J.lcm id).factorization l)
    (res : l%20=9 ∨ l%20=11) (full : ∀ u ∈ J, u.fib ∣ 2*n) :
    let t := (J.lcm id).factorization l
    t*(t+1) ≤ n.factorization l+2 := by
  classical
  let t := (J.lcm id).factorization l
  let k := t-1
  have tk : t=k+1 := by dsimp [k,t]; omega
  have cert (i : Fin k) := C.two_upper_recipients (j:=i.val) active large four res full
    (by change i.val+2≤t; have := i.isLt; omega)
  choose f hf using cert
  let pick (ij : Fin k × Fin 2) := f ij.1 ij.2
  let weight (ij : Fin k × Fin 2) := ij.1.val+2
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have inject : Function.Injective pick := by
    rintro ⟨i,r⟩ ⟨j,s⟩ eq
    change f i r=f j s at eq
    have rank := (hf i r).2.2.1
    rw [eq] at rank
    have eqPow := rank.unique (hf j s).2.2.1
    have eqExp := (lp.pow_inj lp eqPow).2
    have h : i=j := Fin.ext (by omega)
    subst j
    cases (f i).injective eq
    rfl
  let row (p : ℕ) := p^(n.factorization p)+1
  have localRow (ij : Fin k × Fin 2) (_ : ij∈Finset.univ) :
      l^(weight ij)∣row (pick ij) := by
    simpa only [row,pick,(hf ij.1 ij.2).2.1,pow_one] using (hf ij.1 ij.2).2.2.2
  have prod := Finset.prod_dvd_prod_of_dvd _ _ localRow
  rw [Finset.prod_pow_eq_pow_sum, ←Finset.prod_image inject.injOn] at prod
  have sub : Finset.univ.image pick ⊆ n.primeFactors := by
    intro p h
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp h
    exact (hf ij.1 ij.2).1
  have div := prod.trans (Finset.prod_dvd_prod_of_subset _ _ row sub)
  change l^(∑ ij,weight ij) ∣ ∏ b ∈ n.primeFactors, (b^(n.factorization b)+1) at div
  rw [C.balance] at div
  have noTwo : ¬l∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have le := (lp.pow_dvd_iff_le_factorization C.positive.ne').mp
    ((lp.coprime_pow_of_not_dvd (m:=∑ ij,weight ij) noTwo).symm.dvd_mul_left.mp div)
  have sum (k : ℕ) : (∑ i ∈ Finset.range k, ((i+2)+(i+2))) + 2 = (k+1)*(k+2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Finset.sum_range_succ]
      nlinarith
  have ew : (∑ ij,weight ij) + 2 = (k+1)*(k+2) := by
    simp only [weight,Fintype.sum_prod_type,Fin.sum_univ_two]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i+2)+(i+2))]
    exact sum k
  change t*(t+1) ≤ n.factorization l+2
  rw [tk]
  change (k+1)*(k+2) ≤ n.factorization l+2
  omega

end MaxPairFamily

end FibonacciPairReservations

#print axioms FibonacciPairReservations.two_inert_factors
#print axioms FibonacciPairReservations.squarefree_simple_row_divisor

#print axioms FibonacciPairReservations.MaxPairFamily.two_upper_recipients
#print axioms FibonacciPairReservations.MaxPairFamily.double_triangular_valuation
#print axioms FibonacciPairReservations.full_rows_of_reciprocal_pair
