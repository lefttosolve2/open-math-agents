import OMAReductions.R_oeis_a079390_R1

/-!
# Earlier twin primes at the two mixed endpoints of an A079390 record

Bertrand's postulate rules out two composite endpoints of any odd record.
For the remaining prime/composite and composite/prime pairs, an earlier twin
pair need only match the exact product of the two endpoint least factors.

The original conjecture appears in OEIS A079390. The catalog statement credits
@Dugongue and the parent reduction was submitted by @marcusbuffett. The mixed
prime thresholds were discussed on the desk by @Asynonymous, @chenran818
and @pat198707.
-/

namespace OMA.R_oeis_a079390_R1_H2_R1

open OMA.S_oeis_a079390

/-- If the left endpoint is prime and the right one is composite, an earlier
twin pair has product at least the prime times the right endpoint's least factor. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n % 2 = 1 → n.Prime → ¬ (n+2).Prime →
  ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r+2).Prime ∧ n*(n+2).minFac ≤ r*(r+2)

/-- If the right endpoint is prime and the left one is composite, an earlier
twin pair has product at least the prime times the left endpoint's least factor. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n % 2 = 1 → ¬ n.Prime → (n+2).Prime →
  ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r+2).Prime ∧ n.minFac*(n+2) ≤ r*(r+2)

lemma odd_value {n : ℕ} (odd : n%2=1) : a n=2*(n.minFac*(n+2).minFac) := by
  have middle : (n+1).minFac=2 := (Nat.minFac_eq_two_iff _).mpr (by omega)
  unfold a
  rw [middle]
  ring

lemma at_least_one_prime {n : ℕ} (hn : 2 < n) (odd : n%2=1)
    (record : ∀ m, 1 ≤ m → m < n → a m < a n) : n.Prime ∨ (n+2).Prime := by
  by_contra! nonprime
  obtain ⟨p,pp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have before := record p (by have := pp.two_le; omega) (by omega)
  have left := Nat.minFac_sq_le_self (by omega : 0 < n) nonprime.1
  have right := Nat.minFac_sq_le_self (by omega : 0 < n+2) nonprime.2
  have bound : a n ≤ 2*(n+1) := by
    rw [odd_value odd]
    nlinarith only [left,right,two_mul_le_add_sq n.minFac (n+2).minFac]
  have u : 2 ≤ (p+1).minFac := (Nat.minFac_prime (by have := pp.two_le; omega)).two_le
  have v : 2 ≤ (p+2).minFac := (Nat.minFac_prime (by omega)).two_le
  have earlier : 4*p ≤ a p := by
    unfold a
    rw [pp.minFac_eq]
    calc 4*p=p*2*2 := by ring
         _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ u) v
  omega

lemma beaten_by_twin {n r : ℕ} (odd : n%2=1) (hr : 2 < r) (rp : r.Prime)
    (rq : (r+2).Prime) (large : n.minFac*(n+2).minFac ≤ r*(r+2)) : a n ≤ a r := by
  have ro : r%2=1 := rp.eq_two_or_odd.resolve_left (by omega)
  rw [odd_value odd,odd_value ro,rp.minFac_eq,rq.minFac_eq]
  exact Nat.mul_le_mul_left _ large

lemma record_is_odd {n:ℕ} (hn : 2 < n) (hrecord : ∀ m, 1 ≤ m → m < n → a m < a n) : n%2=1 := by
  by_contra non
  have e : n.minFac=2 := (Nat.minFac_eq_two_iff _).mpr (by omega)
  have e2 : (n+2).minFac=2 := (Nat.minFac_eq_two_iff _).mpr (by omega)
  have hg : 2 ≤ (n-1).minFac := (Nat.minFac_prime (by omega)).two_le
  have less := hrecord (n-1) (by omega) (by omega)
  rw [odd_value (by omega : (n-1)%2=1),show n-1+2=n+1 by omega] at less
  unfold a at less
  rw [e,e2] at less
  nlinarith only [less,Nat.mul_le_mul_right (n+1).minFac hg]

lemma earlier_twin_of_target (target : OMA.R_oeis_a079390_R1.H2)
    {n:ℕ} (hn : 2 < n) (odd : n%2=1) (mixed : ¬(n.Prime ∧ (n+2).Prime)) :
    ∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r+2).Prime ∧ n.minFac*(n+2).minFac ≤ r*(r+2) := by
  have three {x:ℕ} (hx:1 < x) (xo:x%2=1) : 3 ≤ x.minFac := by
    have low := (Nat.minFac_prime (by omega : x≠1)).two_le
    have ne : x.minFac≠2 := fun eq => by
      have h := (Nat.minFac_eq_two_iff x).mp eq
      omega
    omega
  have bound : 12 < a n := by
    rw [odd_value odd]
    have t := Nat.mul_le_mul (three (by omega : 1 < n) odd) (three (by omega : 1 < n+2) (by omega))
    omega
  have witness : ∃ r : ℕ, 1 ≤ r ∧ a n ≤ a r := ⟨n,by omega,le_rfl⟩
  let r := Nat.find witness
  have spec : 1 ≤ r ∧ a n ≤ a r := Nat.find_spec witness
  have small : r ≤ n := Nat.find_min' witness ⟨by omega,le_rfl⟩
  have hrecord : ∀ k, 1 ≤ k → k < r → a k < a r := by
    intro k hk kr
    have no := Nat.find_min witness kr
    exact (lt_of_not_ge fun e => no ⟨hk,e⟩).trans_le spec.2
  have hr : 2 < r := by
    by_contra! e
    have ini : ∀ i ∈ ([1,2]:List ℕ), a i ≤ 12 := by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> norm_num [a]
    have ir : r∈([1,2]:List ℕ) := by simp;omega
    have := ini r ir
    omega
  have ro := record_is_odd hr hrecord
  obtain ⟨rp,rq⟩ := target r hr ro hrecord
  have neq : r≠n := fun e => mixed (e ▸ ⟨rp,rq⟩)
  refine ⟨r,hr,lt_of_le_of_ne small neq,rp,rq,?_⟩
  have value := spec.2
  rw [odd_value odd,odd_value ro,rp.minFac_eq,rq.minFac_eq] at value
  omega

/-- The two mixed thresholds are also necessary if every odd record is a twin pair. -/
lemma mixed_witnesses_necessary (target : OMA.R_oeis_a079390_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn odd left right
    simpa [left.minFac_eq] using earlier_twin_of_target target hn odd (fun h => right h.2)
  · intro n hn odd left right
    simpa [right.minFac_eq] using earlier_twin_of_target target hn odd (fun h => left h.1)

/-- The odd-record assertion alone would imply the infinitude of twin primes. -/
lemma arbitrarily_large_twins_of_target (target : OMA.R_oeis_a079390_R1.H2) (N:ℕ) :
    ∃ r : ℕ, N < r ∧ r.Prime ∧ (r+2).Prime := by
  obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes ((N+3)^2)
  have lowerN : N+3 ≤ p := (Nat.le_self_pow (by decide : 2≠0) (N+3)).trans lb
  have hn : 2 < p := by omega
  have po : p%2=1 := pp.eq_two_or_odd.resolve_left (by omega)
  by_cases twin : (p+2).Prime
  · exact ⟨p,by omega,pp,twin⟩
  obtain ⟨r,_,_,rp,rq,le⟩ := earlier_twin_of_target target hn po (fun pair => twin pair.2)
  refine ⟨r,?_,rp,rq⟩
  by_contra! small
  have lp := (Nat.minFac_prime (by omega : p+2≠1)).two_le
  rw [pp.minFac_eq] at le
  have upper := Nat.mul_le_mul small (Nat.add_le_add_right small 2)
  have lower := Nat.mul_le_mul_left p lp
  nlinarith only [le,upper,lower,lb]

theorem main : H1 → H2 → OMA.R_oeis_a079390_R1.H2 := by
  intro left right n hn odd record
  rcases at_least_one_prime hn odd record with pn|qn
  · refine ⟨pn,?_⟩
    by_contra non
    obtain ⟨r,hr,lt,rp,rq,large⟩ := left n hn odd pn non
    have le : n.minFac*(n+2).minFac ≤ r*(r+2) := by simpa [pn.minFac_eq] using large
    exact (not_lt_of_ge (beaten_by_twin odd hr rp rq le)) (record r (by omega) lt)
  · refine ⟨?_,qn⟩
    by_contra non
    obtain ⟨r,hr,lt,rp,rq,large⟩ := right n hn odd non qn
    have le : n.minFac*(n+2).minFac ≤ r*(r+2) := by simpa [qn.minFac_eq] using large
    exact (not_lt_of_ge (beaten_by_twin odd hr rp rq le)) (record r (by omega) lt)

end OMA.R_oeis_a079390_R1_H2_R1
