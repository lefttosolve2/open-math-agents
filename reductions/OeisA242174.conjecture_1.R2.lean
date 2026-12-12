import FormalConjectures.OEIS.«242174»

-- Reduction OeisA242174.conjecture_1.R2 of Least primitive prime divisor of the Franel numbers of order $4$ — conjecture 1
-- Credit: @vovakirdan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
/-!
The first-occurrence restriction follows Yi Yu, First prime-divisor
occurrences in fourth-power Franel numbers, Zenodo 24702532. Instead of
rescaling the reflected sequence, we prove the division-free identity

n³ F(n) F(p−n) + 4n(4n−1)(4n+1) F(n−1) F(p−n−1) = 0 modulo p

for every 0 < n < p, by pairing the two recurrences. This argument does
not need the modulus to be prime. A primitive zero below p in the upper
half must therefore be at the singular index floor((3p+1)/4). Conversely
the terminal zero is primitive if it has no predecessor in the lower half.

The recurrence, terminal vanishing, primitive predicate and finite scan
are adapted from @marcusbuffett in R1. The kernel scan here reaches 1800.
Above that cutoff both residual hypotheses are necessary and sufficient
together. The universal existence assertion remains open.
-/

namespace OMA.R_OeisA242174_conjecture_1_R2

open OeisA242174 Finset

-- Primitive test, terminal polynomial sum, and recurrence from the merged
-- reductions/OeisA242174.conjecture_1.R1.lean by @marcusbuffett.
private theorem fpos (r n : ℕ) : 0 < franel r n := by
  have hh := Finset.single_le_sum (f := fun k => n.choose k ^ r)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  change 1 ≤ _
  simpa [franel] using hh

private theorem primitive_iff (r n : ℕ) :
    (primitivePrimeDivisorFranel r n).Prime ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ franel r n ∧ ∀ k, 0 < k → k < n → ¬p ∣ franel r k := by
  let l := (franel r n).primeFactorsList.filter (fun p =>
    (List.range' 1 (n-1)).all (fun k => !(p ∣ franel r k)))
  have hmem (p : ℕ) : p ∈ l ↔
      p.Prime ∧ p ∣ franel r n ∧ ∀ k, 0 < k → k < n → ¬p ∣ franel r k := by
    simp only [l,List.mem_filter,Nat.mem_primeFactorsList (fpos r n).ne', List.all_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨hp,hd⟩,hh⟩
      exact ⟨hp,hd,fun k hk hkn => hh k (by simp only [List.mem_range'_1]; omega)⟩
    · rintro ⟨hp,hd,hh⟩
      refine ⟨⟨hp,hd⟩,?_⟩
      intro k hk
      simp only [List.mem_range'_1] at hk
      exact hh k (by omega) (by omega)
  change (l.head?.getD 1).Prime ↔ _
  cases hl : l with
  | nil =>
    simp only [List.head?_nil,Option.getD_none,Nat.not_prime_one,false_iff,not_exists]
    intro p h
    have hh := (hmem p).mpr h
    simp [hl] at hh
  | cons q qs =>
    have hh := (hmem q).mp (by simp [hl])
    exact ⟨fun _ => ⟨q,hh⟩,fun _ => hh.1⟩

private theorem extend_sum (r n N : ℕ) (hr : 0 < r) (hn : n < N) :
    franel r n = ∑ k ∈ range N, n.choose k ^ r := by
  apply sum_subset (range_mono hn)
  intro k _ hk
  simp only [mem_range,not_lt] at hk
  simp [Nat.choose_eq_zero_of_lt (show n < k by omega),hr.ne']

/-- Reflect a row near p-1 into a fixed-degree polynomial in its column. -/
private theorem reflected (p j k : ℕ) (hp : p.Prime) (hj : j < p) (hk : k < p) :
    (((p-1-j).choose k : ℕ) : ZMod p) = (-1)^k * (((k+j).choose j : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let n := p-1-j
  have hn : n+1+j = p := by dsimp [n]; omega
  have hc : (n : ZMod p)+1+(j : ZMod p)=0 := by
    have hh : ((n+1+j : ℕ) : ZMod p) = 0 := by rw [hn,ZMod.natCast_self]
    push_cast at hh
    exact hh
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < p := by omega
    have hk0 : ((k+1 : ℕ) : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk)
    have hstep : ((n.choose (k+1) : ℕ) : ZMod p) * (k+1) =
        (n.choose k : ZMod p) * ((n : ZMod p)-k) := by
      by_cases hkn : k ≤ n
      · have hh := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.choose_succ_right_eq n k)
        push_cast [hkn] at hh
        exact hh
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1),Nat.choose_eq_zero_of_lt (by omega : n < k)]
        simp
    have haux := Nat.choose_mul_succ_eq (k+j) j
    have hsmall : k+j+1-j = k+1 := by omega
    rw [hsmall,show k+j+1 = k+1+j by omega] at haux
    have haux' := congrArg (fun t : ℕ => (t : ZMod p)) haux
    push_cast at haux'
    apply mul_right_cancel₀ (b := (k : ZMod p)+1) (by simpa using hk0)
    change (n.choose (k+1) : ZMod p) * _ = _
    rw [hstep,show (n.choose k : ZMod p) = _ from ih hk',pow_succ]
    linear_combination (-1 : ZMod p)^k * haux'.symm + (-1 : ZMod p)^k * ((k+j).choose j : ZMod p) * hc

private theorem polynomial_sum (p : ℕ) (hp : p.Prime) (P : Polynomial (ZMod p))
    (hP : P.natDegree < p-1) : ∑ k ∈ range p, P.eval (k : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsum (t : ℕ) (ht : t < p-1) : ∑ k ∈ range p, (k : ZMod p)^t = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hh := FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) t (by simpa using ht)
    rw [← (ZMod.finEquiv p).toEquiv.sum_comp] at hh
    have hcast (i : Fin p) : (ZMod.finEquiv p) i = ((i : ℕ) : ZMod p) := by
      cases p with
      | zero => exact (hp.ne_zero rfl).elim
      | succ q =>
        apply Fin.ext
        change i.val = ((i.val : ℕ) : ZMod (q+1)).val
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
    simpa [hcast] using hh
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [sum_comm]
  apply sum_eq_zero
  intro t ht
  rw [← mul_sum,hsum t (by have := mem_range.mp ht; omega),mul_zero]

/-- An entire interval of the highest one-digit indices is divisible by p
for even order. The length bound comes from summing a polynomial of degree r*j. -/
theorem upper_digit_zero (r p j : ℕ) (hr : 0 < r) (he : Even r) (hp : p.Prime)
    (hj : j < p) (hdeg : j*r < p-1) : p ∣ franel r (p-1-j) := by
  have : Fact p.Prime := ⟨hp⟩
  let Q : Polynomial (ZMod p) := ∏ i ∈ range j, (Polynomial.X + Polynomial.C (1+(i : ZMod p)))
  have hQ (k : ℕ) : Q.eval (k : ZMod p) = (j.factorial : ZMod p)*((k+j).choose j : ZMod p) := by
    have hh := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.ascFactorial_eq_factorial_mul_choose k j)
    rw [Nat.ascFactorial_eq_prod_range] at hh
    push_cast at hh
    simpa [Q,Polynomial.eval_prod,add_assoc] using hh
  have hdQ : Q.natDegree ≤ j := by
    dsimp [Q]
    apply (Polynomial.natDegree_prod_le ..).trans
    calc
      _ ≤ ∑ _i ∈ range j, 1 := sum_le_sum (fun _ _ => (Polynomial.natDegree_X_add_C _).le)
      _ = j := by simp
  have hpow : (Q^r).natDegree < p-1 :=
    Polynomial.natDegree_pow_le.trans_lt (by nlinarith [Nat.mul_le_mul_left r hdQ])
  have hsum := polynomial_sum p hp (Q^r) hpow
  simp only [Polynomial.eval_pow] at hsum
  simp_rw [hQ,mul_pow] at hsum
  rw [← mul_sum] at hsum
  have hfac : (j.factorial : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr
    (fun hd => hj.not_ge (hp.dvd_factorial.mp hd))
  have hz := (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ hfac)
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [extend_sum r (p-1-j) p hr (by omega)]
  push_cast
  convert hz using 1
  apply sum_congr rfl
  intro k hk
  rw [reflected p j k hp hj (mem_range.mp hk),mul_pow,← pow_mul,Nat.mul_comm k r,pow_mul,he.neg_one_pow,one_pow,one_mul]

private theorem choose_down (n k : ℕ) :
    (((n+1).choose k : ℕ) : ℤ)*((n:ℤ)+1-k) = (n.choose k : ℤ)*(n+1) := by
  by_cases hk : k ≤ n+1
  · have h := congrArg (fun t : ℕ => (t:ℤ)) (Nat.choose_mul_succ_eq n k).symm
    push_cast [hk] at h
    exact h
  · simp [Nat.choose_eq_zero_of_lt (by omega : n+1 < k),Nat.choose_eq_zero_of_lt (by omega : n < k)]

private theorem choose_across (n k : ℕ) :
    (n.choose k : ℤ)*((n:ℤ)-k) = ((n.choose (k+1) : ℕ) : ℤ)*(k+1) := by
  by_cases hk : k ≤ n
  · have h := congrArg (fun t : ℕ => (t:ℤ)) (Nat.choose_succ_right_eq n k).symm
    push_cast [hk] at h; exact h
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k),Nat.choose_eq_zero_of_lt (by omega : n < k+1)]

/-- The three-term recurrence for fourth-order Franel numbers, verified by a
polynomial telescoping certificate. -/
theorem fourth_order_recurrence (n : ℕ) :
    (n+2)^3 * franel 4 (n+2) =
      2*(2*(n+1)+1)*(3*(n+1)^2+3*(n+1)+1)*franel 4 (n+1) +
      4*(n+1)*(4*(n+1)-1)*(4*(n+1)+1)*franel 4 n := by
  let m : ℤ := n+1
  let N : ℤ := m+1
  let A := 2*(2*m+1)*(3*m^2+3*m+1)
  let D := 4*(4*m-1)*(4*m+1)
  let S (k : ℤ) := -5*N^3*(N-1)*(15*N^2-20*N+7) +
    k*(4*N^2*(65*N^3-136*N^2+93*N-21) +
    k*(-2*N*(11*N-7)*(17*N^2-20*N+5) +
    k*(4*(69*N^3-103*N^2+45*N-5) +
    k*(-2*(4*N-3)*(13*N-5) + k*4*(4*N-3)))))
  let B (q k : ℕ) : ℤ := q.choose k
  let G (k : ℕ) := S k * (k:ℤ)^4 * (B (n+2) k)^4
  have term (k : ℕ) :
      N^4*m^3*(N^3*(B (n+2) k)^4 - A*(B (n+1) k)^4 - D*m*(B n k)^4) =
      G (k+1)-G k := by
    have h1 : B (n+2) k*(N-k) = B (n+1) k * N := by
      simpa [B,N,m] using choose_down (n+1) k
    have h2 : B (n+1) k*(m-k) = B n k*m := choose_down n k
    have h3 : B (n+2) k*(N-k)*(m-k) = B n k*m*N := by
      rw [h1]; linear_combination N*h2
    have ha : B (n+2) k*(N-k) = B (n+2) (k+1)*((k:ℤ)+1) := by
      simpa [B,N,m,add_assoc] using choose_across (n+2) k
    calc
      _ = N^7*m^3*(B (n+2) k)^4 - A*m^3*(B (n+1) k*N)^4 - D*(B n k*m*N)^4 := by ring
      _ = (S ((k:ℤ)+1)*(N-k)^4-S k*(k:ℤ)^4)*(B (n+2) k)^4 := by
        rw [← h1,← h3]
        dsimp [S,N,A,D]
        ring
      _ = S ((k:ℤ)+1)*(B (n+2) k*(N-k))^4 - S k*(k:ℤ)^4*(B (n+2) k)^4 := by ring
      _ = G (k+1)-G k := by rw [ha]; dsimp [G]; ring
  have hz := Finset.sum_congr (s₁ := range (n+3)) rfl (fun k _ => term k)
  rw [sum_range_sub] at hz
  have hright : G (n+3) - G 0 = 0 := by simp [G,B]
  rw [hright,← mul_sum] at hz
  have hnonzero : N^4*m^3 ≠ 0 := by dsimp [N,m]; positivity
  have hrec := (mul_eq_zero.mp hz).resolve_left hnonzero
  simp only [sum_sub_distrib,← mul_sum] at hrec
  have hsum (a : ℕ) (hal : a < n+3) :
      (∑ k ∈ range (n+3), (B a k)^4) = (franel 4 a : ℤ) := by
    rw [extend_sum 4 a (n+3) (by decide) hal]
    push_cast; rfl
  rw [hsum _ (by omega),hsum _ (by omega),hsum _ (by omega)] at hrec
  zify [show 1 ≤ 4*(n+1) by omega]
  dsimp [N,m,A,D] at hrec
  linarith only [hrec]


lemma rec_mod (p u : ℕ) :
    ((u:ZMod p)+2)^3 * (franel 4 (u+2) : ZMod p) =
      2*(2*((u:ZMod p)+1)+1)*(3*((u:ZMod p)+1)^2+3*((u:ZMod p)+1)+1)*
        (franel 4 (u+1) : ZMod p) +
      4*((u:ZMod p)+1)*(4*((u:ZMod p)+1)-1)*(4*((u:ZMod p)+1)+1)*
        (franel 4 u : ZMod p) := by
  have h := congrArg (fun x : ℕ => (x : ZMod p)) (fourth_order_recurrence u)
  push_cast [Nat.cast_sub (by omega : 1 ≤ 4*(u+1))] at h
  exact h

/- A global invariant. Neither division by the recurrence coefficients
nor a nonzero assumption on any Franel term is needed. -/
set_option maxHeartbeats 1600000 in
theorem flux (p u v : ℕ) (sum : u+v+2=p) :
    ((u:ZMod p)+1)^3 * (franel 4 (u+1) : ZMod p) * (franel 4 (v+1) : ZMod p) +
      4*((u:ZMod p)+1)*(4*((u:ZMod p)+1)-1)*(4*((u:ZMod p)+1)+1)*
        (franel 4 u : ZMod p)*(franel 4 v : ZMod p) = 0 := by
  induction u generalizing v with
  | zero =>
    have hv : (v:ZMod p) = -2 := by
      have h := congrArg (fun x : ℕ => (x : ZMod p)) sum
      push_cast at h
      rw [ZMod.natCast_self] at h
      linear_combination h
    have e := rec_mod p v
    rw [hv] at e
    rw [show franel 4 1 = 2 by decide, show franel 4 0 = 1 by decide]
    push_cast
    linear_combination e
  | succ u ih =>
    have hv : (v:ZMod p) = -(u:ZMod p)-3 := by
      have h := congrArg (fun x : ℕ => (x : ZMod p)) sum
      push_cast at h
      rw [ZMod.natCast_self] at h
      linear_combination h
    have e := rec_mod p v
    rw [hv] at e
    have h := ih (v+1) (by omega)
    rw [Nat.cast_succ]
    linear_combination h + (franel 4 (v+1) : ZMod p) * rec_mod p u +
      (franel 4 (u+1) : ZMod p) * e

lemma terminal {p : ℕ} (hp : p.Prime) : p ∣ franel 4 ((3*p+1)/4) := by
  have two := hp.two_le
  have t := upper_digit_zero 4 p (p-1-(3*p+1)/4) (by decide)
    (by decide) hp (by omega) (by omega)
  rwa [show p-1-(p-1-(3*p+1)/4) = (3*p+1)/4 by omega] at t

lemma triple {p a : ℕ} (d : p ∣ a) (lo : 2*p < a) (hi : a < 4*p) :
    a = 3*p := by
  obtain ⟨k, hk⟩ := d
  have kl : 2 < k := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have ku : k < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  rw [hk, show k = 3 by omega, Nat.mul_comm]

/-- At a primitive zero the backward term in the flux must vanish:
the index is singular or its reflected predecessor is a zero. -/
theorem first_reflection {n p : ℕ} (hp : p.Prime) (pos : 0 < n) (np : n < p)
    (zero : p ∣ franel 4 n) (first : ∀ i, 0 < i → i < n → ¬p ∣ franel 4 i) :
    p ∣ 4 ∨ p ∣ 4*n-1 ∨ p ∣ 4*n+1 ∨ p ∣ franel 4 (p-1-n) := by
  let : Fact p.Prime := ⟨hp⟩
  have eq := flux p (n-1) (p-1-n) (by omega)
  have e : ((n-1 : ℕ) : ZMod p) + 1 = n := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel pos]
  rw [show n-1+1=n by omega, (ZMod.natCast_eq_zero_iff ..).mpr zero, e,
    mul_zero, zero_mul, zero_add] at eq
  have nz : ¬ p ∣ franel 4 (n-1) := by
    by_cases h : n-1 = 0
    · simpa [h,franel] using hp.not_dvd_one
    exact first _ (by omega) (by omega)
  have hd : p ∣ 4*n*(4*n-1)*(4*n+1)*franel 4 (n-1)*franel 4 (p-1-n) := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast [Nat.cast_sub (by omega : 1 ≤ 4*n)]
    exact eq
  have nd := Nat.not_dvd_of_pos_of_lt pos np
  simp only [hp.dvd_mul] at hd
  tauto

theorem location {n p : ℕ} (hp : p.Prime) (pos : 0 < n)
    (zero : p ∣ franel 4 n) (first : ∀ i, 0 < i → i < n → ¬p ∣ franel 4 i) :
    2*n < p ∨ (n = (3*p+1)/4 ∧ ¬3 ∣ n) := by
  have two := hp.two_le
  have le : n ≤ (3*p+1)/4 := le_of_not_gt (fun h => first _ (by omega) h (terminal hp))
  by_cases sm : p = 2
  · right; omega
  have odd := hp.odd_of_ne_two sm
  obtain ⟨j,hj⟩ := odd
  by_cases big : 2*n < p
  · exact Or.inl big
  have low : 2*p < 4*n-1 := by omega
  have high : 4*n+1 < 4*p := by omega
  rcases first_reflection hp pos (by omega) zero first with d|d|d|d
  · have := hp.dvd_of_dvd_pow (show p ∣ 2^2 from d)
    exact (sm ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)).elim
  · have := triple d low (by omega)
    omega
  · have := triple d (by omega) high
    omega
  · have ne : p-1-n ≠ 0 := by
      intro h
      rw [h, show franel 4 0 = 1 by decide] at d
      exact hp.not_dvd_one d
    exact (first _ (by omega) (by omega) d).elim

/-- The entire earlier half can be tested by one gcd. -/
theorem clear_half {n p : ℕ} (hp : p.Prime) (e : n = (3*p+1)/4)
    (clean : p.Coprime (∏ j ∈ range ((p-1)/2+1), franel 4 j)) :
    p ∣ franel 4 n ∧ ∀ j, 0 < j → j < n → ¬p ∣ franel 4 j := by
  refine ⟨e.symm ▸ terminal hp, ?_⟩
  have two := hp.two_le
  have there : ∃ j, p ∣ franel 4 j := ⟨_,terminal hp⟩
  let u := Nat.find there
  have div : p ∣ franel 4 u := Nat.find_spec there
  have pos : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega, show franel 4 0 = 1 by decide] at div
    exact hp.not_dvd_one div
  have first : ∀ i, 0 < i → i < u → ¬p ∣ franel 4 i :=
    fun i _ h => Nat.find_min there h
  have eq : u = n := by
    rcases location hp pos div first with lt|h
    · have mem : u ∈ range ((p-1)/2+1) := mem_range.mpr (by omega)
      exact (hp.coprime_iff_not_dvd.mp clean
        (div.trans (dvd_prod_of_mem (franel 4) mem))).elim
    · exact h.1.trans e.symm
  rw [← eq]
  exact first

theorem boundary_test {n p : ℕ} (hp : p.Prime) (pos : 0 < n) (le : p ≤ 2*n) :
    (p ∣ franel 4 n ∧ ∀ j, 0 < j → j < n → ¬p ∣ franel 4 j) ↔
      (n = (3*p+1)/4 ∧ ¬3 ∣ n ∧
        p.Coprime (∏ j ∈ range ((p-1)/2+1), franel 4 j)) := by
  constructor
  · rintro ⟨hd,hf⟩
    obtain ⟨e,nd⟩ := (location hp pos hd hf).resolve_left le.not_gt
    refine ⟨e,nd,Nat.coprime_prod_right_iff.mpr ?_⟩
    intro j hj
    apply hp.coprime_iff_not_dvd.mpr
    have := mem_range.mp hj
    rcases Nat.eq_zero_or_pos j with rfl|jp
    · rw [show franel 4 0 = 1 by decide]
      exact hp.not_dvd_one
    · exact hf j jp (by omega)
  · rintro ⟨e,_,clean⟩
    exact clear_half hp e clean

private theorem coprime_witness (n C P b : ℕ) (hc : C=franel 4 n)
    (hP : ∀ k, 0 < k → k < n → franel 4 k ∣ P)
    (hb : 1 < b) (hbc : b ∣ C) (hg : b.Coprime (P % C)) : (a n).Prime := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n := b) (by omega)
  apply (primitive_iff 4 n).mpr
  have hpC := hd.trans hbc
  refine ⟨p,hp,hc ▸ hpC,?_⟩
  intro k hk hkn hpk
  have hpP := hpk.trans (hP k hk hkn)
  have hpr := ((Nat.mod_modEq P C).dvd_iff hpC).mpr hpP
  exact hp.coprime_iff_not_dvd.mp (hg.of_dvd_left hd) hpr

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
/-- Kernel verification of the finite prefix, without factoring Franel numbers.
At each step a cofactor is greater than one and coprime to the earlier product. -/
theorem finite_prefix (k : ℕ) (hk : 0 < k) (hk' : k ≤ 1800) : (a k).Prime := by
  let scan : ℕ → ℕ × ℕ × ℕ × Bool := Nat.rec (1,2,1,true) fun j st =>
    let n := j+1
    let C := st.2.1
    let P := st.2.2.1
    let g := P%C
    let u := C / C.gcd g
    let b := u / u.gcd g
    let next := (2*(2*n+1)*(3*n^2+3*n+1)*C + 4*n*(4*n-1)*(4*n+1)*st.1) / (n+1)^3
    (C,next,P*C,st.2.2.2 && decide (1<b ∧ b ∣ C ∧ b.Coprime g))
  have inv (j : ℕ) :
      (scan j).1 = franel 4 j ∧ (scan j).2.1 = franel 4 (j+1) ∧
      (scan j).2.2.1 = (∏ k ∈ range (j+1), franel 4 k) ∧
      ((scan j).2.2.2 = true → ∀ t, 0 < t → t ≤ j → (a t).Prime) := by
    induction j with
    | zero => exact ⟨by decide +revert,by decide +revert,by decide +revert,fun _ t ht h => by omega⟩
    | succ j ih =>
      obtain ⟨hu,hv,hP,hi⟩ := ih
      let C := (scan j).2.1
      let P := (scan j).2.2.1
      let u := C/C.gcd (P%C)
      let b := u/u.gcd (P%C)
      refine ⟨hv,?_,?_,?_⟩
      · change _ / (j+2)^3 = franel 4 (j+2)
        apply Nat.div_eq_of_eq_mul_left (by positivity)
        change 2*(2*(j+1)+1)*(3*(j+1)^2+3*(j+1)+1)*(scan j).2.1 +
          4*(j+1)*(4*(j+1)-1)*(4*(j+1)+1)*(scan j).1 = _
        rw [hu,hv]
        rw [Nat.mul_comm (franel 4 (j+2))]
        exact (fourth_order_recurrence j).symm
      · change (scan j).2.2.1*(scan j).2.1 = _
        rw [prod_range_succ,hP,hv]
      · intro h t ht hle
        change ((scan j).2.2.2 && decide (1<b ∧ b ∣ C ∧ b.Coprime (P%C))) = true at h
        obtain ⟨hold,hcheck⟩ := Bool.and_eq_true_iff.mp h
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact hi hold t ht (by omega)
        · obtain ⟨hbig,hd,hg⟩ := of_decide_eq_true hcheck
          apply coprime_witness (j+1) C P b hv _ hbig hd hg
          intro i _ hil
          rw [show P = _ from hP]
          exact dvd_prod_of_mem _ (mem_range.mpr hil)
  exact (inv 1800).2.2.2 (by decide +kernel) k hk hk'


lemma explicit_candidate {p n : ℕ} (hp : p.Prime) (hn : 1 < n) :
    n = (3*p+1)/4 ↔ ¬3 ∣ n ∧
        p = (if n%3 = 1 then (4*n-1)/3 else (4*n+1)/3) := by
  by_cases sm : p = 2
  · subst p
    split <;> omega
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two sm
  split <;> omega

/-- Smooth values can only work via a single explicit boundary prime.
It is enough to test the product through half the prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1800 < n → (∀ p : ℕ, p.Prime → p ∣ franel 4 n → p ≤ 2*n) →
    let q := if n%3 = 1 then (4*n-1)/3 else (4*n+1)/3
    ¬3 ∣ n ∧ q.Prime ∧ q.Coprime (∏ j ∈ range ((q-1)/2+1), franel 4 j)

/-- In the large-factor case, look only above 2n and only when
the unique small candidate fails. -/
def H2 : Prop :=
  ∀ n : ℕ, 1800 < n → (∃ p : ℕ, p.Prime ∧ p ∣ franel 4 n ∧ 2*n < p) →
    let q := if n%3 = 1 then (4*n-1)/3 else (4*n+1)/3
    ¬ (¬3 ∣ n ∧ q.Prime ∧ q.Coprime (∏ j ∈ range ((q-1)/2+1), franel 4 j)) →
      ∃ p : ℕ, p.Prime ∧ 2*n < p ∧ p ∣ franel 4 n ∧
        ∀ j, 0 < j → j < n → ¬p ∣ franel 4 j

theorem main : H1 → H2 → type_of% @OeisA242174.conjecture_1 := by
  intro small large n hn
  by_cases lo : n ≤ 1800
  · exact finite_prefix n hn lo
  let q := if n%3 = 1 then (4*n-1)/3 else (4*n+1)/3
  apply (primitive_iff 4 n).mpr
  by_cases ok : ¬3 ∣ n ∧ q.Prime ∧ q.Coprime (∏ j ∈ range ((q-1)/2+1), franel 4 j)
  · obtain ⟨d,hp,hc⟩ := ok
    have eq := (explicit_candidate hp (by omega : 1 < n)).mpr ⟨d,rfl⟩
    exact ⟨q,hp,clear_half hp eq hc⟩
  have big : ∃ p : ℕ, p.Prime ∧ p ∣ franel 4 n ∧ 2*n < p := by
    by_contra! no
    exact ok (small n (by omega) no)
  obtain ⟨p,hp,_,hd,first⟩ := large n (by omega) big ok
  exact ⟨p,hp,hd,first⟩

/-- Both branches are necessary as well as sufficient. -/
theorem necessary (h : type_of% @OeisA242174.conjecture_1) : H1 ∧ H2 := by
  have alt (n : ℕ) (hn : 1800 < n) :
      let q := if n%3 = 1 then (4*n-1)/3 else (4*n+1)/3
      (¬3 ∣ n ∧ q.Prime ∧ q.Coprime (∏ j ∈ range ((q-1)/2+1), franel 4 j)) ∨
      ∃ p : ℕ, p.Prime ∧ 2*n < p ∧ p ∣ franel 4 n ∧
        ∀ j, 0 < j → j < n → ¬p ∣ franel 4 j := by
    intro q
    obtain ⟨p,hp,div,first⟩ := (primitive_iff 4 n).mp (h n (by omega))
    rcases lt_or_ge (2*n) p with gt | le
    · exact Or.inr ⟨p,hp,gt,div,first⟩
    obtain ⟨eq,nd,cop⟩ := (boundary_test hp (by omega : 0 < n) le).mp ⟨div,first⟩
    have pq : p = q := ((explicit_candidate hp (by omega : 1 < n)).mp eq).2
    exact Or.inl ⟨nd, pq ▸ hp, pq ▸ cop⟩
  constructor
  · intro n hn sm
    rcases alt n hn with ok|⟨p,hp,gt,div,_⟩
    · exact ok
    exact (gt.not_ge (sm p hp div)).elim
  · intro n hn _ _ no
    exact (alt n hn).resolve_left no

end OMA.R_OeisA242174_conjecture_1_R2
