import OMAReductions.R_arxiv_2506_01830_R2_H2_R1

/-!
# A cubic upper bound for the divisor sum of an odd number

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2506.01830
Adapted from the geometric sum identity and maximal prime induction by
@Air-crypto in https://github.com/lefttosolve2/open-math-agents/pull/175412 (via LTS Wiki).

The j-th odd prime is at least 3j - 2. With 3 handled separately,
at most one odd prime lies in each block [3r,3r+2]. For p > 2,
(p/(p-1))^3 < (p+1)/(p-2), so the cubic bound telescopes.
The first two prime factors have their own weights to keep the
constant below 4. All comparisons below are over the naturals.
-/

namespace OddSigmaCube

/-- Twenty-four times the bound on the cubed ratio for c prime factors. -/
def weight : ℕ → ℕ
  | 0 => 24
  | 1 => 81
  | m + 2 => 32 * (3 * m + 5)

/-- A lower bound on p-1 given c smaller odd primes. -/
def floorP : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | m + 2 => 3 * m + 6

lemma weight_lt (c : ℕ) (hc : 0 < c) : weight c < 24 * (4 * c) := by
  cases c with
  | zero => omega
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      change 32 * (3 * n + 5) < 24 * (4 * (n + 2))
      omega

lemma weight_step (c : ℕ) :
    weight c * (floorP c + 1)^3 ≤ weight (c + 1) * (floorP c)^3 := by
  cases c with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      change 32 * (3 * n + 5) * (3 * n + 6 + 1)^3 ≤
        32 * (3 * (n + 1) + 5) * (3 * n + 6)^3
      ring_nf
      omega

lemma residue {p : ℕ} (hp : p.Prime) (h : Odd p) :
    3 ≤ p ∧ (p = 3 ∨ p % 3 ≠ 0) ∧ p % 2 = 1 := by
  have h2 := hp.two_le
  have hodd := Nat.odd_iff.mp h
  refine ⟨by omega, ?_, hodd⟩
  by_cases he : p % 3 = 0
  · have hdiv := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  · exact Or.inr he

lemma block_inj {a b : ℕ} (ha : a.Prime ∧ Odd a) (hb : b.Prime ∧ Odd b)
    (he : (if a = 3 then 0 else a / 3) = (if b = 3 then 0 else b / 3)) : a = b := by
  obtain ⟨ha3, ham, hao⟩ := residue ha.1 ha.2
  obtain ⟨hb3, hbm, hbo⟩ := residue hb.1 hb.2
  by_cases ha' : a = 3
  · rw [if_pos ha'] at he
    split at he <;> omega
  by_cases hb' : b = 3
  · rw [if_neg ha', if_pos hb'] at he
    omega
  rw [if_neg ha', if_neg hb'] at he
  have ha1 := ham.resolve_left ha'
  have hb1 := hbm.resolve_left hb'
  have close : a ≤ b + 1 ∧ b ≤ a + 1 := by omega
  omega

lemma lower_prime (s : Finset ℕ) (p : ℕ)
    (hmax : ∀ q ∈ s, q < p) (hp : p.Prime ∧ Odd p)
    (hs : ∀ q ∈ s, q.Prime ∧ Odd q) : floorP s.card + 1 ≤ p := by
  obtain ⟨hp3, hmod, hodd⟩ := residue hp.1 hp.2
  by_cases hzero : s.card = 0
  · rw [hzero]
    exact hp3
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
  have hq3 := (residue (hs q hq).1 (hs q hq).2).1
  have hlt := hmax q hq
  have hp5 : 5 ≤ p := by omega
  have hc : s.card ≤ p / 3 := by
    have bound : s.card ≤ (Finset.range (p / 3)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ℕ => if a = 3 then 0 else a / 3)
      · intro a ha
        obtain ⟨ha3, ham, hao⟩ := residue (hs a ha).1 (hs a ha).2
        have hal := hmax a ha
        apply Finset.mem_range.mpr
        change (if a = 3 then 0 else a / 3) < p / 3
        have hne : (if a = 3 then 0 else a / 3) ≠ (if p = 3 then 0 else p / 3) :=
          fun he => hal.ne (block_inj (hs a ha) hp he)
        rw [if_neg (show p ≠ 3 by omega)] at hne
        split_ifs at hne ⊢ <;> omega
      · intro a ha b hb he
        exact block_inj (hs a ha) (hs b hb) he
    simpa using bound
  cases heq : s.card with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact hp5
    | succ k =>
      change 3 * k + 6 + 1 ≤ p
      omega

lemma geom (p e : ℕ) :
    (∑ i ∈ Finset.range (e+1), p^i) * p + 1 =
      (∑ i ∈ Finset.range (e+1), p^i) + p^(e+1) := by
  induction e with
  | zero => simp [Nat.add_comm]
  | succ e ih =>
    have step : (∑ i ∈ Finset.range (e+1+1), p^i) =
        (∑ i ∈ Finset.range (e+1), p^i) + p^(e+1) := Finset.sum_range_succ _ _
    rw [step, pow_succ p (e+1)]
    nlinarith only [ih]

lemma local_bound (p e c : ℕ) (hp : floorP c + 1 ≤ p) :
    weight c * (∑ i ∈ Finset.range (e+1), p^i)^3 ≤ weight (c+1) * (p^e)^3 := by
  let G := ∑ i ∈ Finset.range (e+1), p^i
  let X := p^e
  have hX : X ≤ G := Finset.single_le_sum (f := fun i : ℕ => p^i)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))
  have eq := geom p e
  rw [pow_succ] at eq
  change G*p + 1 = G + X*p at eq
  have lin : floorP c * G ≤ (floorP c + 1) * X := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hX
    rw [hd] at eq ⊢
    nlinarith only [eq, Nat.mul_le_mul_right d hp]
  have hpos : 0 < floorP c := by
    cases c with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n => change 0 < 3 * n + 6; omega
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hpos 3)
  calc
    _ = weight c * (floorP c * G)^3 := by ring
    _ ≤ weight c * ((floorP c + 1) * X)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lin 3)
    _ = (weight c * (floorP c + 1)^3) * X^3 := by ring
    _ ≤ (weight (c+1) * (floorP c)^3) * X^3 := Nat.mul_le_mul_right _ (weight_step c)
    _ = _ := by ring

lemma product_bound (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Odd p) :
    24 * (∏ p ∈ s, (∑ i ∈ Finset.range (e p + 1), p^i))^3 ≤
      weight s.card * (∏ p ∈ s, p^(e p))^3 := by
  induction s using Finset.induction_on_max with
  | empty => simp [weight]
  | insert p s hmax ih =>
    have pn : p ∉ s := fun h => (hmax p h).false
    have old := fun q (h : q ∈ s) => hs q (Finset.mem_insert_of_mem h)
    have lo := lower_prime s p hmax (hs p (Finset.mem_insert_self _ _)) old
    have localP := local_bound p (e p) s.card lo
    have prod := ih old
    simp only [Finset.prod_insert pn, Finset.card_insert_of_notMem pn, mul_pow]
    calc
      _ = (∑ i ∈ Finset.range (e p + 1), p^i)^3 *
          (24 * (∏ q ∈ s, (∑ i ∈ Finset.range (e q + 1), q^i))^3) := by ring
      _ ≤ (∑ i ∈ Finset.range (e p + 1), p^i)^3 *
          (weight s.card * (∏ q ∈ s, q^(e q))^3) := Nat.mul_le_mul_left _ prod
      _ = (weight s.card * (∑ i ∈ Finset.range (e p + 1), p^i)^3) *
          (∏ q ∈ s, q^(e q))^3 := by ring
      _ ≤ (weight (s.card + 1) * (p^(e p))^3) *
          (∏ q ∈ s, q^(e q))^3 := Nat.mul_le_mul_right _ localP
      _ = _ := by ring

end OddSigmaCube

theorem OMA.solution : OMA.R_arxiv_2506_01830_R2_H2_R1.H1 := by
  intro n ho hn
  have hn0 : n ≠ 0 := by omega
  have hp := OddSigmaCube.product_bound n.primeFactors n.factorization (by
    intro p h
    obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp h
    have ne : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat dvd
    exact ⟨pr, pr.odd_of_ne_two ne⟩)
  have hc : 0 < n.primeFactors.card := Finset.card_pos.mpr
    ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd n, hn0⟩⟩
  have hsum : 24 * (ArithmeticFunction.sigma 1 n)^3 ≤
      OddSigmaCube.weight n.primeFactors.card * n^3 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn0]
    conv_rhs => rhs; rw [Nat.prod_primeFactors_pow_factorization hn0]
    exact hp
  have hlt := Nat.mul_lt_mul_of_pos_right (OddSigmaCube.weight_lt _ hc)
    (show 0 < n^3 by positivity)
  rw [mul_assoc 24] at hlt
  exact lt_of_not_ge (fun h => (not_le_of_gt (lt_of_le_of_lt hsum hlt)) (Nat.mul_le_mul_left 24 h))
