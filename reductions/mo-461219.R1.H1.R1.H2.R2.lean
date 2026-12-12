import OMAReductions.R_mo_461219_R1_H1_R1

-- Reduction mo-461219.R1.H1.R1.H2.R2 of step mo-461219.R1.H1.R1.H2
-- Credit: @vovakirdan

/-!
# Bounding the powers of two in the divisor sums

Write n = 2^a r with r odd. For any odd x, the power of two in
the divisor sum is at most 2x. The only prime power that can cost
more than its size is a Mersenne prime to exponent one. The gap
between successive Mersenne primes absorbs all those excesses.

If x has no prime divisor congruent to seven modulo eight, the
square of that power of two is at most 12x. Only 3 and 11 need
exceptional weights. These estimates give the bounds below in terms
of r. When r is one, the upper neighbour cannot have a prime seven
modulo eight, leaving just six powers of two to check in the kernel.
-/

namespace OMA.R_mo_461219_R1_H1_R1_H2_R2
open Finset Nat
open scoped Nat

lemma block_cost (p e : ℕ) (hp : 3 ≤ p) (ho : Odd p) :
    2 * ordProj[2] (∑ i ∈ range (e+1), p^i) ≤ ordProj[2] (p+1) * (e+1) := by
  let S := ∑ i ∈ range (e+1), p^i
  have hs : 0 < S := geom_sum_pos (Nat.zero_le p) (by omega)
  rcases Nat.even_or_odd e with he|he
  · have hso : Odd S := by
      unfold S
      rw [Finset.odd_sum_iff_odd_card_odd, Finset.filter_true_of_mem (by
        intro i _; exact ho.pow), card_range]
      exact Nat.odd_iff.mpr (by rw [Nat.even_iff] at he; omega)
    have hzero : S.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.odd_iff] at hso; omega)
    have hpos := prime_two.factorization_pos_of_dvd (show p+1 ≠ 0 by omega)
      (by rw [Nat.odd_iff] at ho; omega)
    have hle : 2 ≤ 2^((p+1).factorization 2) :=
      (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hpos)
    change 2*2^(S.factorization 2) ≤ _
    rw [hzero,pow_zero,mul_one]
    exact hle.trans (Nat.le_mul_of_pos_right _ (by omega))
  · have ht := padicValNat.pow_two_sub_one (show 1 < p by omega)
      (by rw [Nat.odd_iff] at ho; omega) (show e+1 ≠ 0 by omega)
      (by rw [Nat.even_iff]; rw [Nat.odd_iff] at he; omega)
    rw [← geom_sum_mul_of_one_le (show 1 ≤ p by omega),
      ← Nat.factorization_def _ prime_two, ← Nat.factorization_def _ prime_two,
      ← Nat.factorization_def _ prime_two, ← Nat.factorization_def _ prime_two,
      Nat.factorization_mul hs.ne' (by omega), Finsupp.add_apply] at ht
    have hh : S.factorization 2 + 1 = (p+1).factorization 2 + (e+1).factorization 2 := by
      change S.factorization 2 + (p-1).factorization 2 + 1 = (p+1).factorization 2 + (p-1).factorization 2 + (e+1).factorization 2 at ht
      omega
    change 2*2^(S.factorization 2) ≤ _
    rw [← _root_.pow_succ',hh,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.ordProj_le 2 (by omega))

lemma exponent_cost (p e : ℕ) (hp : 3 ≤ p) :
    (e+2)^2 ≤ 4*p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ p e]
    nlinarith only [ih, Nat.mul_le_mul_left (p^e) hp, Nat.zero_le e, Nat.zero_le (e^2)]

lemma linear_block (p e : ℕ) (hp : 3 ≤ p) (ho : Odd p) (he : 0 < e) :
    ordProj[2] (∑ i ∈ range (e+1), p^i) ≤ p^e ∨
      (ordProj[2] (p+1) = p+1 ∧ e = 1 ∧
        ordProj[2] (∑ i ∈ range (e+1), p^i) ≤ p+1) := by
  have h := block_cost p e hp ho
  have hh : ordProj[2] (p+1) ≤ p+1 := Nat.ordProj_le 2 (by omega)
  by_cases h1 : e = 1
  · subst e; rw [pow_one]; omega
  · left
    have hl : (p+1)*(e+1) ≤ 2*p^e := by
      have h2 : 2 ≤ e := by omega
      clear he h h1
      induction e, h2 using Nat.le_induction with
      | base => nlinarith
      | succ e he ih =>
        rw [pow_succ]
        have hx := Nat.mul_le_mul_right p ih
        nlinarith [Nat.mul_le_mul_left ((p+1)*(e+1)) hp]
    have h' := Nat.mul_le_mul_right (e+1) hh
    omega

lemma ratio_step {p B A X : ℕ} (hB : 3 ≤ B) (h : B ≤ p)
    (ih : 2*p*A ≤ (2*p+2)*X) :
    (B-1)*((p+1)*A) ≤ (B+1)*(p*X) := by
  have hh : p*A ≤ (p+1)*X := by nlinarith
  have hs : (B-1)*(p+1)*(p+1) ≤ (B+1)*p*p := by
    have he : B-1+1=B := by omega
    nlinarith only [congrArg (fun z => z*(p+1)*(p+1)) he,
      Nat.mul_le_mul_right (2*p+1) h, Nat.zero_le p]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
  nlinarith only [Nat.mul_le_mul_left ((B-1)*(p+1)) hh, Nat.mul_le_mul_right X hs]

lemma cost_prod (s : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ p ∈ s, 3 ≤ p ∧ Odd p ∧ 0 < e p)
    (B : ℕ) (hB : 3 ≤ B)
    (bad : ∀ p ∈ s, ordProj[2] (p+1) = p+1 → B ≤ p) :
    (B-1)*(∏ p ∈ s, ordProj[2] (∑ i ∈ range (e p+1), p^i)) ≤
      (B+1)*(∏ p ∈ s,p^(e p)) := by
  induction s using Finset.induction_on_min generalizing B with
  | empty => simp; omega
  | insert p s hlt ih =>
    have hp : p ∉ s := fun hmem => lt_irrefl _ (hlt p hmem)
    obtain ⟨hp3,ho,he⟩ := h p (mem_insert_self _ _)
    have h' := fun q hq => h q (mem_insert_of_mem hq)
    rw [prod_insert hp,prod_insert hp]
    rcases linear_block p (e p) hp3 ho he with hl|⟨heq,he1,hcost⟩
    · have htail := ih h' B hB (fun q hq => bad q (mem_insert_of_mem hq))
      rw [mul_left_comm (B-1),mul_left_comm (B+1)]
      exact Nat.mul_le_mul hl htail
    · have bp := bad p (mem_insert_self _ _) heq
      have hnext : ∀ q ∈ s, ordProj[2] (q+1) = q+1 → 2*p+1 ≤ q := by
        intro q hq hq1
        have hpp := hlt q hq
        have hl : (p+1).factorization 2 < (q+1).factorization 2 := by
          by_contra hn
          have hd := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hn)
          omega
        have hd := Nat.pow_le_pow_right (by decide : 0 < 2) (show (p+1).factorization 2 + 1 ≤ (q+1).factorization 2 from hl)
        rw [pow_succ] at hd
        omega
      have htail := ih h' (2*p+1) (by omega) hnext
      rw [Nat.add_sub_cancel] at htail
      rw [show p^(e p) = p by rw [he1,pow_one]]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcost)).trans (ratio_step hB bp htail)

lemma top_two (p : ℕ) (h : ¬ 8 ∣ p) : ordProj[2] p ≤ 4 := by
  have hh : p.factorization 2 ≤ 2 := by
    by_contra ht
    exact h ((pow_dvd_pow 2 (show 3 ≤ p.factorization 2 by omega)).trans (Nat.ordProj_dvd p 2))
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hh

lemma upper_weight (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (h7 : p%8 ≠ 7) :
    (ordProj[2] (p+1))^2 ≤
      (if p=3 then 6 else 1) * (if p=11 then 2 else 1) * p := by
  have ht := top_two (p+1) (by omega)
  have hs : (ordProj[2] (p+1))^2 ≤ 16 := Nat.pow_le_pow_left ht 2
  by_cases h3 : p=3
  · subst p; exact hs.trans (by decide)
  by_cases h11 : p=11
  · subst p; exact hs.trans (by decide)
  rw [if_neg h3,if_neg h11,one_mul,one_mul]
  by_cases hlow : 16 ≤ p
  · exact hs.trans hlow
  have hsml : p = 5 ∨ p = 13 := by
    have hh : p ≤ 15 := by omega
    have H : ∀ a : Fin 16, a.val.Prime → 3 ≤ a.val → a.val % 8 ≠ 7 → a.val ≠ 3 → a.val ≠ 11 → a.val = 5 ∨ a.val = 13 := by decide
    exact H ⟨p,by omega⟩ hp hp3 h7 h3 h11
  have h4 : ¬4 ∣ p+1 := by omega
  have hfact : (p+1).factorization 2 ≤ 1 := by
    by_contra h
    exact h4 ((pow_dvd_pow 2 (show 2 ≤ (p+1).factorization 2 by omega)).trans (Nat.ordProj_dvd (p+1) 2))
  have hl : ordProj[2] (p+1) ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hfact
  exact (Nat.pow_le_pow_left hl 2).trans (show 4 ≤ p by omega)

lemma upper_block (p e : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (ho : Odd p) (h7 : p%8 ≠ 7) (he : 0 < e) :
    (ordProj[2] (∑ i ∈ range (e+1), p^i))^2 ≤
      (if p=3 then 6 else 1) * (if p=11 then 2 else 1) * p^e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hu := Nat.pow_le_pow_left (block_cost p (k+1) hp3 ho) 2
  rw [mul_pow,mul_pow] at hu
  have hv := Nat.mul_le_mul (upper_weight p hp hp3 h7) (exponent_cost p k hp3)
  rw [pow_succ p k]
  nlinarith only [hu,hv]

lemma sigma_parts (x : ℕ) (hx : 0 < x) :
    ordProj[2] (∑ d ∈ x.divisors, d) =
    ∏ p ∈ x.primeFactors, ordProj[2] (∑ i ∈ range (x.factorization p+1), p^i) := by
  rw [Nat.sum_divisors hx.ne']
  change 2 ^ (∏ p ∈ x.primeFactors, ∑ i ∈ range (x.factorization p+1), p^i).factorization 2 = _
  rw [Nat.factorization_prod_apply (fun p _ => (geom_sum_pos (Nat.zero_le p) (by omega)).ne'), Finset.prod_pow_eq_pow_sum]

lemma odd_factor {x p : ℕ} (hx : Odd x) (h : p ∈ x.primeFactors) :
    3 ≤ p ∧ Odd p ∧ 0 < x.factorization p := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp h
  have ho := hx.of_dvd_nat hd
  refine ⟨?_,ho,hp.factorization_pos_of_dvd hn hd⟩
  have := hp.two_le
  rw [Nat.odd_iff] at ho
  omega

theorem sigma_linear (x : ℕ) (hx : Odd x) :
    ordProj[2] (∑ d ∈ x.divisors,d) ≤ 2*x := by
  have h := cost_prod x.primeFactors (fun p => x.factorization p)
    (fun p hp => odd_factor hx hp) 3 le_rfl (fun p hp _ => (odd_factor hx hp).1)
  rw [← sigma_parts x hx.pos, ← Nat.prod_primeFactors_pow_factorization hx.pos.ne'] at h
  omega

theorem sigma_square (x : ℕ) (hx : Odd x)
    (h7 : ∀ p : ℕ, p.Prime → p ∣ x → p%8 ≠ 7) :
    (ordProj[2] (∑ d ∈ x.divisors,d))^2 ≤ 12*x := by
  rw [sigma_parts x hx.pos, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ x.primeFactors,
          ((if p=3 then 6 else 1)*(if p=11 then 2 else 1)*p^(x.factorization p)) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      obtain ⟨hp3,ho,he⟩ := odd_factor hx hp
      have h := Nat.prime_of_mem_primeFactors hp
      exact upper_block p _ h hp3 ho (h7 p h (Nat.dvd_of_mem_primeFactors hp)) he
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hx.pos.ne',
        Finset.prod_ite_eq',Finset.prod_ite_eq']
      split_ifs <;> omega

lemma sum_pos {n : ℕ} (h : 0 < n) : 0 < ∑ d ∈ n.divisors, d := by
  exact lt_of_lt_of_le h (Finset.single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl n,h.ne'⟩))

lemma two_part_dvd {a r n : ℕ} (ha : 0 < a) (hn : n = 2^a*r) :
    (2^a)^2 ∣ 2*n*n.totient := by
  have hd : 2^a ∣ n := ⟨r,hn⟩
  have ht := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime_pow Nat.prime_two ha, show 2-1=1 by decide, mul_one] at ht
  have h' : 2^a ∣ 2*n.totient := by
    have hh := Nat.mul_dvd_mul_left 2 ht
    rwa [← _root_.pow_succ',Nat.sub_add_cancel ha] at hh
  rw [sq,mul_comm 2 n,mul_assoc]
  exact mul_dvd_mul hd h'

lemma two_bound {a r n : ℕ} (ha : 0 < a) (hn : n = 2^a*r) (hn6 : 6 ≤ n)
    (hd : 2*n*n.totient ∣ (∑ d ∈ (2*n-1).divisors,d)*(∑ d ∈ (2*n+1).divisors,d)) :
    n^2 ≤ r^2*(ordProj[2] (∑ d ∈ (2*n-1).divisors,d) *
      ordProj[2] (∑ d ∈ (2*n+1).divisors,d)) := by
  have hdiv := (two_part_dvd ha hn).trans hd
  rw [← pow_mul] at hdiv
  have hl := sum_pos (show 0 < 2*n-1 by omega)
  have hr := sum_pos (show 0 < 2*n+1 by omega)
  have ht := (prime_two.pow_dvd_iff_dvd_ordProj (Nat.mul_pos hl hr).ne').mp hdiv
  rw [Nat.ordProj_mul 2 hl.ne' hr.ne',pow_mul] at ht
  have hle := Nat.le_of_dvd (by positivity) ht
  calc
    n^2 = r^2*(2^a)^2 := by rw [hn]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hle

lemma bound_plus {a r n : ℕ} (ha : 0 < a) (hn : n = 2^a*r) (hn6 : 6 ≤ n)
    (hd : 2*n*n.totient ∣ (∑ d ∈ (2*n-1).divisors,d)*(∑ d ∈ (2*n+1).divisors,d))
    (h7 : ∀ p : ℕ, p.Prime → p ∣ 2*n+1 → p%8 ≠ 7) :
    n ≤ 384*r^4 := by
  have hv := sigma_square (2*n+1) (by rw [Nat.odd_iff]; omega) h7
  have hu := sigma_linear (2*n-1) (by rw [Nat.odd_iff]; omega)
  have hpair := Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) hv
  have hsmall : (2*(2*n-1))^2*(12*(2*n+1)) ≤ 384*n^3 := by
    have H : 2*n-1+1=2*n := by omega
    have hb : (2*n-1)*(2*n+1) ≤ 4*n^2 := by
      nlinarith only [congrArg (fun z => z*(2*n+1)) H]
    have hc := Nat.mul_le_mul (show 2*n-1 ≤ 2*n by omega) hb
    nlinarith only [hc]
  have hw := Nat.pow_le_pow_left (two_bound ha hn hn6 hd) 2
  rw [mul_pow,mul_pow] at hw
  have hz := Nat.mul_le_mul_left ((r^2)^2) (hpair.trans hsmall)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^3 from pow_pos (by omega) _)
  nlinarith only [hw,hz]

lemma bound_both {a r n : ℕ} (ha : 0 < a) (hn : n = 2^a*r) (hn6 : 6 ≤ n)
    (hd : 2*n*n.totient ∣ (∑ d ∈ (2*n-1).divisors,d)*(∑ d ∈ (2*n+1).divisors,d))
    (h₁ : ∀ p : ℕ, p.Prime → p ∣ 2*n-1 → p%8 ≠ 7)
    (h₂ : ∀ p : ℕ, p.Prime → p ∣ 2*n+1 → p%8 ≠ 7) :
    n ≤ 24*r^2 := by
  have hxy := Nat.mul_le_mul (sigma_square (2*n-1) (by rw [Nat.odd_iff]; omega) h₁)
    (sigma_square (2*n+1) (by rw [Nat.odd_iff]; omega) h₂)
  rw [← mul_pow] at hxy
  have hb : 12*(2*n-1)*(12*(2*n+1)) ≤ (24*n)^2 := by
    have H : 2*n-1+1=2*n := by omega
    nlinarith only [congrArg (fun z => z*(2*n+1)) H]
  have ht := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp (hxy.trans hb)
  have hh := (two_bound ha hn hn6 hd).trans (Nat.mul_le_mul_left _ ht)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  nlinarith only [hh]

lemma nonsquare {a r n p : ℕ} (hn : n = 2^a*r) (hp : p.Prime)
    (h7 : p%8=7) (hd : p ∣ 2*n+1) : ¬ IsSquare (r : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr h7)
  have hh := (ZMod.natCast_eq_zero_iff (2*n+1) p).mpr hd
  rw [hn] at hh
  push_cast at hh
  intro hr
  have h := hs.mul ((hs.pow a).mul hr)
  rw [eq_neg_of_add_eq_zero_left hh] at h
  exact ZMod.exists_sq_eq_neg_one_iff.mp h (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem pure_two (a : ℕ) (ha : 0 < a) (h6 : 6 ≤ 2^a)
    (hd : 2*2^a*(2^a).totient ∣ (∑ d ∈ (2*2^a-1).divisors,d)*(∑ d ∈ (2*2^a+1).divisors,d)) :
    (2*2^a-1).Prime := by
  have hform : 2^a = 2^a*1 := by simp
  have h : 2^a ≤ 384*1^4 := by
    apply bound_plus ha hform h6 hd
    exact fun p hp hpd h7 => nonsquare hform hp h7 hpd (by simp)
  have hu : a ≤ 8 := by
    by_contra ht
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ a by omega)
    omega
  have hl : 3 ≤ a := by
    by_contra ht
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 2 by omega)
    omega
  revert hd
  interval_cases a <;> decide +kernel

/-- The input is at most quadratic in its odd part. -/
def H1 : Prop :=
  ∀ n a r : ℕ, 6 ≤ n → 0 < a → 3 ≤ r → Odd r → n = 2^a*r → n ≤ 24*r^2 →
    (∀ p k : ℕ, p.Prime → n=k*p → p < 8*k+4) →
    (2*n*Nat.totient n ∣ (∑ d ∈ (2*n-1).divisors,d)*(∑ d ∈ (2*n+1).divisors,d)) →
    (2*n-1).Prime

/-- Only the lower neighbour has a prime seven modulo eight.
In this branch the input is at most quartic in its odd part. -/
def H2 : Prop :=
  ∀ n a r : ℕ, 6 ≤ n → 0 < a → 3 ≤ r → Odd r → n = 2^a*r →
    24*r^2 < n → n ≤ 384*r^4 →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2*n-1 ∧ p%8=7) →
    (∀ p : ℕ, p.Prime → p ∣ 2*n+1 → p%8 ≠ 7) →
    (∀ p k : ℕ, p.Prime → n=k*p → p < 8*k+4) →
    (2*n*Nat.totient n ∣ (∑ d ∈ (2*n-1).divisors,d)*(∑ d ∈ (2*n+1).divisors,d)) →
    (2*n-1).Prime

/-- An upper-neighbour prime seven modulo eight witnesses a quadratic
nonresidue of the odd part. -/
def H3 : Prop :=
  ∀ n a r : ℕ, 6 ≤ n → 0 < a → 3 ≤ r → Odd r → n = 2^a*r → 24*r^2 < n →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2*n+1 ∧ p%8=7 ∧ ¬ IsSquare (r : ZMod p)) →
    (∀ p k : ℕ, p.Prime → n=k*p → p < 8*k+4) →
    (2*n*Nat.totient n ∣ (∑ d ∈ (2*n-1).divisors,d)*(∑ d ∈ (2*n+1).divisors,d)) →
    (2*n-1).Prime

theorem main : H1 → H2 → H3 → OMA.R_mo_461219_R1_H1_R1.H2 := by
  intro small lower upper n hn he hfac hd
  obtain ⟨a,r,hr,hf⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have ha : 0 < a := by
    by_contra ht
    rw [show a=0 by omega,pow_zero,one_mul] at hf
    exact (Nat.not_even_iff_odd.mpr hr) (hf ▸ he)
  by_cases hone : r=1
  · subst r
    rw [mul_one] at hf
    subst n
    exact pure_two a ha hn hd
  have hr3 : 3 ≤ r := by have := hr.pos; rw [Nat.odd_iff] at hr; omega
  by_cases hb : n ≤ 24*r^2
  · exact small n a r hn ha hr3 hr hf hb hfac hd
  by_cases hplus : ∀ p : ℕ, p.Prime → p ∣ 2*n+1 → p%8 ≠ 7
  · have hl : ∃ p : ℕ, p.Prime ∧ p ∣ 2*n-1 ∧ p%8=7 := by
      by_contra h
      push Not at h
      exact hb (bound_both ha hf hn hd h hplus)
    exact lower n a r hn ha hr3 hr hf (lt_of_not_ge hb)
      (bound_plus ha hf hn hd hplus) hl hplus hfac hd
  · push Not at hplus
    obtain ⟨p,hp,hpd,h7⟩ := hplus
    exact upper n a r hn ha hr3 hr hf (lt_of_not_ge hb)
      ⟨p,hp,hpd,h7,nonsquare hf hp h7 hpd⟩ hfac hd

end OMA.R_mo_461219_R1_H1_R1_H2_R2
