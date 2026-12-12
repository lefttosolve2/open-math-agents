import OMAReductions.R_oeis_a100826_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/162610 (via LTS Wiki)

/-!
# A100826 is a permutation, subject only to two classical prime estimates

Leroy Quet's sequence chooses the gcd-th unused positive integer.
Suppose it misses a value. The parent reduction forces every large prime
index to be fixed. At a fixed prime p the preceding gcd is one plus the
number of earlier values at least p. This count changes by at most one
per index. Many fixed primes just below p give both a lower and an upper
bound for that gcd. Consequently the integer quotient (p−1)/gcd changes
by less than one across every sufficiently late prime gap. A constant
quotient larger than two is impossible.

The first estimate (dyadic prime counts) is proved here with a quantitative
Bertrand argument. The second (a prime gap bound) follows from the theorem
of Baker, Harman and Pintz but still needs to be formalized. The conjectured
coprime density is a separate question.
-/

namespace QuetDyadic
open Nat Finset

/-- A purely integral bound for the fixed power of a logarithm used below. -/
private lemma log_power (k : ℕ) (hk : 100 ≤ k) :
    (8 * (k+1)) ^ 6 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h₀ : 10 * (8*(k+1+1)) ≤ 11 * (8*(k+1)) := by omega
    have h := Nat.pow_le_pow_left h₀ 6
    rw [mul_pow 10 _ _, mul_pow 11 _ _] at h
    apply (Nat.mul_lt_mul_left (by decide : 0 < 10^6)).mp
    refine h.trans_lt ?_
    calc
      _ < 11^6 * 2^k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (10^6 * 2) * 2^k := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_succ 2 k]; ring

private lemma root_bound {p s c : ℕ} (hp : 10 ≤ p) (hs : s ^ 2 ≤ p)
    (hc : c ^ 6 ≤ p ^ 5) : (s + 1 + c) ^ 6 ≤ 64 * p ^ 5 := by
  have hb : (s+1)^2 ≤ 4*p := by nlinarith [sq_nonneg ((s:ℤ)-1)]
  have hr : (s+1)^6 ≤ p^5 := by
    calc
      _ = ((s+1)^2)^3 := by ring
      _ ≤ (4*p)^3 := Nat.pow_le_pow_left hb _
      _ = 64 * p^3 := by ring
      _ ≤ p^2 * p^3 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  rcases le_total (s+1) c with h | h
  · calc
      _ ≤ (2*c)^6 := Nat.pow_le_pow_left (by omega) _
      _ = 64*c^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  · calc
      _ ≤ (2*(s+1))^6 := Nat.pow_le_pow_left (by omega) _
      _ = 64*(s+1)^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hr

private lemma large_count {p s c L : ℕ} (hp : 10 ≤ p)
    (hL : (8*L)^6 < p) (hs : s ^ 2 ≤ p)
    (hc : p ≤ 4*L*(s+1+c)) : p ^ 5 ≤ c ^ 6 := by
  by_contra! h
  have impossible : p ^ 6 < p ^ 6 := by
    calc
      _ ≤ (4*L*(s+1+c))^6 := Nat.pow_le_pow_left hc _
      _ = (4*L)^6 * (s+1+c)^6 := mul_pow _ _ _
      _ ≤ (4*L)^6 * (64*p^5) := Nat.mul_le_mul_left _ (root_bound hp hs h.le)
      _ = (8*L)^6 * p^5 := by ring
      _ < p * p^5 := Nat.mul_lt_mul_of_pos_right hL (by positivity)
      _ = p^6 := by ring
  exact impossible.false

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/Bertrand.lean
-- Retain the contribution of primes between n and 2*n in Bertrand's binomial bound.
private lemma dyadic_binom (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n) ^ Nat.sqrt (2*n) * 4 ^ (2*n/3) *
      (2*n) ^ ((Ioo n (2*n)).filter Nat.Prime).card := by
  have hn₂ : 1 ≤ 2*n := by omega
  let S := (range (2*n/3+1)).filter Nat.Prime
  let T := (Ioo n (2*n)).filter Nat.Prime
  let f (x : ℕ) := x ^ n.centralBinom.factorization x
  have low {p : ℕ} (h : p ∈ S) : p ≤ 2*n/3 ∧ p.Prime :=
    ⟨Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp h).1), (mem_filter.mp h).2⟩
  have high {p : ℕ} (h : p ∈ T) : n < p ∧ p < 2*n :=
    mem_Ioo.mp (mem_filter.mp h).1
  have d : Disjoint S T := by
    refine disjoint_left.mpr fun p hs ht => ?_
    have := low hs
    have := high ht
    omega
  have e : n.centralBinom = (∏ x ∈ S, f x) * ∏ x ∈ T, f x := by
    rw [← prod_union d]
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply prod_subset
    · intro p h
      apply mem_range.mpr
      rcases mem_union.mp h with u | u
      · have := low u; omega
      · have := high u; omega
    intro p hp ho
    dsimp only [f]
    have h₂ := mem_range.mp hp
    by_cases hpr : Nat.Prime p
    · have hs : 2*n < 3*p := by
        by_contra! ht
        exact ho (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩)))
      have ht : p ≤ n := by
        by_contra! h
        have notTop : p ≠ 2*n := by
          intro he
          rw [he] at hpr
          exact Nat.not_prime_of_dvd_of_ne (Nat.dvd_mul_right 2 n) (by decide) (by omega) hpr
        exact ho (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioo.mpr ⟨h,by omega⟩,hpr⟩)))
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn ht hs, pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hpr, pow_zero]
  have small (p : ℕ) : f p ≤ 2*n :=
    Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
  rw [e, ← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
  apply mul_le_mul'
  · apply mul_le_mul'
    · refine (prod_le_prod' fun p _ => small p).trans ?_
      rw [prod_const]
      apply pow_right_mono₀ hn₂
      have sub : S.filter (· ≤ Nat.sqrt (2*n)) ⊆ Icc 1 (Nat.sqrt (2*n)) := by
        intro p h
        obtain ⟨hs, hl⟩ := mem_filter.mp h
        exact mem_Icc.mpr ⟨(low hs).2.one_lt.le, hl⟩
      simpa [Nat.card_Icc] using card_le_card sub
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
        refine (pow_right_mono₀ (low h₁).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h₂))
      · refine prod_le_prod_of_subset_of_one_le' (filter_subset _ S) ?_
        exact fun p hp _ => (low hp).2.one_lt.le
  · refine (prod_le_prod' fun p _ => small p).trans ?_
    rw [prod_const]

private lemma exponent_count (n L : ℕ) (hn : 4 ≤ n) (hL : 2*n+1 ≤ 2^L) :
    2*n+1 ≤ 4*L*(Nat.sqrt (2*n) + 1 + ((Ioo n (2*n)).filter Nat.Prime).card) := by
  let s := Nat.sqrt (2*n)
  let c := ((Ioo n (2*n)).filter Nat.Prime).card
  have hbin := dyadic_binom n (by omega)
  have hh : 2^(2*n) < 2^(L * (s+1+c) + 2*(2*n/3)) := by
    calc
      (2:ℕ)^(2*n) = 4^n := by rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
      _ < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn
      _ ≤ n * ((2*n)^s * 4^(2*n/3) * (2*n)^c) := Nat.mul_le_mul_left n hbin
      _ ≤ 2^L * ((2^L)^s * 4^(2*n/3) * (2^L)^c) := by
        exact mul_le_mul' (by omega) (mul_le_mul'
          (mul_le_mul' (Nat.pow_le_pow_left (by omega) _) le_rfl) (Nat.pow_le_pow_left (by omega) _))
      _ = (2^L)^(s+1+c) * (2^2)^(2*n/3) := by rw [pow_add, pow_succ _ s]; ring
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  change 2*n+1 ≤ 4*L*(s+1+c)
  rw [mul_assoc]
  omega

/-- An elementary count of primes strictly between p/2 and p−1. -/
theorem dyadic_primes :
    ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
      p ^ 5 ≤ ((Ioo (p / 2) (p - 1)).filter Nat.Prime).card ^ 6 := by
  refine ⟨2^100, ?_⟩
  intro p hp hpr
  have hlarge : 10 ≤ p := (by decide : 10 ≤ 2^100).trans hp
  have hlog : 100 ≤ Nat.log 2 p :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : p ≠ 0)).mpr hp
  let L := Nat.log 2 p + 1
  have hl : (8*L)^6 < p :=
    (log_power _ hlog).trans_le (Nat.pow_log_le_self _ (by omega : p ≠ 0))
  have hb : p ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have odd : p%2 = 1 := hpr.eq_two_or_odd.resolve_left (by omega)
  let n := p / 2
  have he : p = 2*n+1 := by unfold n; omega
  have H := exponent_count n L (by omega) (by omega)
  have hs : Nat.sqrt (2*n)^2 ≤ p := by
    rw [sq]
    exact (Nat.sqrt_le _).trans (by omega)
  rw [show p-1 = 2*n by omega]
  exact large_count hlarge hl hs (by
    change p ≤ 4*L*(Nat.sqrt (2*n)+1+((Ioo n (2*n)).filter Nat.Prime).card)
    exact he.trans_le H)

end QuetDyadic

namespace OMA.R_oeis_a100826_R1_H1_R1

open OMA.S_oeis_a100826 ParallelA100826 Finset

private noncomputable def high (n : ℕ) : Finset ℕ :=
  (prefixList n).toFinset \ Ico 1 (n + 1)

private noncomputable def g (p : ℕ) : ℕ :=
  (p - 1).gcd (a (p - 1))

private noncomputable def quotient (p : ℕ) : ℕ :=
  (p - 1) / g p

private lemma append_step (n : ℕ) : prefixList (n + 1) = prefixList n ++ [a (n + 1)] := by
  cases n with
  | zero => rfl
  | succ k => simp [prefixList, a]

private lemma prefix_member {x n : ℕ} (hx : x ∈ prefixList n) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  induction n with
  | zero => simp [prefixList] at hx
  | succ n ih =>
    rw [append_step, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · obtain ⟨i, hi, hn, e⟩ := ih h
      exact ⟨i, hi, by omega, e⟩
    · exact ⟨n+1, by omega, le_rfl, rfl⟩

private lemma high_step (n : ℕ) :
    (high (n+1)).card ≤ (high n).card + 1 ∧
    (high n).card ≤ (high (n+1)).card + 1 := by
  have h₁ : high (n+1) ⊆ insert (a (n+1)) (high n) := by
    intro x hx
    simp only [high, append_step, mem_sdiff, List.mem_toFinset, List.mem_append,
      List.mem_singleton, mem_Ico, mem_insert] at hx ⊢
    rcases hx.1 with ha | ha
    · exact Or.inr ⟨ha, by omega⟩
    · exact Or.inl ha
  have h₂ : high n ⊆ insert (n+1) (high (n+1)) := by
    intro x hx
    simp only [high, append_step, mem_sdiff, List.mem_toFinset, List.mem_append,
      List.mem_singleton, mem_Ico, mem_insert] at hx ⊢
    by_cases e : x = n + 1
    · exact Or.inl e
    · exact Or.inr ⟨Or.inl hx.1, by omega⟩
  exact ⟨(card_le_card h₁).trans (card_insert_le _ _),
    (card_le_card h₂).trans (card_insert_le _ _)⟩

private lemma high_lip (m n : ℕ) (h : m ≤ n) :
    (high m).card ≤ (high n).card + (n-m) ∧
    (high n).card ≤ (high m).card + (n-m) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hs := high_step n
    omega

private lemma g_eq {p : ℕ} (hp : 2 ≤ p) (h : a p = p) :
    g p = (high (p-1)).card + 1 := by
  have hh := rank_at_a_fixed_point (p-1) (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using h)
  have hg := Nat.gcd_pos_of_pos_left (a (p-1)) (by omega : 0 < p-1)
  unfold g high
  omega

private lemma count_bounds (p : ℕ) (hp : 2 ≤ p) (h : a p = p)
    (hprev : ∀ r : ℕ, p / 2 < r → Nat.Prime r → a r = r) :
    let C := ((Ioo (p/2) (p-1)).filter Nat.Prime).card
    C < g p ∧ g p + C ≤ p - p/2 + 1 := by
  let S := (Ioo (p/2) (p-1)).filter Nat.Prime
  change S.card < g p ∧ g p + S.card ≤ p - p/2 + 1
  have hs {r : ℕ} (hr : r ∈ S) : p/2 < r ∧ r < p-1 ∧ a r = r := by
    obtain ⟨hr', hp'⟩ := mem_filter.mp hr
    obtain ⟨l, u⟩ := mem_Ioo.mp hr'
    exact ⟨l, u, hprev r l hp'⟩
  have hfix : a (p-1+1) = p-1+1 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  constructor
  · apply fixed_points_force_large_gcds (p-1) (by omega) hfix S
    intro r hr
    obtain ⟨l, u, e⟩ := hs hr
    exact ⟨by omega, u, by omega, e⟩
  · have hd : Disjoint (high (p-1)) S := by
      refine disjoint_left.mpr fun r hr hr' => (mem_sdiff.mp hr).2 ?_
      have := hs hr'
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have sub : high (p-1) ∪ S ⊆ insert 0 ((Ioo (p/2) p).image a) := by
      intro r hr
      by_cases hz : r = 0
      · exact mem_insert.mpr (Or.inl hz)
      apply mem_insert.mpr
      right
      apply mem_image.mpr
      rcases mem_union.mp hr with hi | hi
      · obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
        obtain ⟨i, hl, hu, eq⟩ := prefix_member (List.mem_toFinset.mp hm)
        have hbound := term_bound i hl
        rw [mem_Ico] at hn
        exact ⟨i, mem_Ioo.mpr ⟨by omega, by omega⟩, eq⟩
      · obtain ⟨l, u, e⟩ := hs hi
        exact ⟨r, mem_Ioo.mpr ⟨l, by omega⟩, e⟩
    have hc := ((card_le_card sub).trans (card_insert_le _ _)).trans (Nat.add_le_add_right card_image_le 1)
    rw [card_union_of_disjoint hd, Nat.card_Ioo] at hc
    rw [g_eq hp h]
    omega

private lemma quotient_mul (p : ℕ) : quotient p * g p = p - 1 := by
  rw [mul_comm]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left (p-1) (a (p-1)))

private lemma separation {p q u v : ℕ}
    (hp : p ^ 5 < u ^ 6) (hq : q ^ 5 < v ^ 6)
    (h : p < q) (hg : 8 * (q-p) ^ 3 ≤ p ^ 2) :
    2 * p * (q-p) < u * v := by
  have cv : p ^ 5 < v ^ 6 := (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)).trans hq
  have split : (2 * p * (q-p)) ^ 3 ≤ p ^ 5 := by
    calc
      _ = p ^ 3 * (8 * (q-p) ^ 3) := by ring
      _ ≤ p ^ 3 * p ^ 2 := Nat.mul_le_mul_left _ hg
      _ = _ := by ring
  have upper : (2 * p * (q-p)) ^ 6 < (u * v) ^ 6 := by
    calc
      _ = (2 * p * (q-p)) ^ 3 * (2 * p * (q-p)) ^ 3 := by ring
      _ < u ^ 6 * v ^ 6 := Nat.mul_lt_mul_of_lt_of_lt (split.trans_lt hp) (split.trans_lt cv)
      _ = _ := by ring
  by_contra! hn
  exact upper.not_ge (Nat.pow_le_pow_left hn 6)

/-- Integer ratios with nearby denominators cannot jump across a short interval. -/
private lemma rigidity {p q u v k l : ℕ}
    (hp : 2 ≤ p) (h : p < q)
    (hk : k * u = p-1) (hl : l * v = q-1) (hu : u ≤ p)
    (huv : u ≤ v + (q-p)) (hvu : v ≤ u + (q-p))
    (hbig : 2 * p * (q-p) < u * v) : k = l := by
  have ub := Nat.mul_le_mul_right (q-p) hu
  have hlow := Nat.mul_le_mul_left (p-1) huv
  have hhigh := Nat.mul_le_mul_left (p-1) hvu
  have hpd := Nat.mul_le_mul_right (q-p) (Nat.sub_le p 1)
  have hqd : q - 1 = p - 1 + (q-p) := by omega
  have mid : (q-1) * u = (p-1) * u + (q-p) * u := by rw [hqd, add_mul]
  have hpv : k * (u * v) = (p-1) * v := by rw [← mul_assoc, hk]
  have hqu : l * (u * v) = (q-1) * u := by rw [mul_comm u v, ← mul_assoc, hl]
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · have hh := Nat.mul_le_mul_right (u*v) (show k+1 ≤ l from hkl)
    rw [add_mul, one_mul, hpv, hqu] at hh
    nlinarith only [hh, hbig, mid, hlow, hpd, ub]
  · exact hkl
  · have hh := Nat.mul_le_mul_right (u*v) (show l+1 ≤ k from hkl)
    rw [add_mul, one_mul, hqu, hpv] at hh
    nlinarith only [hh, hbig, mid, hhigh, hpd, Nat.zero_le ((q-p)*u)]

private lemma propagate (N : ℕ)
    (hstep : ∀ p q : ℕ, N ≤ p → Nat.Prime p → Nat.Prime q → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) → quotient p = quotient q)
    (p q : ℕ) (hp : Nat.Prime p) (hn : N ≤ p)
    (hq : Nat.Prime q) (hpq : p ≤ q) : quotient p = quotient q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases hpq.eq_or_lt with e | lt
    · rw [e]
    let r := Nat.findGreatest Nat.Prime (q-1)
    have hr : Nat.Prime r := Nat.findGreatest_spec (by omega : p ≤ q-1) hp
    have pr : p ≤ r := by
      by_contra! h
      exact Nat.findGreatest_is_greatest h (by omega : p ≤ q-1) hp
    have rq : r < q := by
      have h : r ≤ q-1 := Nat.findGreatest_le _
      omega
    refine (ih r rq hr pr).trans (hstep r q (by omega) hr hq rq ?_)
    intro i hi hiq
    exact Nat.findGreatest_is_greatest hi (by omega : i ≤ q-1)

private lemma no_constant (N : ℕ)
    (hb : ∀ p ≥ N, Nat.Prime p → 2 < quotient p)
    (hstep : ∀ p q : ℕ, N ≤ p → Nat.Prime p → Nat.Prime q → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) → quotient p = quotient q) : False := by
  obtain ⟨p, hn, hp⟩ := Nat.exists_infinite_primes N
  let d := quotient p
  have hd : 2 < d := hb p hn hp
  have hcop : (d-1).Coprime d :=
    ((Nat.coprime_self_sub_right (by omega : 1 ≤ d)).mpr (Nat.coprime_one_right _)).symm
  obtain ⟨q,hq,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq p (by omega : d ≠ 0) hcop
  have eq : d = quotient q := propagate N hstep p q hp hn hprime hq.le
  have h₀ : 1 ≡ q [MOD d] := by
    rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ q)]
    exact ⟨g q, by rw [eq, quotient_mul]⟩
  have h₁ : 1 % d = (d-1) % d := h₀.trans hmod
  rw [Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt (by omega : d-1 < d)] at h₁
  omega

/-- By the prime number theorem the count is asymptotic to p / (2 log p). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
    p ^ 5 ≤ ((Ioo (p / 2) (p - 1)).filter Nat.Prime).card ^ 6

/-- Baker, Harman and Pintz (2001), The difference between consecutive primes, II,
give exponent 0.525, which is smaller than 2/3. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → Nat.Prime p → Nat.Prime q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) → 8 * (q - p) ^ 3 ≤ p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a100826_R1.H1 := by
  rintro ⟨N₁, hcount⟩ ⟨N₂, hgap⟩ m hm
  by_contra! missing
  obtain ⟨M, htail⟩ := hole_forces_prime_fixed_points m hm missing
  let N := N₁ + N₂ + 2*M + 10
  have hpdata (p : ℕ) (hn : N ≤ p) (hp : Nat.Prime p) :
      g p = (high (p-1)).card + 1 ∧ p ^ 5 < g p ^ 6 ∧ 2 * g p < p - 1 := by
    have hn₁ : N₁ ≤ p := by unfold N at hn; omega
    have hlarge : 2*M + 10 ≤ p := by unfold N at hn; omega
    have hf := (htail p (by omega) hp).1
    have hprev (r : ℕ) (hr : p/2 < r) (hrp : Nat.Prime r) :=
      (htail r (by omega) hrp).1
    let C := ((Ioo (p/2) (p-1)).filter Nat.Prime).card
    have hpow : p ^ 5 ≤ C ^ 6 := hcount p hn₁ hp
    have hc : 3 ≤ C := by
      by_contra! h
      have h₁ := Nat.pow_le_pow_left (by omega : C ≤ 2) 6
      have h₂ := Nat.pow_le_pow_left (by omega : 10 ≤ p) 5
      omega
    obtain ⟨l,u⟩ : C < g p ∧ g p + C ≤ p - p/2 + 1 :=
      count_bounds p (by omega) hf hprev
    exact ⟨g_eq (by omega) hf, hpow.trans_lt (Nat.pow_lt_pow_left l (by decide)), by omega⟩
  apply no_constant N
  · intro p hn hp
    have h := (hpdata p hn hp).2.2
    by_contra! hq
    have hmul := Nat.mul_le_mul_right (g p) hq
    rw [quotient_mul] at hmul
    omega
  · intro p q hn hp hq hpq hadj
    obtain ⟨gp,lp,up⟩ := hpdata p hn hp
    obtain ⟨gq,lq,_⟩ := hpdata q (by omega) hq
    have hsmall := hgap p q (by unfold N at hn; omega) hp hq hpq hadj
    obtain ⟨uv,vu⟩ := high_lip (p-1) (q-1) (by omega)
    have hp2 := hp.two_le
    exact rigidity hp2 hpq (quotient_mul p) (quotient_mul q) (by omega)
      (by omega) (by omega) (separation lp lq hpq hsmall)

/-- The first prime estimate follows by the quantitative Bertrand argument above. -/
theorem dyadic_bound : H1 :=
  QuetDyadic.dyadic_primes

/-- Only the short prime gap estimate is needed as external input. -/
theorem permutation_of_prime_gaps : H2 → OMA.R_oeis_a100826_R1.H1 :=
  main dyadic_bound

end OMA.R_oeis_a100826_R1_H1_R1

