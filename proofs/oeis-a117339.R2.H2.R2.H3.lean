import OMAReductions.R_oeis_a117339_R2_H2_R2

/-!
For two positive even entries, dividing an even sum by its largest prime
factor preserves evenness. Unless the adjacent pair is already fixed,
at most three updates reduce its maximum by a factor of five sixths.
Four such reductions halve the maximum. A fixed positive even pair
consists of two copies of the same positive power of two.

For the other parity component, an odd pair occurs within two updates.
Afterwards the parity pattern is odd, odd, even. Every period of a
periodic tail in this component is divisible by three.
-/

namespace SmoothFixedPoints

open OMA.S_oeis_a117339

private theorem prime_factor_le_getLast {n p : ℕ} (h : n.primeFactorsList ≠ [])
    (hp : p ∈ n.primeFactorsList) : p ≤ n.primeFactorsList.getLast h := by
  have hsplit := List.dropLast_append_getLast h
  have hpair := (Nat.primeFactorsList_sorted n).pairwise
  rw [← hsplit] at hpair hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (List.pairwise_append.mp hpair).2.2 _ hp _ (by simp)
  · simp at hp
    exact hp.le

theorem fixed_double_iff {x : ℕ} (hx : 0 < x) :
    reduceSum (x + x) = x ↔ ∃ e : ℕ, 0 < e ∧ x = 2 ^ e := by
  constructor
  · intro hfix
    have hnprime : ¬ (x + x).Prime := by
      intro hp
      simp [reduceSum, hp] at hfix
      omega
    have hnonempty : (x + x).primeFactorsList ≠ [] := by
      intro hh
      rcases (Nat.primeFactorsList_eq_nil _).1 hh with hzero | hone <;> omega
    let p := (x + x).primeFactorsList.getLast hnonempty
    have hget : (x + x).primeFactorsList.getLastD 1 = p := by
      simp [p, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hnonempty]
    have hpmem : p ∈ (x + x).primeFactorsList := List.getLast_mem hnonempty
    have hpdiv := Nat.dvd_of_mem_primeFactorsList hpmem
    simp only [reduceSum, if_neg hnprime, hget] at hfix
    have heq := Nat.div_mul_cancel hpdiv
    rw [hfix, ← two_mul, mul_comm 2 x] at heq
    have hp : p = 2 := Nat.eq_of_mul_eq_mul_left hx heq
    have hall {q : ℕ} (hq : q.Prime) (hqd : q ∣ x + x) : q = 2 := by
      have hqm := (Nat.mem_primeFactorsList_iff_dvd (by omega : x + x ≠ 0) hq).2 hqd
      have hle : q ≤ p := prime_factor_le_getLast hnonempty hqm
      have htwo := hq.two_le
      omega
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : x + x ≠ 0) @hall
    let e := (x + x).primeFactorsList.length - 1
    have heqLength : (x + x).primeFactorsList.length = e + 1 := by
      have hlen : (x + x).primeFactorsList.length ≠ 0 := by simpa using hnonempty
      dsimp [e]
      omega
    rw [heqLength, pow_succ', ← two_mul] at hpow
    have he : x = 2 ^ e := Nat.eq_of_mul_eq_mul_left (by decide) hpow
    refine ⟨e, ?_, he⟩
    by_contra! h
    have ez : e = 0 := by omega
    have hxone : x = 1 := by simpa [ez] using he
    exact hnprime (by simpa [hxone] using Nat.prime_two)
  · rintro ⟨e, he, rfl⟩
    have hlt : 1 < (2 : ℕ) ^ e := one_lt_pow₀ (by decide) he.ne'
    have hnprime : ¬ ((2 : ℕ) ^ e + 2 ^ e).Prime := by
      intro hp
      have hd : 2 ∣ (2 : ℕ) ^ e + 2 ^ e := by rw [← two_mul]; exact dvd_mul_right _ _
      rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
    have hget : (((2 : ℕ) ^ e + 2 ^ e).primeFactorsList.getLastD 1) = 2 := by
      rw [← two_mul, ← pow_succ', Nat.prime_two.primeFactorsList_pow]
      simp [List.getLast?_replicate]
    rw [reduceSum, if_neg hnprime, hget, ← two_mul]
    exact Nat.mul_div_cancel_left _ (by decide)

theorem constant_tail_iff {a b i : ℕ} (hi : 0 < term a b i) :
    (∀ m ≥ i, term a b m = term a b i) ↔
      ∃ e : ℕ, 0 < e ∧ term a b i = 2 ^ e ∧ term a b (i + 1) = 2 ^ e := by
  constructor
  · intro h
    have hnext := h (i + 1) (by omega)
    have hafter := h (i + 2) (by omega)
    change reduceSum (term a b i + term a b (i + 1)) = term a b i at hafter
    rw [hnext] at hafter
    obtain ⟨e, he, hx⟩ := (fixed_double_iff hi).1 hafter
    exact ⟨e, he, hx, hnext.trans hx⟩
  · rintro ⟨e, he, h₀, h₁⟩ m hm
    have hfix := (fixed_double_iff (by positivity : 0 < (2 : ℕ) ^ e)).2 ⟨e, he, rfl⟩
    have hconstant (j : ℕ) : term a b (i + j) = 2 ^ e := by
      induction j using Nat.twoStepInduction with
      | zero => simpa using h₀
      | one => exact h₁
      | more j hj hj' =>
        change reduceSum (term a b (i + j) + term a b (i + (j + 1))) = 2 ^ e
        rw [hj, hj']
        exact hfix
    rw [h₀]
    simpa only [Nat.add_sub_of_le hm] using hconstant (m - i)

end SmoothFixedPoints

namespace EvenSmoothStabilization

open OMA.S_oeis_a117339 SmoothFixedPoints OMA.R_oeis_a117339_R2

private theorem factor_le_last {s p : ℕ} (hne : s.primeFactorsList ≠ [])
    (hp : p ∈ s.primeFactorsList) : p ≤ s.primeFactorsList.getLast hne := by
  have hs := List.dropLast_append_getLast hne
  have hsort := (Nat.primeFactorsList_sorted s).pairwise
  rw [← hs] at hsort hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (List.pairwise_append.mp hsort).2.2 _ hp _ (by simp)
  · simp at hp
    exact hp.le

structure EvenReduction (s z : ℕ) : Prop where
  positive : 0 < z
  even : z % 2 = 0
  average : 2 * z ≤ s
  special_or_third : (∃ k : ℕ, 0 < k ∧ z = 2 ^ k ∧ s = 2 * z) ∨ 3 * z ≤ s

theorem reduce_even (s : ℕ) (hs : 4 ≤ s) (he : s % 2 = 0) :
    EvenReduction s (reduceSum s) := by
  have hnprime : ¬ s.Prime := by
    intro h
    have hd : 2 ∣ s := Nat.dvd_iff_mod_eq_zero.2 he
    rcases (Nat.dvd_prime h).1 hd with h | h <;> omega
  have hne : s.primeFactorsList ≠ [] := by
    intro h
    rcases (Nat.primeFactorsList_eq_nil s).1 h with h | h <;> omega
  let p := s.primeFactorsList.getLast hne
  have hget : s.primeFactorsList.getLastD 1 = p := by
    simp [p, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  have hpmem : p ∈ s.primeFactorsList := List.getLast_mem hne
  have hp := Nat.prime_of_mem_primeFactorsList hpmem
  have hpd := Nat.dvd_of_mem_primeFactorsList hpmem
  have hfact := Nat.div_mul_cancel hpd
  have hpos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
  rw [reduceSum, if_neg hnprime, hget]
  by_cases hp2 : p = 2
  · have hall {q : ℕ} (hq : q.Prime) (hqd : q ∣ s) : q = 2 := by
      have hqm := (Nat.mem_primeFactorsList_iff_dvd (by omega : s ≠ 0) hq).2 hqd
      have hle : q ≤ p := factor_le_last hne hqm
      have htwo := hq.two_le
      omega
    have hPow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : s ≠ 0) @hall
    generalize hk : s.primeFactorsList.length = k at hPow
    cases k with
    | zero => norm_num at hPow; omega
    | succ k =>
      rw [pow_succ] at hPow
      have hfact' : s / p * 2 = s := by simpa only [hp2] using hfact
      have hz : s / p = 2 ^ k := Nat.eq_of_mul_eq_mul_right (by decide) (hfact'.trans hPow)
      have hkpos : 0 < k := by
        by_contra! hk'
        have : k = 0 := by omega
        simp [this] at hPow
        omega
      have hze : s / p % 2 = 0 := by
        rw [hz, ← Nat.dvd_iff_mod_eq_zero]
        exact dvd_pow_self 2 hkpos.ne'
      exact ⟨hpos, hze, by omega, Or.inl ⟨k, hkpos, hz, by omega⟩⟩
  · have hpl : 3 ≤ p := by have := hp.two_le; omega
    have hpmod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hm := congrArg (fun n => n % 2) hfact
    rw [Nat.mul_mod, hpmod, mul_one, Nat.mod_mod, he] at hm
    have hh := Nat.mul_le_mul_left (s / p) hpl
    rw [hfact, mul_comm _ 3] at hh
    exact ⟨hpos, hm, by omega, Or.inr hh⟩

private theorem no_power_between {s k : ℕ} (ha : 2 ^ k < s) (hb : s < 2 ^ (k + 1)) :
    ¬ ∃ e : ℕ, s = 2 ^ e := by
  rintro ⟨e, rfl⟩
  by_cases h : e ≤ k
  · exact (not_le.mpr ha) (Nat.pow_le_pow_right (by decide) h)
  · exact (not_le.mpr hb) (Nat.pow_le_pow_right (by decide) (by omega))

theorem shrink_even_window (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hae : a % 2 = 0) (hbe : b % 2 = 0) :
    (∃ k : ℕ, 0 < k ∧ a = 2 ^ k ∧ b = 2 ^ k) ∨
    ∃ i : ℕ, 0 < i ∧ i ≤ 3 ∧ 0 < term a b i ∧ 0 < term a b (i + 1) ∧
      term a b i % 2 = 0 ∧ term a b (i + 1) % 2 = 0 ∧
      6 * max (term a b i) (term a b (i + 1)) ≤ 5 * max a b := by
  let z := reduceSum (a + b)
  let w := reduceSum (b + z)
  let t := reduceSum (z + w)
  have hz : EvenReduction (a + b) z := reduce_even _ (by omega) (by omega)
  have hzpos := hz.positive
  have hze := hz.even
  have hw : EvenReduction (b + z) w := reduce_even _ (by omega) (by omega)
  have hwpos := hw.positive
  have hwe := hw.even
  have ht : EvenReduction (z + w) t := reduce_even _ (by omega) (by omega)
  have havg := hz.average
  have haM := le_max_left a b
  have hbM := le_max_right a b
  rcases hz.special_or_third with ⟨k, hk, hzpow, hs⟩ | hz3
  · by_cases h : b = z
    · exact Or.inl ⟨k, hk, by omega, h.trans hzpow⟩
    have hnonpow₂ : ¬ ∃ e : ℕ, b + z = 2 ^ e := by
      by_cases hbz : b < z
      · apply no_power_between (k := k)
        · omega
        · rw [pow_succ]; omega
      · apply no_power_between (k := k + 1)
        · rw [pow_succ]; omega
        · rw [pow_succ, pow_succ]; omega
    have hw3 : 3 * w ≤ b + z := by
      apply hw.special_or_third.resolve_left
      rintro ⟨e, he, hwPow, hsum⟩
      exact hnonpow₂ ⟨e + 1, by rw [pow_succ, hsum, hwPow, mul_comm]⟩
    have haw : w < z := by omega
    have hnonpow₃ : ¬ ∃ e : ℕ, z + w = 2 ^ e := by
      apply no_power_between (k := k)
      · omega
      · rw [pow_succ]; omega
    have ht3 : 3 * t ≤ z + w := by
      apply ht.special_or_third.resolve_left
      rintro ⟨e, he, htPow, hsum⟩
      exact hnonpow₃ ⟨e + 1, by rw [pow_succ, hsum, htPow, mul_comm]⟩
    refine Or.inr ⟨3, by decide, le_rfl, hwpos, ht.positive, hwe, ht.even, ?_⟩
    change 6 * max w t ≤ 5 * max a b
    rw [← Nat.mul_max_mul_left, max_le_iff]
    omega
  · have hw2 := hw.average
    refine Or.inr ⟨2, by decide, by decide, hzpos, hwpos, hze, hwe, ?_⟩
    change 6 * max z w ≤ 5 * max a b
    rw [← Nat.mul_max_mul_left, max_le_iff]
    omega

private theorem after_windows (r a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hae : a % 2 = 0) (hbe : b % 2 = 0) :
    (∃ i ≤ 3 * r, ∃ k : ℕ, 0 < k ∧ term a b i = 2 ^ k ∧ term a b (i + 1) = 2 ^ k) ∨
    (∃ i ≤ 3 * r, 0 < term a b i ∧ 0 < term a b (i + 1) ∧
      term a b i % 2 = 0 ∧ term a b (i + 1) % 2 = 0 ∧
      6 ^ r * max (term a b i) (term a b (i + 1)) ≤ 5 ^ r * max a b) := by
  induction r generalizing a b with
  | zero => exact Or.inr ⟨0, by decide, ha, hb, hae, hbe, by simp [term]⟩
  | succ r ih =>
    rcases shrink_even_window a b ha hb hae hbe with hfix | hsmall
    · exact Or.inl ⟨0, Nat.zero_le _, hfix⟩
    obtain ⟨i, _, hi, hipos, hinextpos, hie, hinexte, hs⟩ := hsmall
    let x := term a b i
    let y := term a b (i + 1)
    rcases ih x y hipos hinextpos hie hinexte with hfix | hbound
    · obtain ⟨j, hj, e, he, hj₁, hj₂⟩ := hfix
      refine Or.inl ⟨i + j, by omega, e, he, ?_, ?_⟩
      · simpa only [x, y, shift] using hj₁
      · simpa only [x, y, shift, Nat.add_assoc] using hj₂
    · obtain ⟨j, hj, hPos, hPos', hEven, hEven', hsmall⟩ := hbound
      have htotal : 6 ^ (r + 1) * max (term x y j) (term x y (j + 1)) ≤
          5 ^ (r + 1) * max a b := by
        rw [pow_succ, pow_succ]
        calc
          6 ^ r * 6 * max (term x y j) (term x y (j + 1)) =
              6 * (6 ^ r * max (term x y j) (term x y (j + 1))) := by ring
          _ ≤ 6 * (5 ^ r * max x y) := Nat.mul_le_mul_left _ hsmall
          _ = 5 ^ r * (6 * max x y) := by ring
          _ ≤ 5 ^ r * (5 * max a b) := Nat.mul_le_mul_left _ hs
          _ = 5 ^ r * 5 * max a b := by ring
      have e₀ : term x y j = term a b (i + j) := shift a b i j
      have e₁ : term x y (j + 1) = term a b (i + j + 1) := by
        simpa only [Nat.add_assoc] using shift a b i (j + 1)
      rw [e₀] at hPos hEven
      rw [e₁] at hPos' hEven'
      rw [e₀, e₁] at htotal
      exact Or.inr ⟨i + j, by omega, hPos, hPos', hEven, hEven', htotal⟩

private theorem fixed_before_power (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hae : a % 2 = 0) (hbe : b % 2 = 0) (hmax : max a b < 2 ^ k) :
    ∃ i ≤ 12 * k, ∃ e : ℕ, 0 < e ∧ term a b i = 2 ^ e ∧ term a b (i + 1) = 2 ^ e := by
  induction k generalizing a b with
  | zero =>
    have h := le_max_left a b
    change max a b < 1 at hmax
    omega
  | succ k ih =>
    rcases after_windows 4 a b ha hb hae hbe with hfix | hs
    · obtain ⟨i, hi, h⟩ := hfix
      exact ⟨i, by omega, h⟩
    obtain ⟨i, hi, hipos, hipos', hie, hie', hhalf⟩ := hs
    let x := term a b i
    let y := term a b (i + 1)
    have hpow : max x y < 2 ^ k := by
      change 6 ^ 4 * max x y ≤ 5 ^ 4 * max a b at hhalf
      norm_num at hhalf
      rw [pow_succ] at hmax
      omega
    obtain ⟨j, hj, e, he, h0, h1⟩ := ih x y hipos hipos' hie hie' hpow
    refine ⟨i + j, by omega, e, he, ?_, ?_⟩
    · simpa only [x, y, shift] using h0
    · simpa only [x, y, shift, Nat.add_assoc] using h1

/-- Positive even seeds stabilize at an explicit, logarithmically bounded index. -/
theorem even_seeds_stabilize (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hae : a % 2 = 0) (hbe : b % 2 = 0) :
    ∃ i ≤ 12 * (Nat.log 2 (max a b) + 1), ∃ e : ℕ,
      0 < e ∧ ∀ n ≥ i, term a b n = 2 ^ e := by
  obtain ⟨i, hi, e, he, h0, h1⟩ := fixed_before_power _ a b ha hb hae hbe
    (Nat.lt_pow_succ_log_self (by decide) _)
  have htPos : 0 < term a b i := by rw [h0]; positivity
  have ht := (constant_tail_iff htPos).2 ⟨e, he, h0, h1⟩
  exact ⟨i, hi, e, he, fun n hn => (ht n hn).trans h0⟩

private theorem positive_step (s : ℕ) (hs : 2 ≤ s) :
    0 < reduceSum s ∧ reduceSum s % 2 = s % 2 := by
  by_cases he : s % 2 = 0
  · by_cases h₂ : s = 2
    · subst s
      decide +kernel
    · have h := reduce_even s (by omega) he
      exact ⟨h.positive, h.even.trans he.symm⟩
  have hodd : s % 2 = 1 := by omega
  by_cases hp : s.Prime
  · rw [reduceSum, if_pos hp]
    exact ⟨by omega, rfl⟩
  have hne : s.primeFactorsList ≠ [] := by
    intro h
    rcases (Nat.primeFactorsList_eq_nil s).1 h with h | h <;> omega
  have hmem := List.getLast_mem hne
  let p := s.primeFactorsList.getLast hne
  have hd : p ∣ s := Nat.dvd_of_mem_primeFactorsList hmem
  have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList hmem
  have hm := Nat.div_mul_cancel hd
  have ho : Odd (s / p * p) := by rw [hm, Nat.odd_iff]; exact hodd
  have hpodd : s / p % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_mul.mp ho).1)
  rw [reduceSum, if_neg hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpr.pos, hpodd.trans hodd.symm⟩

private theorem term_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) : 0 < term a b i := by
  induction i using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more i h₀ h₁ =>
    show 0 < reduceSum (term a b i + term a b (i + 1))
    exact (positive_step _ (by omega)).1

theorem parity_step {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    term a b (i + 2) % 2 = (term a b i + term a b (i + 1)) % 2 := by
  have h₀ := term_pos ha hb i
  have h₁ := term_pos ha hb (i + 1)
  exact (positive_step _ (by omega)).2

theorem align_odd_seeds {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a % 2 ≠ 0 ∨ b % 2 ≠ 0) : ∃ i ≤ 2, term a b i % 2 = 1 ∧ term a b (i + 1) % 2 = 1 := by
  have hp₂ : term a b 2 % 2 = (a + b) % 2 := parity_step ha hb 0
  have hp₃ : term a b 3 % 2 = (b + term a b 2) % 2 := parity_step ha hb 1
  by_cases h₀ : a % 2 = 0
  · have h₁ : b % 2 = 1 := by omega
    have h₂ : term a b 2 % 2 = 1 := by omega
    exact ⟨1, by decide, h₁, h₂⟩
  have h₀' : a % 2 = 1 := by omega
  by_cases h₁ : b % 2 = 0
  · have h₂ : term a b 2 % 2 = 1 := by omega
    have h₃ : term a b 3 % 2 = 1 := by omega
    exact ⟨2, le_rfl, h₂, h₃⟩
  · have h₁' : b % 2 = 1 := by omega
    exact ⟨0, by decide, h₀', h₁'⟩

theorem odd_parity_cycle {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hae : a % 2 = 1) (hbe : b % 2 = 1) (k : ℕ) :
    term a b (3 * k) % 2 = 1 ∧ term a b (3 * k + 1) % 2 = 1 ∧ term a b (3 * k + 2) % 2 = 0 := by
  induction k with
  | zero =>
    have h₂ : term a b 2 % 2 = (a + b) % 2 := parity_step ha hb 0
    refine ⟨hae, hbe, ?_⟩
    change term a b 2 % 2 = 0
    omega
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 by omega]
    have h₃ : term a b (3 * k + 3) % 2 = (term a b (3 * k + 1) + term a b (3 * k + 2)) % 2 :=
      parity_step ha hb (3 * k + 1)
    have h₄ : term a b (3 * k + 4) % 2 = (term a b (3 * k + 2) + term a b (3 * k + 3)) % 2 :=
      parity_step ha hb (3 * k + 2)
    have h₅ : term a b (3 * k + 5) % 2 = (term a b (3 * k + 3) + term a b (3 * k + 4)) % 2 :=
      parity_step ha hb (3 * k + 3)
    change term a b (3 * k + 3) % 2 = 1 ∧ term a b (3 * k + 4) % 2 = 1 ∧
      term a b (3 * k + 5) % 2 = 0
    omega

theorem even_index_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hae : a % 2 = 1) (hbe : b % 2 = 1) (i : ℕ) : term a b i % 2 = 0 ↔ i % 3 = 2 := by
  have hc := odd_parity_cycle ha hb hae hbe (i / 3)
  have h := Nat.mod_add_div i 3
  have hl := Nat.mod_lt i (by decide : 0 < 3)
  interval_cases hl : i % 3
  · have he : i = 3 * (i / 3) := by omega
    have hh : term a b i % 2 = 1 := by conv_lhs => rw [he]; exact hc.1
    omega
  · have he : i = 3 * (i / 3) + 1 := by omega
    have hh : term a b i % 2 = 1 := by conv_lhs => rw [he]; exact hc.2.1
    omega
  · have he : i = 3 * (i / 3) + 2 := by omega
    have hh : term a b i % 2 = 0 := by conv_lhs => rw [he]; exact hc.2.2
    omega

theorem odd_tail_period_dvd_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hae : a % 2 = 1) (hbe : b % 2 = 1) {s d : ℕ}
    (hPeriodic : ∀ n ≥ s, term a b (n + d) = term a b n) : 3 ∣ d := by
  have he := (odd_parity_cycle ha hb hae hbe s).2.2
  have hh := hPeriodic (3 * s + 2) (by omega)
  have he' : term a b (3 * s + 2 + d) % 2 = 0 := hh ▸ he
  have h' := (even_index_iff ha hb hae hbe (3 * s + 2 + d)).1 he'
  apply Nat.dvd_iff_mod_eq_zero.2
  omega

theorem non_even_seed_period_dvd_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hNotBothEven : a % 2 ≠ 0 ∨ b % 2 ≠ 0) {s d : ℕ}
    (hPeriodic : ∀ n ≥ s, term a b (n + d) = term a b n) : 3 ∣ d := by
  obtain ⟨i, _, h₀, h₁⟩ := align_odd_seeds ha hb hNotBothEven
  apply odd_tail_period_dvd_three (term_pos ha hb i) (term_pos ha hb (i + 1)) h₀ h₁ (s := s)
  intro n hn
  simpa only [shift, Nat.add_assoc] using hPeriodic (i + n) (by omega)

end EvenSmoothStabilization

theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R2.H3 :=
  EvenSmoothStabilization.even_seeds_stabilize
