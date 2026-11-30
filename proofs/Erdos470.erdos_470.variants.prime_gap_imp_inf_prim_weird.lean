import FormalConjectures.ErdosProblems.«470»

-- Melfi (J. Number Theory 147, 2015, Theorem 1): if p = 2^(k+2) - a and q = 2^(k+2) + b are
-- primes with b + 3 < a and a (a + b) < 2^(k+2), then 2^k p q is primitive weird. The gap
-- hypothesis gives such primes for every large k.

namespace OMA

open Finset

-- The divisors of 2^k sum to 2^(k+1) - 1.
theorem T (k : ℕ) : ∑ d ∈ (2 ^ k).divisors, d + 1 = 2 ^ (k + 1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ 2 (k + 1)]; omega

-- sigma(2^k m) = (2^(k+1) - 1) sigma(m) for odd m.
theorem S (k m : ℕ) (h : Odd m) :
    ∑ d ∈ (2 ^ k * m).divisors, d + ∑ d ∈ m.divisors, d = 2 ^ (k + 1) * ∑ d ∈ m.divisors, d := by
  rw [Nat.Coprime.sum_divisors_mul (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 h)), ← T k]
  ring

-- 2^k m is not abundant when 2^(k+1) sigma(m) ≤ 2^(k+1) m + sigma(m).
theorem N (k m : ℕ) (h : Odd m)
    (H : 2 ^ (k + 1) * ∑ d ∈ m.divisors, d ≤ 2 ^ (k + 1) * m + ∑ d ∈ m.divisors, d) :
    ¬ (2 ^ k * m).Abundant := by
  rw [Nat.abundant_iff_sum_divisors]
  have := S k m h
  rw [pow_succ] at this H
  nlinarith

-- Any set of divisors of 2^k p q sums to A + p B + q C with A < 2^(k+1).
theorem D (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (t : Finset ℕ)
    (ht : t ⊆ (2 ^ k * p * q).divisors) :
    ∃ A B C, ∑ d ∈ t, d = A + p * B + q * C ∧ A < 2 ^ (k + 1) := by
  obtain ⟨B, hB⟩ : p ∣ ∑ d ∈ t.filter (p ∣ ·), d := dvd_sum fun d h => (mem_filter.1 h).2
  obtain ⟨C, hC⟩ : q ∣ ∑ d ∈ (t.filter (¬ p ∣ ·)).filter (q ∣ ·), d :=
    dvd_sum fun d h => (mem_filter.1 h).2
  refine ⟨∑ d ∈ (t.filter (¬ p ∣ ·)).filter (¬ q ∣ ·), d, B, C, ?_, ?_⟩
  · rw [← sum_filter_add_sum_filter_not t (p ∣ ·),
      ← sum_filter_add_sum_filter_not (t.filter (¬ p ∣ ·)) (q ∣ ·), hB, hC]
    ring
  · refine lt_of_lt_of_le ?_ (T k).le
    refine Nat.lt_succ_of_le (sum_le_sum_of_subset fun d h => ?_)
    simp only [mem_filter] at h
    exact Nat.mem_divisors.2 ⟨(((hp.coprime_iff_not_dvd.2 h.1.2).symm.dvd_of_dvd_mul_right
      ((hq.coprime_iff_not_dvd.2 h.2).symm.dvd_of_dvd_mul_right
        (Nat.dvd_of_mem_divisors (ht h.1.1))))), by positivity⟩

-- The excess falls between two blocks of sums A + p B + q C.
theorem G (M a b A B C : ℤ) (hA : 0 ≤ A) (hA' : A < M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (h1 : b + 3 < a) (h2 : a * (a + b) < 2 * M) (hh : 2 * (B + C) + b + 4 ≤ a ∨ a ≤ 2 * (B + C) + b + 2)
    (he : A + (2 * M - a) * B + (2 * M + b) * C = M * (a - b - 3) + (a - 1) * (b + 1)) : False := by
  rcases hh with h | h
  · nlinarith [mul_nonneg hB (by linarith : (0:ℤ) ≤ a + b), mul_nonneg (by linarith : (0:ℤ) ≤ a - 2 - (B + C)) (by linarith : (0:ℤ) ≤ b + 1), mul_nonneg (by linarith : (0:ℤ) ≤ M) (by linarith : (0:ℤ) ≤ a - b - 4 - 2 * (B + C))]
  · nlinarith [mul_nonneg hC (by linarith : (0:ℤ) ≤ a + b), mul_nonneg (by nlinarith : (0:ℤ) ≤ 2 * M - a) (by linarith : (0:ℤ) ≤ 2 * (B + C) + b + 2 - a)]

theorem W (k p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpa : p + a = 2 ^ (k + 2))
    (hqb : q = 2 ^ (k + 2) + b) (h1 : b + 3 < a) (h2 : a * (a + b) < 2 ^ (k + 2)) :
    Erdos470.PrimitiveWeird (2 ^ k * p * q) := by
  have hM : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  have hK : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  generalize hm : 2 ^ (k + 1) = M at hM hK
  rw [hM] at hpa hqb h2
  have ha : a < M := by nlinarith
  have hk : k ≠ 0 := by rintro rfl; simp at hK; omega
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have op := hp.odd_of_ne_two hp2
  have oq := hq.odd_of_ne_two hq2
  have hσ : ∑ d ∈ (p * q).divisors, d = (p + 1) * (q + 1) := by
    rw [Nat.Coprime.sum_divisors_mul ((Nat.coprime_primes hp hq).2 (by omega)),
      hp.sum_divisors, hq.sum_divisors]
  have hn := S k (p * q) (op.mul oq)
  rw [hσ, hm, ← mul_assoc] at hn
  have hE : (∑ d ∈ (2 ^ k * p * q).divisors, d : ℤ) =
      2 * (2 ^ k * p * q) + M * (a - b - 3) + (a - 1) * (b + 1) := by
    have e1 := congrArg (Nat.cast : ℕ → ℤ) hn
    push_cast at e1
    have e2 : (M : ℤ) = 2 * 2 ^ k := by exact_mod_cast hK
    have e3 : (p : ℤ) + a = 2 * M := by exact_mod_cast hpa
    have e4 : (q : ℤ) = 2 * M + b := by exact_mod_cast hqb
    linear_combination e1 + p * q * e2 + (M - q - 1) * e3 + (a - M - 1) * e4
  obtain ⟨u, hu⟩ := op
  obtain ⟨v, hv⟩ := oq
  refine ⟨⟨?_, fun ⟨_, s, hs, hsum⟩ => ?_⟩, fun d hd hw => ?_⟩
  · rw [Nat.abundant_iff_sum_divisors]
    zify
    rw [hE]
    have : (0 : ℤ) < M * (a - b - 3) + (a - 1) * (b + 1) := by
      have : (b : ℤ) + 3 < a := by exact_mod_cast h1
      nlinarith
    linarith
  · obtain ⟨A, B, C, he, hA⟩ := D k p q hp hq _ ((sdiff_subset).trans
      (Nat.properDivisors_subset_divisors) : (2 ^ k * p * q).properDivisors \ s ⊆ _)
    have h3 := sum_sdiff hs (f := fun x => x)
    have h4 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2 ^ k * p * q)
    rw [hm] at hA
    have h5 : (A + p * B + q * C : ℤ) = M * (a - b - 3) + (a - 1) * (b + 1) := by
      zify at h3 h4 he hsum
      linarith
    rw [show (p : ℤ) = 2 * M - a by omega, show (q : ℤ) = 2 * M + b by omega] at h5
    exact G M a b A B C (by positivity) (by exact_mod_cast hA) (by positivity) (by positivity)
      (by positivity) (by exact_mod_cast h1) (by exact_mod_cast h2) (by omega) h5
  · obtain ⟨⟨e, he⟩, hlt⟩ := Nat.mem_properDivisors.1 hd
    obtain ⟨r, hr, hre⟩ := Nat.exists_prime_and_dvd (n := e) (by rintro rfl; omega)
    have hdr : d * r ∣ 2 ^ k * p * q := he ▸ Nat.mul_dvd_mul_left d hre
    have hrn : r ∣ 2 ^ k * p * q := (Nat.dvd_mul_left r d).trans hdr
    rcases (Nat.Prime.dvd_mul hr).1 hrn with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h)
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        refine N j (p * q) (Odd.mul ⟨u, hu⟩ ⟨v, hv⟩) ?_ (hw.1.of_dvd
          (Nat.dvd_of_mul_dvd_mul_right two_pos (by rw [show 2 ^ j * (p * q) * 2 = 2 ^ (j + 1) * p * q by ring]; exact hdr)) (by simp [hp.ne_zero, hq.ne_zero]))
        rw [hσ]
        generalize 2 ^ (j + 1) = K at hK ⊢
        nlinarith
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).1 h
        refine N k q ⟨v, hv⟩ ?_ (hw.1.of_dvd
          (Nat.dvd_of_mul_dvd_mul_right hp.pos (by rw [show 2 ^ k * q * r = 2 ^ k * r * q by ring]; exact hdr)) (by simp [hq.ne_zero]))
        rw [hq.sum_divisors, hm]
        nlinarith
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hq).1 h
      refine N k p ⟨u, hu⟩ ?_ (hw.1.of_dvd (Nat.dvd_of_mul_dvd_mul_right hq.pos hdr) (by simp [hp.ne_zero]))
      rw [hp.sum_divisors, hm]
      nlinarith

-- From the gap hypothesis: every large Y has a prime r with Y < r and 100 (r - Y)^2 < Y.
theorem P (h : ∀ᶠ n in Filter.atTop, (primeGap n : ℝ) < √(n.nth Nat.Prime) / 10) :
    ∃ N, ∀ Y ≥ N, ∃ r, r.Prime ∧ Y < r ∧ 100 * (r - Y) ^ 2 < Y := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨Nat.nth Nat.Prime N, fun Y hY => ?_⟩
  have h1 : N < Nat.count Nat.Prime (Y + 1) :=
    (Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOf_prime).2 (by omega)
  obtain ⟨m, hm⟩ : ∃ m, Nat.count Nat.Prime (Y + 1) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have h2 := Nat.nth_lt_of_lt_count (p := Nat.Prime) (show m < Nat.count Nat.Prime (Y + 1) by omega)
  have h3 := Nat.le_nth_count (p := Nat.Prime) Nat.infinite_setOf_prime (Y + 1)
  rw [hm] at h3
  have h4 := hN m (by omega)
  refine ⟨_, Nat.prime_nth_prime (m + 1), by omega, ?_⟩
  have h5 : ((10 * primeGap m : ℕ) : ℝ) < √(m.nth Nat.Prime : ℝ) := by push_cast; linarith
  have h6 : (10 * primeGap m) ^ 2 < m.nth Nat.Prime := by
    exact_mod_cast (Real.lt_sqrt (by positivity)).1 h5
  unfold primeGap at h6
  have h7 : Nat.nth Nat.Prime (m + 1) - Y ≤ Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m := by omega
  nlinarith [Nat.pow_le_pow_left h7 2]

end OMA

theorem OMA.solution : type_of% @Erdos470.erdos_470.variants.prime_gap_imp_inf_prim_weird := by
  intro h
  obtain ⟨N, hN⟩ := OMA.P h
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  have hL : B + N + 3 < 2 ^ (B + N + 3) := Nat.lt_two_pow_self
  generalize hj : B + N + 3 = j at hL
  have hX : 2 ^ (2 * j + 2) = 4 * (2 ^ j) ^ 2 := by ring
  have hY : 2 ^ (2 * j) = (2 ^ j) ^ 2 := by ring
  generalize hl : 2 ^ j = L at hL hX hY
  have hL2 : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
  obtain ⟨q, hq, hq1, hq2⟩ := hN (4 * L ^ 2) (by omega)
  obtain ⟨r, hr, hr1, hr2⟩ := hN (4 * L ^ 2 - L) (by omega)
  obtain ⟨b, rfl⟩ : ∃ b, q = 4 * L ^ 2 + b := ⟨q - 4 * L ^ 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, r = 4 * L ^ 2 - L + t := ⟨r - (4 * L ^ 2 - L), by omega⟩
  simp only [Nat.add_sub_cancel_left] at hq2 hr2
  have hb : 5 * b < L := by nlinarith
  have ht : 5 * t < L := by nlinarith [Nat.sub_le (4 * L ^ 2) L]
  refine ⟨_, OMA.W (2 * j) _ _ (L - t) b hr hq (by omega) (by omega) (by omega)
    (by rw [hX]; nlinarith [Nat.sub_le L t, Nat.mul_le_mul (Nat.sub_le L t) (show L - t + b ≤ 2 * L by omega)]), ?_⟩
  rw [hY]
  calc B < L := by omega
    _ ≤ L ^ 2 := hL2
    _ ≤ L ^ 2 * (4 * L ^ 2 - L + t) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ L ^ 2 * (4 * L ^ 2 - L + t) * (4 * L ^ 2 + b) := Nat.le_mul_of_pos_right _ (by omega)
