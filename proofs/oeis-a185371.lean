import OMAStatements.S_oeis_a185371
import Mathlib

/-!
Proof of the two claims in A185371 (p, q, r consecutive primes, a = floor(p*q/r)).

* p/2 < a < p for p >= 7. The upper bound is q < r. For the lower bound it suffices that
  (p+1) r <= 2 p q, which follows from q <= 2p (Bertrand) and r <= 2q - 4. The latter needs a
  prime in (q, 2q-4] for primes q >= 11: for q >= 514 it comes from two primes in
  (q-2, 2q-4], proved like Mathlib's Bertrand postulate (if only one prime p0 lies in
  (n, 2n], the central binomial coefficient is at most 2n * (2n)^sqrt(2n) * 4^(2n/3), which
  contradicts 4^n < n * C(2n, n) for n >= 512); small q are covered by the chain
  11, 17, 29, 53, 101, 197, 389, 773.
* Under Cramer's bound r - q <= C log(q)^2: p - a <= r - q, and q = prime(n+1) <= n^4 for
  n >= 4 (from Chebyshev's lower bound `Chebyshev.pi_ge`), so p - a <= 16 C log(n)^2.
-/

namespace A185371P

section R
open Real

/-- Bertrand-type inequality with one extra factor `2x`, used to get two primes in `(n, 2n]`. -/
theorem real_ineq {x : ℝ} (x_large : (512 : ℝ) ≤ x) :
    x * (2 * x) ^ (√(2 * x) + 1) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x =>
    (log x + √(2 * x) * log (2 * x) - log 4 / 3 * x) + log (2 * x)
  have hf' : ∀ x, 0 < x → 0 < x * (2 * x) ^ (√(2 * x) + 1) / 4 ^ (x / 3) := fun x h =>
    div_pos (mul_pos h (rpow_pos_of_pos (mul_pos two_pos h) _)) (rpow_pos_of_pos four_pos _)
  have hf : ∀ x, 0 < x → f x = log (x * (2 * x) ^ (√(2 * x) + 1) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := rpow_pos_of_pos h6 (√(2 * x) + 1)
    rw [log_div (mul_pos h5 h7).ne' (rpow_pos_of_pos four_pos _).ne', log_mul h5.ne' h7.ne',
      log_rpow h6, log_rpow zero_lt_four]
    simp only [f]
    ring
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div, ← rpow_sub four_pos, ←
    mul_div 2 x, mul_div_left_comm, ← mul_one_sub, (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← log_nonpos_iff (hf' x h5).le, ← hf x h5]
  have h : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    apply ConcaveOn.add
    · apply ConcaveOn.sub
      · apply ConcaveOn.add
        · exact strictConcaveOn_log_Ioi.concaveOn.subset
            (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
        convert!
          ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap ((2 : ℝ) • LinearMap.id)))
          using 1
        ext x
        simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul]
        rw [← mul_lt_mul_iff_right₀ (two_pos)]
        norm_num1
        rfl
      apply ConvexOn.smul
      · refine div_nonneg (log_nonneg (by norm_num1)) (by norm_num1)
      · exact convexOn_id (convex_Ioi (0.5 : ℝ))
    · refine ((concaveOn_const (log 2) (convex_Ioi 0.5)).add
        (strictConcaveOn_log_Ioi.concaveOn.subset
          (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5))).congr ?_
      intro y hy
      have hy' : (0 : ℝ) < y := lt_trans (by norm_num) (Set.mem_Ioi.mp hy)
      simp only [Pi.add_apply]
      rw [log_mul two_ne_zero hy'.ne']
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 512, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), this, one_le_div (by positivity)]
    have e1 : (2 * 18 : ℝ) ^ ((6 : ℝ) + 1) = (36 : ℝ) ^ (7 : ℕ) := by
      rw [show (6 : ℝ) + 1 = ((7 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
    have e2 : (4 : ℝ) ^ ((18 : ℝ) / 3) = (4 : ℝ) ^ (6 : ℕ) := by
      rw [show (18 : ℝ) / 3 = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [e1, e2]; norm_num
  · have : √(2 * 512) = 32 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, this,
        div_le_one (by positivity)]
    have e1 : (512 : ℝ) * (2 * 512 : ℝ) ^ ((32 : ℝ) + 1) = (2 : ℝ) ^ ((339 : ℕ) : ℝ) := by
      rw [show (32 : ℝ) + 1 = ((33 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast,
        show (512 : ℝ) = 2 ^ 9 by norm_num, show (2 : ℝ) * 2 ^ 9 = 2 ^ 10 by norm_num,
        ← pow_mul, ← pow_add]
    have e2 : (4 : ℝ) ^ ((512 : ℝ) / 3) = (2 : ℝ) ^ ((1024 : ℝ) / 3) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
    rw [e1, e2]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num

end R

open Nat

theorem nat_ineq {n : ℕ} (n_large : 512 ≤ n) :
    n * (2 * n) ^ (sqrt (2 * n) + 1) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @cast_le ℝ]
  simp only [cast_mul, cast_pow, ← Real.rpow_natCast, cast_ofNat, cast_add, cast_one]
  refine _root_.trans ?_ (real_ineq (by exact_mod_cast n_large))
  gcongr
  · have n2_pos : 0 < 2 * n := by positivity
    exact mod_cast n2_pos
  · exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact cast_div_le.trans (by norm_cast)

/-- The part of the central binomial coefficient coming from primes up to `2n/3`. -/
theorem prod_small_le (n : ℕ) (n_large : 2 < n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p ≤
      (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  change ∏ x ∈ Finset.range (2 * n / 3 + 1), f x ≤ _
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

/-- If `p0` is the only prime in `(n, 2n]`, the central binomial coefficient is small. -/
theorem cb_le_of_one_prime (n : ℕ) (n_large : 2 < n) (p0 : ℕ) (hp0 : n < p0) (hp0' : p0 ≤ 2 * n)
    (one : ∀ p : ℕ, p.Prime → n < p → p ≤ 2 * n → p = p0) :
    centralBinom n ≤ 2 * n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  let S0 := Finset.range (2 * n / 3 + 1)
  have hnot : p0 ∉ S0 := by
    simp only [S0, Finset.mem_range]; omega
  have hsub : insert p0 S0 ⊆ Finset.range (2 * n + 1) := by
    intro x hx
    simp only [S0, Finset.mem_insert, Finset.mem_range] at hx ⊢
    omega
  have key : centralBinom n = ∏ x ∈ insert p0 S0, x ^ (centralBinom n).factorization x := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset hsub
    intro x hx h2x
    simp only [S0, Finset.mem_insert, Finset.mem_range, not_or] at hx h2x
    by_cases hp : x.Prime
    · by_cases hxn : x ≤ n
      · rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hxn (by omega),
          Nat.pow_zero]
      · exact absurd (one x hp (by omega) (by omega)) h2x.1
    · rw [factorization_eq_zero_of_not_prime n.centralBinom hp, Nat.pow_zero]
  rw [key, Finset.prod_insert hnot]
  exact Nat.mul_le_mul (pow_factorization_choose_le (by omega)) (prod_small_le n n_large)

/-- For `n ≥ 512` there are two primes in `(n, 2n]`. -/
theorem two_primes (n : ℕ) (hn : 512 ≤ n) :
    ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ n < p1 ∧ p1 < p2 ∧ p2 ≤ 2 * n := by
  obtain ⟨p0, hp0, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  by_contra hcon
  have one : ∀ p : ℕ, p.Prime → n < p → p ≤ 2 * n → p = p0 := by
    intro p hp hnp hp2
    rcases lt_trichotomy p p0 with h | h | h
    · exact absurd ⟨p, p0, hp, hp0, hnp, h, h2⟩ hcon
    · exact h
    · exact absurd ⟨p0, p, hp0, hp, h1, h, hp2⟩ hcon
  have hlt := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hcb := cb_le_of_one_prime n (by omega) p0 h1 h2 one
  have hmain := nat_ineq hn
  have : n * centralBinom n ≤ n * (2 * n) ^ (sqrt (2 * n) + 1) * 4 ^ (2 * n / 3) := by
    calc n * centralBinom n ≤ n * (2 * n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3))) :=
          Nat.mul_le_mul_left _ hcb
      _ = n * (2 * n) ^ (sqrt (2 * n) + 1) * 4 ^ (2 * n / 3) := by ring
  omega

/-- For a prime `q ≥ 11` there is a prime in `(q, 2q - 4]`. -/
theorem next_prime_le (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q) :
    ∃ r : ℕ, r.Prime ∧ q < r ∧ r + 4 ≤ 2 * q := by
  by_cases hbig : 514 ≤ q
  · obtain ⟨p1, p2, hp1, hp2, h1, h12, h2⟩ := two_primes (q - 2) (by omega)
    refine ⟨p2, hp2, ?_, by omega⟩
    by_contra hle
    have hq1 : p1 = q - 1 := by omega
    rcases hp1.eq_two_or_odd with h | h
    · omega
    rcases hq.eq_two_or_odd with h' | h'
    · omega
    omega
  · by_cases c1 : q < 17
    · exact ⟨17, by norm_num, by omega, by omega⟩
    by_cases c2 : q < 29
    · exact ⟨29, by norm_num, by omega, by omega⟩
    by_cases c3 : q < 53
    · exact ⟨53, by norm_num, by omega, by omega⟩
    by_cases c4 : q < 101
    · exact ⟨101, by norm_num, by omega, by omega⟩
    by_cases c5 : q < 197
    · exact ⟨197, by norm_num, by omega, by omega⟩
    by_cases c6 : q < 389
    · exact ⟨389, by norm_num, by omega, by omega⟩
    · exact ⟨773, by norm_num, by omega, by omega⟩


/-- Polynomial bound on primes: the n-th prime (0-indexed) is at most `n ^ 4` for `n ≥ 4`. -/
theorem nth_prime_le (n : ℕ) (hn : 4 ≤ n) : Nat.nth Nat.Prime n ≤ n ^ 4 := by
  suffices h : n < Nat.primeCounting (n ^ 4) by
    have := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := n ^ 4 + 1) (k := n) h
    omega
  have hpi := Chebyshev.pi_ge (n ^ 4)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hL2 : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hm : Real.log ((n ^ 4 : ℕ) : ℝ) = 4 * Real.log n := by
    push_cast; rw [Real.log_pow]; norm_num
  have hm1 : Real.log (((n ^ 4 : ℕ) : ℝ) + 1) ≤ Real.log 2 + 4 * Real.log n := by
    rw [← hm, ← Real.log_mul two_ne_zero (by positivity)]
    apply Real.log_le_log (by positivity)
    have : (1 : ℝ) ≤ ((n ^ 4 : ℕ) : ℝ) := by
      have : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    linarith
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have key : ((n : ℝ) + 1) ≤
      (((n ^ 4 : ℕ) : ℝ) * Real.log 2 - Real.log (((n ^ 4 : ℕ) : ℝ) + 1)) /
        Real.log ((n ^ 4 : ℕ) : ℝ) := by
    rw [hm, le_div_iff₀ (by positivity)]
    push_cast at hm1 ⊢
    have n2 : (n : ℝ) ^ 2 ≥ 16 := by nlinarith
    have h4 : (n : ℝ) ^ 4 ≥ 16 * (n : ℝ) ^ 2 := by nlinarith
    have h5 : ((n : ℝ) + 2) * Real.log n ≤ ((n : ℝ) + 2) * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hL2 (by linarith)
    have h6 : (n : ℝ) ^ 4 * 0.6931471803 ≤ (n : ℝ) ^ 4 * Real.log 2 :=
      mul_le_mul_of_nonneg_left l2.le (by positivity)
    nlinarith
  have : ((n : ℝ) + 1) ≤ (Nat.primeCounting (n ^ 4) : ℝ) := key.trans hpi
  have : n + 1 ≤ Nat.primeCounting (n ^ 4) := by exact_mod_cast this
  omega

theorem nth_prime_ge_seven (k : ℕ) (hk : 3 ≤ k) : 7 ≤ Nat.nth Nat.Prime k := by
  rw [← Nat.nth_prime_three_eq_seven]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hk

/-- Consecutive primes: any prime above `nth k` is at least `nth (k+1)`. -/
theorem nth_succ_le (k s : ℕ) (hs : s.Prime) (h : Nat.nth Nat.Prime k < s) :
    Nat.nth Nat.Prime (k + 1) ≤ s := by
  by_contra hc
  have := Nat.le_nth_of_lt_nth_succ (not_le.mp hc) hs
  omega

theorem nth_lt_succ (k : ℕ) : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)

end A185371P

open A185371P in
theorem OMA.solution : type_of% @OMA.S_oeis_a185371.main := by
  have pr : ∀ n, OMA.S_oeis_a185371.prime n = Nat.nth Nat.Prime (n - 1) := fun _ => rfl
  have ha : ∀ n, OMA.S_oeis_a185371.a n = OMA.S_oeis_a185371.prime n *
      OMA.S_oeis_a185371.prime (n + 1) / OMA.S_oeis_a185371.prime (n + 2) := fun _ => rfl
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [ha, pr, pr, pr, show k + 1 - 1 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega,
      show k + 1 + 2 - 1 = k + 2 by omega]
    set p := Nat.nth Nat.Prime k with hpdef
    set q := Nat.nth Nat.Prime (k + 1) with hqdef
    set r := Nat.nth Nat.Prime (k + 2) with hrdef
    have hp : p.Prime := Nat.prime_nth_prime k
    have hq : q.Prime := Nat.prime_nth_prime (k + 1)
    have hp7 : 7 ≤ p := nth_prime_ge_seven k (by omega)
    have hpq : p < q := nth_lt_succ k
    have hqr : q < r := nth_lt_succ (k + 1)
    obtain ⟨s, hs, hs1, hs2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
    have hq2 : q ≤ 2 * p := (nth_succ_le k s hs hs1).trans hs2
    obtain ⟨t, ht, ht1, ht2⟩ := next_prime_le q hq (by
      have := nth_prime_ge_seven k (by omega)
      have h11 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_prime_four_eq_eleven
      have : 11 ≤ q := by
        rw [← h11]; exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
      exact this)
    have hrt : r ≤ t := nth_succ_le (k + 1) t ht ht1
    have hr : r + 4 ≤ 2 * q := by omega
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    have hr0 : 0 < r := by omega
    have hkey : (p + 1) * r ≤ 2 * (p * q) := by nlinarith
    have hlow : (p + 1) / 2 ≤ p * q / r := by
      rw [Nat.le_div_iff_mul_le hr0]
      have h2 : (p + 1) / 2 * 2 = p + 1 := by omega
      nlinarith
    have hup : p * q / r < p := by
      rw [Nat.div_lt_iff_lt_mul hr0]
      exact Nat.mul_lt_mul_of_pos_left hqr (by omega)
    constructor
    · have h1 : (((p + 1) / 2 : ℕ) : ℚ) ≤ ((p * q / r : ℕ) : ℚ) := by exact_mod_cast hlow
      have h2 : (((p + 1) / 2 : ℕ) : ℚ) = ((p : ℚ) + 1) / 2 := by
        have : (p + 1) / 2 * 2 = p + 1 := by omega
        have : (((p + 1) / 2 : ℕ) : ℚ) * 2 = (p : ℚ) + 1 := by exact_mod_cast this
        linarith
      rw [h2] at h1
      linarith
    · exact_mod_cast hup
  · rintro ⟨C0, hC0⟩
    refine ⟨16 * max C0 0, 5, fun n hn => ?_⟩
    rw [ha, pr, pr, pr, show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega]
    have hc := hC0 (n + 1) (by omega)
    rw [pr, pr, show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega] at hc
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show k + 1 - 1 = k by omega] at *
    set p := Nat.nth Nat.Prime k with hpdef
    set q := Nat.nth Nat.Prime (k + 1) with hqdef
    set r := Nat.nth Nat.Prime (k + 1 + 1) with hrdef
    have hpq : p < q := nth_lt_succ k
    have hqr : q < r := nth_lt_succ (k + 1)
    have hr0 : 0 < r := by omega
    -- p - floor(pq/r) ≤ r - q
    have hdiv : p * q < r * (p * q / r + 1) := by
      have := Nat.div_add_mod (p * q) r
      have := Nat.mod_lt (p * q) hr0
      nlinarith
    have hnat : p + q ≤ r + p * q / r := by
      by_contra hc'
      push Not at hc'
      have e1 : r * (p * q / r + 1) ≤ r * (p + q - r) := Nat.mul_le_mul_left _ (by omega)
      have hpr : (p : ℤ) ≤ r := by
        have : p ≤ r := by omega
        exact_mod_cast this
      have hqr' : (q : ℤ) ≤ r := by exact_mod_cast hqr.le
      have e3 : ((r * (p + q - r) : ℕ) : ℤ) = (r : ℤ) * ((p : ℤ) + q - r) := by
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt (lt_of_le_of_lt (Nat.le_add_right r _) hc')), Nat.cast_add]
      have e4 : ((p * q : ℕ) : ℤ) < ((r * (p * q / r + 1) : ℕ) : ℤ) := by exact_mod_cast hdiv
      have e5 : ((r * (p * q / r + 1) : ℕ) : ℤ) ≤ ((r * (p + q - r) : ℕ) : ℤ) := by
        exact_mod_cast e1
      push_cast at e4
      rw [e3] at e5
      nlinarith [mul_le_mul_of_nonneg_left hqr' (show (0 : ℤ) ≤ r - p by linarith)]
    have hreal : (p : ℝ) - ((p * q / r : ℕ) : ℝ) ≤ (r : ℝ) - q := by
      have : ((p + q : ℕ) : ℝ) ≤ ((r + p * q / r : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this
      linarith
    -- polynomial bound on q
    have hq4 : q ≤ (k + 1) ^ 4 := nth_prime_le (k + 1) (by omega)
    have hq1 : (1 : ℝ) ≤ q := by
      have : 1 ≤ q := by omega
      exact_mod_cast this
    have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
    have hlogq : Real.log q ≤ 4 * Real.log ((k + 1 : ℕ) : ℝ) := by
      have e : (4 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) = Real.log (((k + 1 : ℕ) : ℝ) ^ 4) := by
        rw [Real.log_pow]; norm_num
      rw [e]
      apply Real.log_le_log (by linarith)
      exact_mod_cast hq4
    have hsq : Real.log q ^ 2 ≤ (4 * Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogq0 hlogq 2
    have hM : C0 * Real.log q ^ 2 ≤ max C0 0 * Real.log q ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hM2 : max C0 0 * Real.log q ^ 2 ≤ max C0 0 * (4 * Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (le_max_right _ _)
    have : (r : ℝ) - q ≤ C0 * Real.log q ^ 2 := hc
    nlinarith
