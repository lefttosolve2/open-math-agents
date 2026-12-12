import OMAReductions.R_oeis_a353757_R1

-- Step oeis-a353757.R1.H1 of OEIS A353757. Credit: @lxc83683625

namespace FiniteA353757
open OMA.S_oeis_a353757

/-- Trial division stops once the next odd trial divisor exceeds the square root. -/
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | t + 1, d =>
    if n < d * d then n else if d ∣ n then d else trial n t (d + 2)

private theorem trial_eq (n t d : ℕ) (h : n < (d + 2*t) * (d + 2*t)) :
    trial n t d = Nat.minFacAux n d := by
  induction t generalizing d with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at h
    rw [Nat.minFacAux, if_pos h]
    rfl
  | succ t ih =>
    rw [trial, Nat.minFacAux]
    split
    · rfl
    · split
      · rfl
      · apply ih
        simpa only [show d + 2 * (t + 1) = d + 2 + 2 * t by omega] using h

private def cap : ℕ := 640000
private def primeProduct : ℕ := 468405945691230122082552154507771119834390665276571642098039242897988331047759657246743920587707038738581673615379942781905304971093178687760838827377684382162234213457490285552993515609716889055339546621883883956670689571966765071949122838217955191272461334371217858490868099798621835205156211529050798512840706877961950179815310

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem primeProduct_eq : primeProduct = primorial 800 := by decide +kernel

/-- Below 800² a composite has a prime factor at most 800. -/
private theorem large_prime_iff (n : ℕ) (hl : 800 < n) (hc : n < cap) :
    n.gcd primeProduct = 1 ↔ n.Prime := by
  rw [primeProduct_eq]
  constructor
  · intro hg
    by_contra hn
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).mp
      (Nat.minFac_le_div (by omega) hn)
    have hm : n.minFac ≤ 800 := by
      by_contra! h
      have hsq := Nat.mul_le_mul (show 800 ≤ n.minFac by omega) (show 800 ≤ n.minFac by omega)
      unfold cap at hc
      omega
    exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_primorial_iff.mpr hm))
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_gt hl) (hp.dvd_primorial_iff.mp h))

private def smallFactor (n : ℕ) : ℕ :=
  if 2 ∣ n then 2 else if 800 < n ∧ n.gcd primeProduct = 1 then n else trial n 400 3

private theorem smallFactor_eq (n : ℕ) (hn : n < cap) : smallFactor n = n.minFac := by
  by_cases he : 2 ∣ n
  · simp [smallFactor, Nat.minFac, he]
  · by_cases hp : 800 < n ∧ n.gcd primeProduct = 1
    · simpa only [smallFactor, if_neg he, if_pos hp] using
        ((large_prime_iff n hp.1 hn).mp hp.2).minFac_eq.symm
    · simp only [smallFactor, if_neg he, if_neg hp, Nat.minFac]
      exact trial_eq n 400 3 (lt_trans hn (by decide))

private def primeTest (n : ℕ) : Bool :=
  if 800 < n then decide (n.gcd primeProduct = 1) else decide (2 ≤ n ∧ smallFactor n = n)
private theorem primeTest_iff (n : ℕ) (hn : n < cap) : primeTest n = true ↔ n.Prime := by
  by_cases h : 800 < n
  · simpa [primeTest, h] using large_prime_iff n h hn
  · simp only [primeTest, if_neg h, decide_eq_true_eq, smallFactor_eq n hn, Nat.prime_def_minFac]

/-- Greatest prime at most n, with 1 for the empty initial segment. -/
private def previous : ℕ → ℕ
  | 0 => 1
  | n + 1 => if primeTest (n + 1) then n + 1 else previous n

private theorem previous_eq (n : ℕ) (hn : n < cap) :
    previous n = if Nat.count Nat.Prime (n+1) = 0 then 1
      else Nat.nth Nat.Prime (Nat.count Nat.Prime (n+1)-1) := by
  induction n with
  | zero => simp [previous, Nat.count_succ, Nat.not_prime_zero]
  | succ n ih =>
    rw [previous, Nat.count_succ]
    by_cases hp : (n+1).Prime
    · simp only [(primeTest_iff _ hn).2 hp, if_true, hp, Nat.add_one_ne_zero,
        if_false, Nat.add_sub_cancel, Nat.nth_count hp]
    · have hb : primeTest (n+1) = false := by
        cases ht : primeTest (n+1) <;> simp_all [primeTest_iff _ hn]
      simpa [hb, hp] using ih (by omega)

private theorem before_prime (p : ℕ) (hp : p.Prime) (hc : p < cap) :
    previous (p-1) =
      (if p = 2 then 1 else Nat.nth Nat.Prime (Nat.primeCounting p - 2)) := by
  by_cases h2 : p = 2
  · subst p
    decide
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hcount : 0 < Nat.count Nat.Prime p :=
      lt_of_lt_of_le (show 0 < Nat.count Nat.Prime 3 by decide)
        (Nat.count_monotone Nat.Prime hp3)
    rw [if_neg h2, previous_eq _ (by omega), show p - 1 + 1 = p by omega,
      if_neg hcount.ne', Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    simp [hp]

private def factors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | t+1, n => if n < 2 then [] else
      let p := smallFactor n
      p :: factors t (n/p)

private theorem factors_eq (t n : ℕ) (hn : n < 2^(t+1)) (hc : n < cap) :
    factors t n = n.primeFactorsList := by
  induction t generalizing n with
  | zero =>
    simp only [Nat.zero_add, pow_one] at hn
    interval_cases n <;> simp [factors]
  | succ t ih =>
    by_cases h : n < 2
    · interval_cases n <;> simp [factors]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
      have hp := (Nat.minFac_prime (show m + 2 ≠ 1 by omega)).two_le
      rw [factors, if_neg h, smallFactor_eq _ hc, Nat.primeFactorsList]
      apply congrArg (List.cons (m+2).minFac)
      apply ih
      · apply (Nat.div_lt_iff_lt_mul (by omega)).2
        rw [pow_succ] at hn
        exact lt_of_lt_of_le hn (Nat.mul_le_mul_left _ hp)
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) hc

private def pieces (n : ℕ) (value : ℕ → ℕ → ℕ) : ℕ :=
  let fs := factors 20 n
  (fs.dedup.map (fun p => value p (fs.count p))).prod

private theorem pieces_eq (n : ℕ) (hn : n < cap) (v : ℕ → ℕ → ℕ) :
    pieces n v = ∏ p ∈ n.primeFactors, v p (n.factorization p) := by
  simp only [pieces, factors_eq 20 n (lt_trans hn (by decide)) hn, Nat.primeFactorsList_count_eq]
  rw [← List.prod_toFinset _ (List.nodup_dedup _)]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp

private def sumDiv (n : ℕ) : ℕ :=
  pieces n fun p e => ∑ j ∈ Finset.range (e + 1), p ^ j

private theorem sumDiv_eq (n : ℕ) (hn : n ≠ 0) (hc : n < cap) :
    sumDiv n = ArithmeticFunction.sigma 1 n := by
  rw [sumDiv, pieces_eq _ hc,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

private def calcF (n : ℕ) : ℕ :=
  pieces n fun p e => (p ^ (e-1) * (p-1)) * previous (p-1) ^ e

private theorem calcF_eq (n : ℕ) (hn : n ≠ 0) (hc : n < cap) : calcF n = f n := by
  rw [calcF, pieces_eq _ hc, f, Nat.totient_eq_prod_factorization hn, shiftDown,
    Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_eq_prod_primeFactors,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [before_prime p (Nat.prime_of_mem_primeFactors hp)
    (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_primeFactors hp)) hc)]

private def test (n : ℕ) : Bool :=
  let s := sumDiv n
  decide (0 < s ∧ s < cap ∧ calcF s ≠ calcF n)

private theorem test_sound (n : ℕ) (hn : 0 < n) (hc : n < cap) (ht : test n = true) : a n ≠ 0 := by
  simp only [test, decide_eq_true_eq] at ht
  obtain ⟨hs, hsc, hne⟩ := ht
  rw [calcF_eq _ hs.ne' hsc, calcF_eq _ hn.ne' hc, sumDiv_eq _ hn.ne' hc] at hne
  exact sub_ne_zero.mpr (by exact_mod_cast hne)

/-- Check an inclusive start and a count. The range lemma gives its logical meaning. -/
private def scan : ℕ → ℕ → Bool
  | 0, _ => true
  | count+1, start => test start && scan count (start+1)

private def verified (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → test n = true

private theorem from_scan (count start : ℕ) (h : scan count start = true) :
    verified start (start+count) := by
  intro n hlo hhi
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : n = start
    · simpa [he] using first
    · exact ih (start+1) rest (by omega) (by omega)

private theorem join_ranges (lo mid hi : ℕ) (left : verified lo mid)
    (right : verified mid hi) : verified lo hi := by
  intro n hlo hhi
  by_cases h : n < mid
  · exact left n hlo h
  · exact right n (by omega) hhi

/- The disjoint half-open intervals below cover exactly 2 ≤ n ≤ 100000.
Each block is reduced by the Lean kernel. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_2 : verified 2 2050 :=
  from_scan 2048 2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_2050 : verified 2050 4098 :=
  from_scan 2048 2050 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_4098 : verified 4098 6146 :=
  from_scan 2048 4098 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_6146 : verified 6146 8194 :=
  from_scan 2048 6146 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_8194 : verified 8194 10242 :=
  from_scan 2048 8194 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_10242 : verified 10242 12290 :=
  from_scan 2048 10242 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_12290 : verified 12290 14338 :=
  from_scan 2048 12290 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_14338 : verified 14338 16386 :=
  from_scan 2048 14338 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_16386 : verified 16386 18434 :=
  from_scan 2048 16386 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_18434 : verified 18434 20482 :=
  from_scan 2048 18434 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_20482 : verified 20482 22530 :=
  from_scan 2048 20482 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_22530 : verified 22530 24578 :=
  from_scan 2048 22530 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_24578 : verified 24578 26626 :=
  from_scan 2048 24578 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_26626 : verified 26626 28674 :=
  from_scan 2048 26626 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_28674 : verified 28674 30722 :=
  from_scan 2048 28674 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_30722 : verified 30722 32770 :=
  from_scan 2048 30722 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_32770 : verified 32770 34818 :=
  from_scan 2048 32770 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_34818 : verified 34818 36866 :=
  from_scan 2048 34818 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_36866 : verified 36866 38914 :=
  from_scan 2048 36866 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_38914 : verified 38914 40962 :=
  from_scan 2048 38914 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_40962 : verified 40962 43010 :=
  from_scan 2048 40962 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_43010 : verified 43010 45058 :=
  from_scan 2048 43010 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_45058 : verified 45058 47106 :=
  from_scan 2048 45058 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_47106 : verified 47106 49154 :=
  from_scan 2048 47106 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_49154 : verified 49154 51202 :=
  from_scan 2048 49154 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_51202 : verified 51202 53250 :=
  from_scan 2048 51202 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_53250 : verified 53250 55298 :=
  from_scan 2048 53250 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_55298 : verified 55298 57346 :=
  from_scan 2048 55298 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_57346 : verified 57346 59394 :=
  from_scan 2048 57346 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_59394 : verified 59394 61442 :=
  from_scan 2048 59394 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_61442 : verified 61442 63490 :=
  from_scan 2048 61442 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_63490 : verified 63490 65538 :=
  from_scan 2048 63490 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_65538 : verified 65538 67586 :=
  from_scan 2048 65538 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_67586 : verified 67586 69634 :=
  from_scan 2048 67586 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_69634 : verified 69634 71682 :=
  from_scan 2048 69634 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_71682 : verified 71682 73730 :=
  from_scan 2048 71682 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_73730 : verified 73730 75778 :=
  from_scan 2048 73730 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_75778 : verified 75778 77826 :=
  from_scan 2048 75778 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_77826 : verified 77826 79874 :=
  from_scan 2048 77826 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_79874 : verified 79874 81922 :=
  from_scan 2048 79874 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_81922 : verified 81922 83970 :=
  from_scan 2048 81922 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_83970 : verified 83970 86018 :=
  from_scan 2048 83970 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_86018 : verified 86018 88066 :=
  from_scan 2048 86018 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_88066 : verified 88066 90114 :=
  from_scan 2048 88066 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_90114 : verified 90114 92162 :=
  from_scan 2048 90114 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_92162 : verified 92162 94210 :=
  from_scan 2048 92162 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_94210 : verified 94210 96258 :=
  from_scan 2048 94210 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_96258 : verified 96258 98306 :=
  from_scan 2048 96258 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem checked_98306 : verified 98306 100001 :=
  from_scan 1695 98306 (by decide +kernel)

private theorem checked_range : verified 2 100001 :=
  (join_ranges 2 49154 100001
      (join_ranges 2 24578 49154
      (join_ranges 2 12290 24578
      (join_ranges 2 6146 12290
      (join_ranges 2 2050 6146
      checked_2
      (join_ranges 2050 4098 6146
      checked_2050
      checked_4098))
      (join_ranges 6146 8194 12290
      checked_6146
      (join_ranges 8194 10242 12290
      checked_8194
      checked_10242)))
      (join_ranges 12290 18434 24578
      (join_ranges 12290 14338 18434
      checked_12290
      (join_ranges 14338 16386 18434
      checked_14338
      checked_16386))
      (join_ranges 18434 20482 24578
      checked_18434
      (join_ranges 20482 22530 24578
      checked_20482
      checked_22530))))
      (join_ranges 24578 36866 49154
      (join_ranges 24578 30722 36866
      (join_ranges 24578 26626 30722
      checked_24578
      (join_ranges 26626 28674 30722
      checked_26626
      checked_28674))
      (join_ranges 30722 32770 36866
      checked_30722
      (join_ranges 32770 34818 36866
      checked_32770
      checked_34818)))
      (join_ranges 36866 43010 49154
      (join_ranges 36866 38914 43010
      checked_36866
      (join_ranges 38914 40962 43010
      checked_38914
      checked_40962))
      (join_ranges 43010 45058 49154
      checked_43010
      (join_ranges 45058 47106 49154
      checked_45058
      checked_47106)))))
      (join_ranges 49154 73730 100001
      (join_ranges 49154 61442 73730
      (join_ranges 49154 55298 61442
      (join_ranges 49154 51202 55298
      checked_49154
      (join_ranges 51202 53250 55298
      checked_51202
      checked_53250))
      (join_ranges 55298 57346 61442
      checked_55298
      (join_ranges 57346 59394 61442
      checked_57346
      checked_59394)))
      (join_ranges 61442 67586 73730
      (join_ranges 61442 63490 67586
      checked_61442
      (join_ranges 63490 65538 67586
      checked_63490
      checked_65538))
      (join_ranges 67586 69634 73730
      checked_67586
      (join_ranges 69634 71682 73730
      checked_69634
      checked_71682))))
      (join_ranges 73730 86018 100001
      (join_ranges 73730 79874 86018
      (join_ranges 73730 75778 79874
      checked_73730
      (join_ranges 75778 77826 79874
      checked_75778
      checked_77826))
      (join_ranges 79874 81922 86018
      checked_79874
      (join_ranges 81922 83970 86018
      checked_81922
      checked_83970)))
      (join_ranges 86018 92162 100001
      (join_ranges 86018 88066 92162
      checked_86018
      (join_ranges 88066 90114 92162
      checked_88066
      checked_90114))
      (join_ranges 92162 96258 100001
      (join_ranges 92162 94210 96258
      checked_92162
      checked_94210)
      (join_ranges 96258 98306 100001
      checked_96258
      checked_98306))))))

end FiniteA353757

theorem OMA.solution : OMA.R_oeis_a353757_R1.H1 := by
  intro n hn hmax
  apply FiniteA353757.test_sound n (by omega) (by unfold FiniteA353757.cap; omega)
  exact FiniteA353757.checked_range n hn (by omega)
