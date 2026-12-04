import OMAReductions.R_oeis_a263023_R1

-- Step oeis-a263023.R1.H1: hypothesis H1 of reduction oeis-a263023.R1
-- Credit: @JJYYY-JJY
-- Finite check in the kernel: one pass over 0, 1, ..., 104743 counts the primes (trial division by the
-- primes up to 317) and, at the n-th prime q with previous prime p, checks the natural-number
-- inequality q ^ n < p ^ (n + 1); taking n-th roots gives q < p ^ (1 + 1 / n).

namespace OMA.A263023Proof

open Nat

/-- The primes up to `317`, enough for trial division below `324 ^ 2 = 104976`. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
    311, 313, 317]

/-- Trial division by every `d` with `2 ≤ d ≤ 17`; decides primality below `18 ^ 2 = 324`. -/
def isPrimeT (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range' 2 16).all (fun d => decide (m ≤ d) || m % d != 0)

theorem isPrimeT_iff {m : ℕ} (hm : m < 324) : isPrimeT m = true ↔ m.Prime := by
  unfold isPrimeT
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hp
    have hm0 : 0 < m := by omega
    have hsq := Nat.minFac_sq_le_self hm0 hp
    have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt h2).1 hp
    have hge : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    have h18 : m.minFac < 18 := by nlinarith
    rcases hall m.minFac ⟨hge, by omega⟩ with h | h
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdm : m ≤ d
    · exact Or.inl hdm
    · right
      intro h0
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

theorem smallPrimes_complete : ∀ d < 324, isPrimeT d = true → d ∈ smallPrimes := by
  decide +kernel

theorem smallPrimes_two_le : ∀ d ∈ smallPrimes, 2 ≤ d := by decide +kernel

/-- Trial division by `smallPrimes`; decides primality below `324 ^ 2`. -/
def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes.all (fun d => decide (m ≤ d) || m % d != 0)

theorem isPrimeB_iff {m : ℕ} (hm : m < 104976) : isPrimeB m = true ↔ m.Prime := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hp
    have hm0 : 0 < m := by omega
    have hsq := Nat.minFac_sq_le_self hm0 hp
    have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt h2).1 hp
    have hmp := Nat.minFac_prime (show m ≠ 1 by omega)
    have h324 : m.minFac < 324 := by nlinarith
    have hmem := smallPrimes_complete _ h324 ((isPrimeT_iff h324).2 hmp)
    rcases hall _ hmem with h | h
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdm : m ≤ d
    · exact Or.inl hdm
    · right
      intro h0
      have := smallPrimes_two_le d hd
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- `go f x c p` scans `x, x + 1, ..., x + f - 1`, where `c` is the number of primes below `x`
and `p` the largest of them. At each prime `x` with `1 ≤ c` it checks `x ^ c < p ^ (c + 1)`;
at the end it checks that at least `10001` primes were seen. -/
def go : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, _ => decide (10001 ≤ c)
  | f + 1, x, c, p =>
    if isPrimeB x then (decide (c = 0) || decide (x ^ c < p ^ (c + 1))) && go f (x + 1) (c + 1) x
    else go f (x + 1) c p

theorem go_sound : ∀ (f x c p : ℕ), go f x c p = true → x + f ≤ 104976 →
    count Nat.Prime x = c → (1 ≤ c → p = nth Nat.Prime (c - 1)) →
    10001 ≤ count Nat.Prime (x + f) ∧
    ∀ n, c ≤ n → 1 ≤ n → nth Nat.Prime n < x + f →
      nth Nat.Prime n ^ n < nth Nat.Prime (n - 1) ^ (n + 1)
  | 0, x, c, p, h, _, hc, _ => by
    simp only [go, decide_eq_true_eq] at h
    refine ⟨by rw [Nat.add_zero, hc]; exact h, fun n hn _ hlt => ?_⟩
    exfalso
    have hle : x ≤ nth Nat.Prime n := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).1 (hc ▸ hn)
    omega
  | f + 1, x, c, p, h, hb, hc, hp => by
    have hx : x < 104976 := by omega
    by_cases hpx : isPrimeB x = true
    · rw [go, if_pos hpx] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨hineq, hrest⟩ := h
      have hxp : x.Prime := (isPrimeB_iff hx).1 hpx
      have hnth : nth Nat.Prime c = x := hc ▸ Nat.nth_count hxp
      have hc' : count Nat.Prime (x + 1) = c + 1 := by simp [Nat.count_succ, hc, hxp]
      obtain ⟨h1, h2⟩ := go_sound f (x + 1) (c + 1) x hrest (by omega) hc'
        (fun _ => by rw [Nat.add_sub_cancel]; exact hnth.symm)
      refine ⟨by rw [show x + (f + 1) = x + 1 + f by omega]; exact h1, fun n hn h1n hlt => ?_⟩
      rcases Nat.lt_or_ge n (c + 1) with hlt' | hge
      · obtain rfl : n = c := by omega
        rcases hineq with h0 | hineq
        · omega
        · rw [hnth, ← hp h1n]
          exact hineq
      · exact h2 n hge h1n (by omega)
    · rw [go, if_neg hpx] at h
      have hxp : ¬ x.Prime := fun hh => hpx ((isPrimeB_iff hx).2 hh)
      have hc' : count Nat.Prime (x + 1) = c := by simp [Nat.count_succ, hc, hxp]
      obtain ⟨h1, h2⟩ := go_sound f (x + 1) c p h (by omega) hc' hp
      exact ⟨by rw [show x + (f + 1) = x + 1 + f by omega]; exact h1,
        fun n hn h1n hlt => h2 n hn h1n (by omega)⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem walk_ok : go 104744 0 0 0 = true := by decide +kernel

theorem nat_ineq {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 10000) :
    nth Nat.Prime n ^ n < nth Nat.Prime (n - 1) ^ (n + 1) := by
  obtain ⟨hcount, hall⟩ := go_sound 104744 0 0 0 walk_ok (by norm_num) (Nat.count_zero _)
    (fun h => absurd h (by norm_num))
  exact hall n (Nat.zero_le _) h1 (Nat.nth_lt_of_lt_count (by omega))

theorem real_ineq {n : ℕ} (hn0 : n ≠ 0) {p q : ℕ} (key : q ^ n < p ^ (n + 1)) :
    (q : ℝ) < (p : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hkey : (q : ℝ) ^ n < (p : ℝ) ^ (n + 1) := by exact_mod_cast key
  have e1 : (p : ℝ) ^ (1 + 1 / (n : ℝ)) = ((p : ℝ) ^ (n + 1)) ^ ((n : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
    congr 1
    push_cast
    field_simp
  rw [e1]
  calc (q : ℝ) = ((q : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hn0).symm
    _ < ((p : ℝ) ^ (n + 1)) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by positivity) hkey (by positivity)

end OMA.A263023Proof

open OMA.S_oeis_a263023 OMA.A263023Proof in
theorem OMA.solution : OMA.R_oeis_a263023_R1.H1 := by
  intro n h1 hn
  unfold prime
  rw [Nat.add_sub_cancel]
  exact real_ineq (by omega) (nat_ineq h1 hn)
