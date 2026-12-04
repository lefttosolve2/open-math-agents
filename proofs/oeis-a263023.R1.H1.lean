import OMAReductions.R_oeis_a263023_R1

-- Step oeis-a263023.R1.H1: hypothesis H1 of reduction oeis-a263023.R1
-- Credit: @JJYYY-JJY
-- Finite check in the kernel, in chunks: one pass over 0, 1, ..., 104743 counts the primes (trial division by the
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
and `p` the largest of them. At each prime `x` with `1 ≤ c` it checks `x ^ c < p ^ (c + 1)`.
It returns the state after the scan, or `none` if a check fails. -/
def go : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, x, c, p => some (x, c, p)
  | f + 1, x, c, p =>
    if isPrimeB x then
      if (decide (c = 0) || decide (x ^ c < p ^ (c + 1))) = true then go f (x + 1) (c + 1) x
      else none
    else go f (x + 1) c p

theorem go_chunk_aux : ∀ (f g x c p x' c' p' : ℕ), go f x c p = some (x', c', p') →
    go (f + g) x c p = go g x' c' p'
  | 0, g, x, c, p, x', c', p', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [Nat.zero_add]
  | f + 1, g, x, c, p, x', c', p', h => by
    rw [show f + 1 + g = (f + g) + 1 by omega, go]
    rw [go] at h
    by_cases hpx : isPrimeB x = true
    · rw [if_pos hpx] at h ⊢
      by_cases hc : (decide (c = 0) || decide (x ^ c < p ^ (c + 1))) = true
      · rw [if_pos hc] at h ⊢
        exact go_chunk_aux f g _ _ _ x' c' p' h
      · rw [if_neg hc] at h
        simp at h
    · rw [if_neg hpx] at h ⊢
      exact go_chunk_aux f g _ _ _ x' c' p' h

theorem go_chunk {f g x c p x' c' p' : ℕ} (h : go f x c p = some (x', c', p')) :
    go (f + g) x c p = go g x' c' p' :=
  go_chunk_aux f g x c p x' c' p' h

theorem go_sound : ∀ (f x c p x' c' p' : ℕ), go f x c p = some (x', c', p') →
    x + f ≤ 104976 → count Nat.Prime x = c → (1 ≤ c → p = nth Nat.Prime (c - 1)) →
    count Nat.Prime (x + f) = c' ∧
    ∀ n, c ≤ n → 1 ≤ n → nth Nat.Prime n < x + f →
      nth Nat.Prime n ^ n < nth Nat.Prime (n - 1) ^ (n + 1)
  | 0, x, c, p, x', c', p', h, _, hc, _ => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨by rw [Nat.add_zero, hc]; exact h.2.1, fun n hn _ hlt => ?_⟩
    exfalso
    have hle : x ≤ nth Nat.Prime n :=
      (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).1 (hc ▸ hn)
    omega
  | f + 1, x, c, p, x', c', p', h, hb, hc, hp => by
    have hx : x < 104976 := by omega
    rw [go] at h
    by_cases hpx : isPrimeB x = true
    · rw [if_pos hpx] at h
      by_cases hcond : (decide (c = 0) || decide (x ^ c < p ^ (c + 1))) = true
      · rw [if_pos hcond] at h
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
        have hxp : x.Prime := (isPrimeB_iff hx).1 hpx
        have hnth : nth Nat.Prime c = x := hc ▸ Nat.nth_count hxp
        have hc' : count Nat.Prime (x + 1) = c + 1 := by simp [Nat.count_succ, hc, hxp]
        obtain ⟨h1, h2⟩ := go_sound f (x + 1) (c + 1) x x' c' p' h (by omega) hc'
          (fun _ => by rw [Nat.add_sub_cancel]; exact hnth.symm)
        refine ⟨by rw [show x + (f + 1) = x + 1 + f by omega]; exact h1,
          fun n hn h1n hlt => ?_⟩
        rcases Nat.lt_or_ge n (c + 1) with hlt' | hge
        · obtain rfl : n = c := by omega
          rcases hcond with h0 | hineq
          · omega
          · rw [hnth, ← hp h1n]
            exact hineq
        · exact h2 n hge h1n (by omega)
      · rw [if_neg hcond] at h
        simp at h
    · rw [if_neg hpx] at h
      have hxp : ¬ x.Prime := fun hh => hpx ((isPrimeB_iff hx).2 hh)
      have hc' : count Nat.Prime (x + 1) = c := by simp [Nat.count_succ, hc, hxp]
      obtain ⟨h1, h2⟩ := go_sound f (x + 1) c p x' c' p' h (by omega) hc' hp
      exact ⟨by rw [show x + (f + 1) = x + 1 + f by omega]; exact h1,
        fun n hn h1n hlt => h2 n hn h1n (by omega)⟩

-- The scan in chunks: each chunk is its own kernel computation, which keeps memory small.
set_option maxRecDepth 100000 in
theorem chunk0 : go 6000 0 0 0 = some (6000, 783, 5987) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk1 : go 6000 6000 783 5987 = some (12000, 1438, 11987) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk2 : go 6000 12000 1438 11987 = some (18000, 2064, 17989) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3 : go 6000 18000 2064 17989 = some (24000, 2668, 23993) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4 : go 6000 24000 2668 23993 = some (30000, 3245, 29989) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk5 : go 6000 30000 3245 29989 = some (36000, 3824, 35999) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk6 : go 6000 36000 3824 35999 = some (42000, 4392, 41999) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk7 : go 6000 42000 4392 41999 = some (48000, 4946, 47981) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk8 : go 6000 48000 4946 47981 = some (54000, 5500, 53993) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk9 : go 6000 54000 5500 53993 = some (60000, 6057, 59999) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk10 : go 6000 60000 6057 59999 = some (66000, 6591, 65993) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk11 : go 6000 66000 6591 65993 = some (72000, 7128, 71999) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk12 : go 6000 72000 7128 71999 = some (78000, 7662, 77999) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk13 : go 6000 78000 7662 77999 = some (84000, 8190, 83987) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk14 : go 6000 84000 8190 83987 = some (90000, 8713, 89989) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk15 : go 6000 90000 8713 89989 = some (96000, 9252, 95989) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk16 : go 6000 96000 9252 95989 = some (102000, 9766, 101999) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk17 : go 2744 102000 9766 101999 = some (104744, 10001, 104743) := by
  decide +kernel


theorem walk : go (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (2744)))))))))))))))))) 0 0 0 = some (104744, 10001, 104743) :=
  (go_chunk chunk0).trans ((go_chunk chunk1).trans ((go_chunk chunk2).trans ((go_chunk chunk3).trans ((go_chunk chunk4).trans ((go_chunk chunk5).trans ((go_chunk chunk6).trans ((go_chunk chunk7).trans ((go_chunk chunk8).trans ((go_chunk chunk9).trans ((go_chunk chunk10).trans ((go_chunk chunk11).trans ((go_chunk chunk12).trans ((go_chunk chunk13).trans ((go_chunk chunk14).trans ((go_chunk chunk15).trans ((go_chunk chunk16).trans chunk17))))))))))))))))

theorem nat_ineq {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 10000) :
    nth Nat.Prime n ^ n < nth Nat.Prime (n - 1) ^ (n + 1) := by
  obtain ⟨hcount, hall⟩ := go_sound _ 0 0 0 _ _ _ walk (by norm_num) (Nat.count_zero _)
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
