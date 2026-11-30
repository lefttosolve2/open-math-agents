import OMAReductions.R_oeis_a387790_R1

-- Step H1 of reduction oeis-a387790.R1 (reductions/oeis-a387790.R1.lean)
-- Credit: @julianibarz

namespace A387790Finite

open OMA.S_oeis_a387790 (S)

-- Record each positive prime prefix as its index and sum, along with the current totals.
def primePrefixes : ℕ → List (ℕ × ℕ) × ℕ × ℕ
  | 0 => ([], 0, 0)
  | m + 1 =>
    let (values, count, total) := primePrefixes m
    if Nat.Prime m then ((count + 1, total + m) :: values, count + 1, total + m)
    else (values, count, total)

theorem primePrefixes_spec (m : ℕ) :
    (primePrefixes m).2.1 = Nat.count Nat.Prime m ∧
      (primePrefixes m).2.2 = S (primePrefixes m).2.1 ∧
      ∀ p ∈ (primePrefixes m).1, 0 < p.1 ∧ p.2 = S p.1 := by
  induction m with
  | zero => simp [primePrefixes, S]
  | succ m ih =>
    rcases hstate : primePrefixes m with ⟨values, count, total⟩
    simp only [hstate] at ih
    rcases ih with ⟨hcount, htotal, hvalues⟩
    rw [primePrefixes, hstate]
    by_cases hp : Nat.Prime m
    · have hprime : Nat.nth Nat.Prime count = m := by
        rw [hcount, Nat.nth_count hp]
      have hsum : S (count + 1) = total + m := by
        rw [S, Finset.sum_range_succ, ← S, ← htotal, hprime]
      simp only [if_pos hp]
      refine ⟨?_, hsum.symm, ?_⟩
      · rw [Nat.count_succ, if_pos hp, ← hcount]
      · intro p hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨Nat.zero_lt_succ _, hsum.symm⟩
        · exact hvalues p hp'
    · simp only [if_neg hp]
      refine ⟨?_, htotal, hvalues⟩
      rw [Nat.count_succ, if_neg hp, Nat.add_zero, ← hcount]

-- Shifting by a candidate sum adds it to every value already represented by the mask.
def addChoices (scale base : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => (base <<< (scale * p.2)) ||| addChoices scale base ps

theorem addChoices_sound {scale base n : ℕ} {ps : List (ℕ × ℕ)}
    (h : (addChoices scale base ps).testBit n = true) :
    ∃ p ∈ ps, scale * p.2 ≤ n ∧ base.testBit (n - scale * p.2) = true := by
  induction ps with
  | nil => simp [addChoices] at h
  | cons p ps ih =>
    simp only [addChoices, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      exact ⟨p, List.mem_cons_self, by simpa using h.1, h.2⟩
    · obtain ⟨q, hq, hb⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem p hq, hb⟩

def representable (ps : List (ℕ × ℕ)) : ℕ :=
  addChoices 2 (addChoices 1 (addChoices 1 1 ps) ps) ps

theorem representable_sound {ps : List (ℕ × ℕ)} {n : ℕ}
    (h : (representable ps).testBit n = true) :
    ∃ i ∈ ps, ∃ j ∈ ps, ∃ k ∈ ps, i.2 + j.2 + 2 * k.2 = n := by
  unfold representable at h
  obtain ⟨k, hk, hkn, hb⟩ := addChoices_sound h
  obtain ⟨j, hj, hjn, hb⟩ := addChoices_sound hb
  obtain ⟨i, hi, hin, hb⟩ := addChoices_sound hb
  refine ⟨i, hi, j, hj, k, hk, ?_⟩
  change (2 ^ (0 : ℕ)).testBit _ = true at hb
  simp only [Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hjn hin hb
  omega

theorem testBit_of_interval {mask lo length n : ℕ}
    (hc : (mask >>> lo) &&& ((1 <<< length) - 1) = (1 <<< length) - 1)
    (hlo : lo ≤ n) (hhi : n - lo < length) : mask.testBit n = true := by
  have h := congrArg (fun m : ℕ => m.testBit (n - lo)) hc
  have he : lo + (n - lo) = n := by omega
  have hpow : (1 <<< length) = (2 : ℕ) ^ length := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, he, hpow,
    Nat.testBit_two_pow_sub_one, decide_eq_true hhi, Bool.and_true] using h

set_option maxRecDepth 4096 in
theorem coverage :
    ((representable (primePrefixes 264).1 >>> 5340) &&& ((1 <<< 2661) - 1)) =
      (1 <<< 2661) - 1 := by
  rfl

end A387790Finite

open A387790Finite in
theorem OMA.solution : OMA.R_oeis_a387790_R1.H1 := by
  intro n hlo hhi
  have hb := testBit_of_interval coverage hlo (by omega : n - 5340 < 2661)
  obtain ⟨i, hi, j, hj, k, hk, hn⟩ := representable_sound hb
  have hmem := (primePrefixes_spec 264).2.2
  obtain ⟨hi₀, hiS⟩ := hmem i hi
  obtain ⟨hj₀, hjS⟩ := hmem j hj
  obtain ⟨hk₀, hkS⟩ := hmem k hk
  exact ⟨i.1, j.1, k.1, hi₀, hj₀, hk₀, by simpa only [hiS, hjS, hkS] using hn⟩
