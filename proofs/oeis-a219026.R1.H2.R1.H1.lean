import OMAReductions.R_oeis_a219026_R1_H2_R1

-- Step oeis-a219026.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a219026.R1.H2.R1
-- Credit: @psufka
-- H1 := ∀ n : ℕ, 150 < n → Even n → n ≤ 1000 → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)
--
-- Method: a table with one witness for every n from 151 to 1000, and one Boolean check of
-- the whole table, evaluated by the kernel. Primality of n is tested by one gcd: n below
-- (B + 1) ^ 2 and coprime to F = lcm (1..B), for B in 48, 7 (tier_sound).

namespace OMAW

/-- `dvdAll F k`: every `m` with `1 ≤ m ≤ k` divides `F`. -/
def dvdAll (F : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (F % (k + 1) = 0) && dvdAll F k

theorem dvdAll_sound (F : ℕ) : ∀ k : ℕ, dvdAll F k = true →
    ∀ m : ℕ, 1 ≤ m → m ≤ k → m ∣ F := by
  intro k
  induction k with
  | zero =>
    intro _ m h1 h2
    omega
  | succ k ih =>
    intro h m h1 h2
    rw [dvdAll, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · subst heq
      exact Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 m h1 (by omega)

/-- One gcd test: `n` is below `(B + 1) ^ 2` and coprime to `F`. -/
def tier (B F n : ℕ) : Bool :=
  decide (n < (B + 1) * (B + 1)) && decide (Nat.gcd n F = 1)

/-- If every `m ≤ B` divides `F`, a number `n ≥ 2` passing `tier B F` has no divisor `m` with
`2 ≤ m` and `m * m ≤ n`, so it is prime. -/
theorem tier_sound (B F : ℕ) (hF : ∀ m : ℕ, 1 ≤ m → m ≤ B → m ∣ F) {n : ℕ} (h2 : 2 ≤ n)
    (h : tier B F n = true) : n.Prime := by
  simp only [tier, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlt, hg⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
  have hmB : m ≤ B := by
    by_contra hc
    have h1 : B + 1 ≤ m := by omega
    have h3 : (B + 1) * (B + 1) ≤ m * m := Nat.mul_le_mul h1 h1
    omega
  have h1 : m ∣ Nat.gcd n F := Nat.dvd_gcd hdvd (hF m (by omega) hmB)
  rw [hg] at h1
  have h4 : m = 1 := Nat.dvd_one.mp h1
  omega

/-- The least common multiple of `1, ..., 48`. -/
def F1 : ℕ :=
  442720643463713815200

theorem F1_dvd : ∀ m : ℕ, 1 ≤ m → m ≤ 48 → m ∣ F1 :=
  dvdAll_sound F1 48 (by decide +kernel)

/-- The least common multiple of `1, ..., 7`. -/
def F2 : ℕ :=
  420

theorem F2_dvd : ∀ m : ℕ, 1 ≤ m → m ≤ 7 → m ∣ F2 :=
  dvdAll_sound F2 7 (by decide +kernel)

/-- Boolean primality test: one of the gcd tests succeeds, or `n` is `2`, `3`, `5` or `7`. -/
def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (tier 48 F1 n || (tier 7 F2 n || (decide (n = 2) || (decide (n = 3) || (decide (n = 5) || decide (n = 7))))))

theorem isP_sound {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  rcases h with h | h | h | h | h | h
  · exact tier_sound 48 F1 F1_dvd h2 h
  · exact tier_sound 7 F2 F2_dvd h2 h
  · subst h
    norm_num
  · subst h
    norm_num
  · subst h
    norm_num
  · subst h
    norm_num

/-- The statement for one `n`. -/
def P (n : ℕ) : Prop :=
  ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

/-- Boolean check that `w` is a witness for `n`. -/
def chk (n w : ℕ) : Bool :=
  decide (w ≤ n) && isP w && isP (2 * n - w) && isP (2 * n + w - 2)

theorem chk_sound (n w : ℕ) (h : chk n w = true) : P n := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨w, h1, isP_sound h2, isP_sound h3, isP_sound h4⟩

-- Witnesses, in blocks of 250: entry number k of the whole table is the witness for n = 151 + k.
def ws0 : List ℕ :=
  [31, 11, 13, 31, 3, 43, 37, 3, 37, 13, 11, 31, 13, 11, 19, 19, 17, 19, 31, 29, 61, 7, 29, 37,
    19, 3, 7, 19, 11, 43, 13, 5, 19, 31, 11, 13, 7, 23, 67, 31, 3, 37, 13, 71, 31, 19, 5, 7, 61,
    3, 19, 7, 5, 61, 13, 11, 31, 7, 17, 31, 13, 41, 7, 7, 11, 13, 67, 5, 7, 19, 3, 61, 13, 17,
    19, 13, 5, 7, 151, 3, 19, 151, 3, 37, 31, 29, 7, 13, 11, 13, 19, 5, 7, 157, 3, 13, 7, 5, 7,
    43, 3, 61, 19, 17, 61, 13, 11, 7, 31, 29, 43, 151, 17, 37, 43, 11, 31, 13, 71, 19, 79, 101,
    43, 61, 29, 43, 67, 47, 37, 13, 41, 7, 43, 5, 79, 31, 5, 13, 31, 23, 13, 37, 17, 31, 13, 23,
    7, 19, 5, 43, 31, 5, 13, 7, 11, 43, 7, 3, 31, 13, 23, 31, 7, 107, 13, 13, 41, 19, 7, 23, 43,
    31, 3, 7, 43, 11, 7, 37, 5, 19, 31, 11, 13, 7, 23, 13, 61, 3, 211, 61, 29, 37, 43, 5, 13, 19,
    17, 79, 37, 41, 19, 31, 5, 67, 19, 29, 31, 43, 17, 43, 13, 5, 73, 97, 11, 13, 7, 17, 37, 13,
    3, 67, 7, 5, 73, 19, 71, 73, 31, 3, 61, 7, 5, 7, 19, 3, 157, 37, 101, 19, 31, 41, 13, 37, 71,
    19, 37, 113, 151, 13]

def ws1 : List ℕ :=
  [29, 7, 19, 47, 13, 43, 17, 7, 7, 11, 61, 37, 3, 31, 79, 23, 7, 103, 17, 19, 13, 17, 19, 37,
    11, 13, 31, 3, 31, 109, 3, 67, 13, 11, 13, 13, 11, 13, 277, 3, 61, 127, 3, 61, 31, 29, 37,
    13, 11, 13, 19, 17, 43, 31, 3, 31, 7, 5, 31, 151, 101, 61, 43, 41, 19, 79, 5, 7, 31, 3, 13,
    67, 89, 7, 43, 41, 67, 37, 11, 13, 79, 101, 13, 31, 3, 43, 37, 23, 7, 13, 11, 31, 67, 5, 43,
    73, 17, 19, 241, 23, 19, 7, 29, 97, 13, 3, 37, 7, 5, 43, 13, 11, 7, 7, 11, 19, 37, 5, 61, 31,
    11, 61, 7, 17, 103, 13, 41, 7, 7, 11, 31, 31, 5, 37, 19, 23, 211, 13, 17, 19, 13, 71, 67, 37,
    3, 61, 31, 3, 7, 31, 53, 7, 13, 11, 79, 19, 5, 67, 97, 11, 31, 7, 29, 37, 43, 23, 31, 19,
    167, 43, 13, 257, 37, 151, 53, 43, 61, 47, 7, 43, 11, 61, 37, 5, 19, 43, 227, 13, 61, 71, 79,
    31, 137, 7, 61, 11, 31, 43, 5, 19, 31, 11, 13, 7, 23, 19, 277, 3, 67, 19, 29, 7, 13, 5, 79,
    19, 5, 43, 67, 11, 19, 7, 53, 31, 79, 29, 31, 43, 41, 31, 31, 41, 37, 31, 11, 13, 151, 17,
    97, 43, 3, 7, 7, 5, 13, 13, 5, 7, 7, 3]

def ws2 : List ℕ :=
  [19, 151, 3, 127, 13, 11, 7, 13, 11, 43, 109, 5, 37, 97, 53, 31, 97, 47, 31, 43, 41, 67, 109,
    197, 61, 31, 47, 73, 67, 41, 73, 37, 59, 7, 79, 11, 67, 73, 5, 61, 79, 17, 67, 61, 71, 19,
    67, 29, 31, 73, 29, 31, 79, 41, 43, 13, 41, 97, 37, 11, 13, 127, 3, 61, 31, 3, 7, 13, 11, 13,
    13, 5, 7, 151, 3, 43, 7, 5, 31, 13, 11, 31, 7, 17, 19, 13, 107, 37, 7, 53, 31, 61, 3, 7, 43,
    3, 7, 37, 47, 13, 31, 197, 7, 37, 23, 13, 31, 17, 7, 31, 11, 31, 43, 5, 31, 79, 11, 37, 7,
    29, 19, 241, 23, 37, 19, 3, 31, 13, 71, 61, 19, 5, 7, 97, 3, 13, 7, 5, 7, 31, 3, 31, 37, 107,
    19, 103, 71, 13, 31, 3, 19, 7, 5, 7, 13, 3, 7, 7, 5, 19, 43, 5, 13, 31, 29, 79, 37, 23, 31,
    19, 23, 271, 19, 11, 139, 43, 17, 43, 37, 41, 61, 7, 3, 31, 73, 53, 37, 19, 71, 43, 13, 17,
    103, 61, 53, 181, 31, 3, 127, 43, 83, 7, 37, 41, 13, 13, 47, 7, 61, 23, 13, 31, 17, 7, 31,
    11, 181, 13, 5, 73, 19, 11, 79, 7, 29, 139, 7, 23, 151, 19, 29, 127, 13, 101, 103, 13, 107,
    139, 157, 83, 199, 7, 3, 277, 13, 71, 97, 7, 191, 13]

def ws3 : List ℕ :=
  [61, 71, 19, 61, 23, 79, 61, 179, 7, 43, 11, 127, 37, 5, 19, 31, 47, 13, 37, 29, 31, 151, 23,
    61, 19, 29, 421, 79, 11, 13, 73, 17, 43, 7, 3, 61, 7, 3, 31, 139, 71, 7, 103, 101, 13, 61,
    107, 7, 37, 53, 13, 31, 29, 7, 43, 23, 37, 37, 17, 13, 163, 11, 79, 61, 23, 19, 61, 59, 37,
    61, 11, 31, 67, 41, 79, 79, 41, 43, 97, 29, 13, 31, 53, 37, 19, 23, 67, 43, 107, 103, 31, 5,
    13, 127, 11, 13, 7, 3, 67, 13]

/-- The whole table. -/
def ws : List ℕ :=
  ws0 ++ (ws1 ++ (ws2 ++ ws3))

/-- The entries of the list pass the check for `b`, `b + 1`, ... in order. -/
def allOk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, w :: l => chk n w && allOk (n + 1) l

theorem allOk_sound : ∀ (L : List ℕ) (b : ℕ), allOk b L = true →
    ∀ n : ℕ, b ≤ n → n < b + L.length → P n := by
  intro L
  induction L with
  | nil =>
    intro b _ n h1 h2
    simp at h2
    omega
  | cons w l ih =>
    intro b h n h1 h2
    rw [allOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · subst heq
      exact chk_sound _ _ h.1
    · refine ih (b + 1) h.2 n hlt ?_
      rw [List.length_cons] at h2
      omega

theorem ws_len : ws.length = 850 := by decide +kernel

theorem ok : allOk 151 ws = true := by decide +kernel

theorem allOk_top : ∀ n : ℕ, n ≤ 1000 → 151 ≤ n → P n := by
  intro n h1 h2
  exact allOk_sound ws 151 ok n h2 (by rw [ws_len]; omega)

end OMAW

theorem OMA.solution : OMA.R_oeis_a219026_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a219026_R1_H2_R1.H1
  intro n h1 _ h2
  exact OMAW.allOk_top n h2 (by omega)
