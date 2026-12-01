import OMAReductions.R_oeis_a240568_R1

-- Step oeis-a240568.R1.H3: Mandl's inequality for 8 < n < 90000.
-- Credit: @GoodBadBitcoin
-- A sieve is built as one natural number `comp` whose bit `i` is set exactly when `i` is not prime
-- (`comp_prime`): the multiples `2 d, 3 d, ...` of 2 and of every odd `3 ≤ d ≤ 1085` are marked with a few big-number
-- operations. A streaming pass (`run`) then walks through the bits, keeping the number `c` of primes met
-- and their sum `S`, and checks `2 (S + p) < (c + 1) p` at each prime `p` once `c + 1 > 8`. The pass is
-- cut into pieces that the kernel evaluates one after the other.

namespace OMA.Mandl

open OMA.S_oeis_a240568

/-! ### The sieve -/

/-- `mk d e` has exactly the bits `d * j`, `j < 2 ^ e`. -/
def mk (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => mk d e ||| (mk d e <<< (d * 2 ^ e))

theorem mk_bit (d : ℕ) (hd : 0 < d) :
    ∀ e i : ℕ, (mk d e).testBit i = decide (d ∣ i ∧ i < d * 2 ^ e) := by
  intro e
  induction e with
  | zero =>
    intro i
    rw [mk, Bool.eq_iff_iff, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, by simpa using hd⟩
    · rintro ⟨h1, h2⟩
      exact Nat.eq_zero_of_dvd_of_lt h1 (by simpa using h2)
  | succ e ih =>
    intro i
    rw [mk, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have e2 : d * 2 ^ (e + 1) = d * 2 ^ e + d * 2 ^ e := by ring
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have := (Nat.dvd_add_right (Dvd.intro (2 ^ e) rfl : d ∣ d * 2 ^ e)).2 h1
        rwa [Nat.add_sub_cancel' h0] at this
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge i (d * 2 ^ e) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, Nat.dvd_sub h1 (Dvd.intro (2 ^ e) rfl), by omega⟩

theorem term_bit (M d i : ℕ) (hd : 0 < d) (hi : i < M) :
    ((mk d (Nat.log2 (M / d) + 1) <<< (2 * d)).testBit i = true ↔ (d ∣ i ∧ 2 * d ≤ i)) := by
  rw [Nat.testBit_shiftLeft, mk_bit _ hd]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hbig : i < d * 2 ^ (Nat.log2 (M / d) + 1) := by
    have h1 : M / d < 2 ^ (Nat.log2 (M / d) + 1) := Nat.lt_log2_self
    have h2 : M < d * (M / d + 1) := Nat.lt_mul_div_succ M hd
    have h3 : d * (M / d + 1) ≤ d * 2 ^ (Nat.log2 (M / d) + 1) := Nat.mul_le_mul_left _ h1
    omega
  constructor
  · rintro ⟨h0, h1, _⟩
    refine ⟨?_, h0⟩
    have := (Nat.dvd_add_right (Dvd.intro 2 (by ring) : d ∣ 2 * d)).2 h1
    rwa [Nat.add_sub_cancel' h0] at this
  · rintro ⟨h3, h4⟩
    exact ⟨h4, Nat.dvd_sub h3 (Dvd.intro 2 (by ring)), by omega⟩

theorem three_bit (i : ℕ) : ((3 : ℕ).testBit i = true ↔ i < 2) := by
  constructor
  · intro h
    by_contra hc
    have h4 : 3 < 2 ^ i := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ i))
    rw [Nat.testBit_eq_false_of_lt h4] at h
    cases h
  · intro h
    interval_cases i <;> decide

/-- The bits 0 and 1, the multiples `4, 6, …` of 2 and the multiples `2 d, 3 d, …` of the odd numbers
`d = 3, 5, …, 2 D + 1`. -/
def comp (M : ℕ) : ℕ → ℕ
  | 0 => 3 ||| (mk 2 (Nat.log2 (M / 2) + 1) <<< (2 * 2))
  | D + 1 => comp M D ||| (mk (2 * D + 3) (Nat.log2 (M / (2 * D + 3)) + 1) <<< (2 * (2 * D + 3)))

theorem comp_bit (M : ℕ) : ∀ D i : ℕ, i < M →
    ((comp M D).testBit i = true ↔
      (i < 2 ∨ (2 ∣ i ∧ 4 ≤ i) ∨ ∃ t, t < D ∧ (2 * t + 3) ∣ i ∧ 2 * (2 * t + 3) ≤ i)) := by
  intro D
  induction D with
  | zero =>
    intro i hi
    rw [comp, Nat.testBit_or, Bool.or_eq_true, three_bit, term_bit M 2 i (by norm_num) hi]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨t, ht, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, by omega⟩
      · omega
  | succ D ih =>
    intro i hi
    rw [comp, Nat.testBit_or, Bool.or_eq_true, ih i hi, term_bit M (2 * D + 3) i (by omega) hi]
    constructor
    · rintro ((h | h | ⟨t, ht, h3, h4⟩) | ⟨h3, h4⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨t, by omega, h3, h4⟩)
      · exact Or.inr (Or.inr ⟨D, by omega, h3, h4⟩)
    · rintro (h | h | ⟨t, ht, h3, h4⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · rcases Nat.lt_or_ge t D with hd | hd
        · exact Or.inl (Or.inr (Or.inr ⟨t, hd, h3, h4⟩))
        · obtain rfl : t = D := by omega
          exact Or.inr ⟨h3, h4⟩

theorem comp_prime (M i : ℕ) (hM : M ≤ 1087 * 1087) (hi : i < M) :
    (comp M 542).testBit i = false ↔ i.Prime := by
  rw [← Bool.not_eq_true, comp_bit M 542 i hi]
  constructor
  · intro h
    refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun m hm hle hdvd => ?_⟩
    have h4 : m * m ≤ i := (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le i)
    have hm' : m < 1087 := by
      by_contra hc
      have : 1087 * 1087 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    by_cases h2 : 2 ∣ i
    · exact h (Or.inr (Or.inl ⟨h2, by nlinarith⟩))
    · have hodd : m % 2 = 1 := by
        by_contra hc
        exact h2 (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hdvd)
      have e : 2 * ((m - 3) / 2) + 3 = m := by omega
      refine h (Or.inr (Or.inr ⟨(m - 3) / 2, by omega, ?_, ?_⟩))
      · rw [e]
        exact hdvd
      · rw [e]
        nlinarith
  · rintro hp (h | ⟨h1, h2⟩ | ⟨t, ht, h3, h4⟩)
    · exact absurd hp.two_le (by omega)
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h1
      omega
    · rcases (Nat.dvd_prime hp).1 h3 with h | h <;> omega

/-! ### Counting and summing primes -/

theorem sum_nth (N : ℕ) : ∑ k ∈ Finset.range (Nat.count Nat.Prime N), Nat.nth Nat.Prime k =
    ∑ q ∈ (Finset.range N).filter Nat.Prime, q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, Finset.range_add_one, Finset.filter_insert]
    by_cases hp : N.Prime
    · rw [if_pos hp, if_pos hp, Finset.sum_range_succ, ih,
        Finset.sum_insert (by simp), Nat.nth_count hp, add_comm]
    · rw [if_neg hp, if_neg hp, Nat.add_zero, ih]

theorem sum_prime (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (prime k : ℤ) =
    ((∑ k ∈ Finset.range n, Nat.nth Nat.Prime k : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    simp [prime]

/-- State of the pass before the integer `i`: `c` primes below `i`, of sum `S`, and Mandl's inequality
for every index in `(8, c]`. -/
def Inv (i c S : ℕ) : Prop :=
  c = Nat.count Nat.Prime i ∧ S = ∑ q ∈ (Finset.range i).filter Nat.Prime, q ∧
    ∀ n : ℕ, 8 < n → n ≤ c → 0 < a n

theorem inv_zero : Inv 0 0 0 := ⟨by simp, by simp, fun n h8 hn => by omega⟩

theorem inv_composite {i c S : ℕ} (h : Inv i c S) (hp : ¬ i.Prime) : Inv (i + 1) c S := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, h3⟩
  · rw [Nat.count_succ, if_neg hp, Nat.add_zero, h1]
  · rw [Finset.range_add_one, Finset.filter_insert, if_neg hp, h2]

theorem inv_prime {i c S : ℕ} (h : Inv i c S) (hp : i.Prime)
    (hc : c + 1 ≤ 8 ∨ 2 * (S + i) < (c + 1) * i) : Inv (i + 1) (c + 1) (S + i) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : S + i = ∑ q ∈ (Finset.range (i + 1)).filter Nat.Prime, q := by
    rw [Finset.range_add_one, Finset.filter_insert, if_pos hp, Finset.sum_insert (by simp), h2, add_comm]
  have hcount : c + 1 = Nat.count Nat.Prime (i + 1) := by
    rw [Nat.count_succ, if_pos hp, h1]
  refine ⟨hcount, hs, fun n h8 hn => ?_⟩
  rcases Nat.lt_or_ge n (c + 1) with hlt | hge
  · exact h3 n h8 (by omega)
  · obtain rfl : n = c + 1 := by omega
    have hpn : prime (c + 1) = i := by
      unfold prime
      rw [Nat.add_sub_cancel, h1]
      exact Nat.nth_count hp
    have hsum : ∑ k ∈ Finset.range (c + 1), Nat.nth Nat.Prime k = S + i := by
      rw [hcount, sum_nth, ← hs]
    unfold a
    rw [hpn, sum_prime, hsum]
    rcases hc with hc | hc
    · omega
    · push_cast
      have : ((2 * (S + i) : ℕ) : ℤ) < (((c + 1) * i : ℕ) : ℤ) := by exact_mod_cast hc
      push_cast at this
      linarith

/-! ### The streaming pass -/

/-- `run L r B c S`: the bits of `r` describe the integers `B - L, …, B - 1` (bit set: not prime). -/
def run : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, c, S => some (c, S)
  | L + 1, r, B, c, S =>
    if r % 2 = 1 then run L (r / 2) B c S
    else if Nat.ble (c + 1) 8 || Nat.blt (2 * (S + (B - (L + 1)))) ((c + 1) * (B - (L + 1))) then
      run L (r / 2) B (c + 1) (S + (B - (L + 1)))
    else none

theorem run_sound (M C : ℕ) (hC : ∀ i, i < M → (C.testBit i = false ↔ i.Prime)) :
    ∀ (L r B c S c' S' : ℕ), B ≤ M → L ≤ B → r = C / 2 ^ (B - L) % 2 ^ L → Inv (B - L) c S →
      run L r B c S = some (c', S') → Inv B c' S' := by
  intro L
  induction L with
  | zero =>
    intro r B c S c' S' _ _ _ hinv h
    rw [run, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    simpa using hinv
  | succ L ih =>
    intro r B c S c' S' hB hL hr hinv h
    have hi : B - (L + 1) < M := by omega
    have e1 : B - L = B - (L + 1) + 1 := by omega
    have hbit : r % 2 = C / 2 ^ (B - (L + 1)) % 2 := by
      rw [hr, pow_succ, Nat.mod_mul_left_mod]
    have hr' : r / 2 = C / 2 ^ (B - L) % 2 ^ L := by
      rw [hr, e1, pow_succ, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ L) 2,
        Nat.mod_mul_right_div_self]
    have htb : C.testBit (B - (L + 1)) = decide (C / 2 ^ (B - (L + 1)) % 2 = 1) :=
      Nat.testBit_eq_decide_div_mod_eq
    rw [run] at h
    by_cases hb : r % 2 = 1
    · rw [if_pos hb] at h
      have hnp : ¬ (B - (L + 1)).Prime := fun hp => by
        have := (hC _ hi).2 hp
        rw [htb, decide_eq_false_iff_not, ← hbit] at this
        exact this hb
      exact ih _ B c S c' S' hB (by omega) hr' (e1 ▸ inv_composite hinv hnp) h
    · rw [if_neg hb] at h
      have hp : (B - (L + 1)).Prime := (hC _ hi).1 (by
        rw [htb, decide_eq_false_iff_not, ← hbit]
        exact hb)
      by_cases hk : (Nat.ble (c + 1) 8 || Nat.blt (2 * (S + (B - (L + 1)))) ((c + 1) * (B - (L + 1)))) = true
      · rw [if_pos hk] at h
        rw [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hk
        exact ih _ B _ _ c' S' hB (by omega) hr' (e1 ▸ inv_prime hinv hp hk) h
      · rw [if_neg hk] at h
        cases h

theorem run_sound' (M C : ℕ) (hC : ∀ i, i < M → (C.testBit i = false ↔ i.Prime))
    (A L B c S c' S' : ℕ) (hB : B ≤ M) (hA : A + L = B) (hinv : Inv A c S)
    (h : run L (C / 2 ^ A % 2 ^ L) B c S = some (c', S')) : Inv B c' S' := by
  have e : B - L = A := by omega
  exact run_sound M C hC L _ B c S c' S' hB (by omega) (by rw [e]) (e ▸ hinv) h

/-- `force n k = k n`; matching on `n` makes the kernel evaluate it to a numeral once, instead of
carrying a long chain of pending additions. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) n

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

/-- `k` consecutive pieces of length `Lc` starting at `A`, read off the same sieve `C`. -/
def runs (C Lc : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, c, S => some (c, S)
  | k + 1, A, c, S =>
    match run Lc (C / 2 ^ A % 2 ^ Lc) (A + Lc) c S with
    | none => none
    | some p => force (A + Lc) fun A' => force p.1 fun c' => force p.2 fun S' => runs C Lc k A' c' S'

theorem runs_sound (M C : ℕ) (hC : ∀ i, i < M → (C.testBit i = false ↔ i.Prime)) (Lc : ℕ) :
    ∀ (k A c S c' S' : ℕ), A + k * Lc ≤ M → Inv A c S → runs C Lc k A c S = some (c', S') →
      Inv (A + k * Lc) c' S' := by
  intro k
  induction k with
  | zero =>
    intro A c S c' S' _ hinv h
    rw [runs, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    simpa using hinv
  | succ k ih =>
    intro A c S c' S' hM hinv h
    have e : A + (k + 1) * Lc = A + Lc + k * Lc := by ring
    rw [runs] at h
    cases hr : run Lc (C / 2 ^ A % 2 ^ Lc) (A + Lc) c S with
    | none => simp [hr] at h
    | some p =>
      simp only [hr, force_eq] at h
      have h1 : Inv (A + Lc) p.1 p.2 :=
        run_sound' M C hC A Lc (A + Lc) c S p.1 p.2 (by omega) rfl hinv hr
      rw [e]
      exact ih (A + Lc) p.1 p.2 c' S' (by omega) h1 h

/-! ### The pieces -/

theorem sieve (i : ℕ) (hi : i < 1179648) : ((comp 1179648 542).testBit i = false ↔ i.Prime) :=
  comp_prime 1179648 i (by norm_num) hi

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r0 : runs (comp 1179648 542) 16384 3 0 0 0 = some (5051, 116948332) := by
  decide +kernel
theorem i0 : Inv 49152 5051 116948332 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 0 0 0 _ _ (by norm_num) inv_zero r0
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r1 : runs (comp 1179648 542) 16384 3 49152 5051 116948332 = some (9439, 439228252) := by
  decide +kernel
theorem i1 : Inv 98304 9439 439228252 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 49152 5051 116948332 _ _ (by norm_num) i0 r1
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r2 : runs (comp 1179648 542) 16384 3 98304 9439 439228252 = some (13631, 953736476) := by
  decide +kernel
theorem i2 : Inv 147456 13631 953736476 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 98304 9439 439228252 _ _ (by norm_num) i1 r2
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r3 : runs (comp 1179648 542) 16384 3 147456 13631 953736476 = some (17704, 1654079145) := by
  decide +kernel
theorem i3 : Inv 196608 17704 1654079145 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 147456 13631 953736476 _ _ (by norm_num) i2 r3
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r4 : runs (comp 1179648 542) 16384 3 196608 17704 1654079145 = some (21695, 2536513212) := by
  decide +kernel
theorem i4 : Inv 245760 21695 2536513212 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 196608 17704 1654079145 _ _ (by norm_num) i3 r4
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r5 : runs (comp 1179648 542) 16384 3 245760 21695 2536513212 = some (25607, 3593504696) := by
  decide +kernel
theorem i5 : Inv 294912 25607 3593504696 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 245760 21695 2536513212 _ _ (by norm_num) i4 r5
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r6 : runs (comp 1179648 542) 16384 3 294912 25607 3593504696 = some (29504, 4838361777) := by
  decide +kernel
theorem i6 : Inv 344064 29504 4838361777 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 294912 25607 3593504696 _ _ (by norm_num) i5 r6
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r7 : runs (comp 1179648 542) 16384 3 344064 29504 4838361777 = some (33335, 6250672262) := by
  decide +kernel
theorem i7 : Inv 393216 33335 6250672262 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 344064 29504 4838361777 _ _ (by norm_num) i6 r7
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r8 : runs (comp 1179648 542) 16384 3 393216 33335 6250672262 = some (37126, 7834993365) := by
  decide +kernel
theorem i8 : Inv 442368 37126 7834993365 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 393216 33335 6250672262 _ _ (by norm_num) i7 r8
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r9 : runs (comp 1179648 542) 16384 3 442368 37126 7834993365 = some (40883, 9589496464) := by
  decide +kernel
theorem i9 : Inv 491520 40883 9589496464 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 442368 37126 7834993365 _ _ (by norm_num) i8 r9
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r10 : runs (comp 1179648 542) 16384 3 491520 40883 9589496464 = some (44622, 11518826267) := by
  decide +kernel
theorem i10 : Inv 540672 44622 11518826267 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 491520 40883 9589496464 _ _ (by norm_num) i9 r10
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r11 : runs (comp 1179648 542) 16384 3 540672 44622 11518826267 = some (48340, 13620862593) := by
  decide +kernel
theorem i11 : Inv 589824 48340 13620862593 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 540672 44622 11518826267 _ _ (by norm_num) i10 r11
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r12 : runs (comp 1179648 542) 16384 3 589824 48340 13620862593 = some (51999, 15868385972) := by
  decide +kernel
theorem i12 : Inv 638976 51999 15868385972 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 589824 48340 13620862593 _ _ (by norm_num) i11 r12
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r13 : runs (comp 1179648 542) 16384 3 638976 51999 15868385972 = some (55672, 18305789307) := by
  decide +kernel
theorem i13 : Inv 688128 55672 18305789307 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 638976 51999 15868385972 _ _ (by norm_num) i12 r13
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r14 : runs (comp 1179648 542) 16384 3 688128 55672 18305789307 = some (59323, 20907865924) := by
  decide +kernel
theorem i14 : Inv 737280 59323 20907865924 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 688128 55672 18305789307 _ _ (by norm_num) i13 r14
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r15 : runs (comp 1179648 542) 16384 3 737280 59323 20907865924 = some (62946, 23668497217) := by
  decide +kernel
theorem i15 : Inv 786432 62946 23668497217 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 737280 59323 20907865924 _ _ (by norm_num) i14 r15
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r16 : runs (comp 1179648 542) 16384 3 786432 62946 23668497217 = some (66570, 26607419289) := by
  decide +kernel
theorem i16 : Inv 835584 66570 26607419289 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 786432 62946 23668497217 _ _ (by norm_num) i15 r16
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r17 : runs (comp 1179648 542) 16384 3 835584 66570 26607419289 = some (70169, 29703355704) := by
  decide +kernel
theorem i17 : Inv 884736 70169 29703355704 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 835584 66570 26607419289 _ _ (by norm_num) i16 r17
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r18 : runs (comp 1179648 542) 16384 3 884736 70169 29703355704 = some (73747, 32956788602) := by
  decide +kernel
theorem i18 : Inv 933888 73747 32956788602 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 884736 70169 29703355704 _ _ (by norm_num) i17 r18
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r19 : runs (comp 1179648 542) 16384 3 933888 73747 32956788602 = some (77279, 36341734014) := by
  decide +kernel
theorem i19 : Inv 983040 77279 36341734014 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 933888 73747 32956788602 _ _ (by norm_num) i18 r19
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r20 : runs (comp 1179648 542) 16384 3 983040 77279 36341734014 = some (80844, 39933653363) := by
  decide +kernel
theorem i20 : Inv 1032192 80844 39933653363 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 983040 77279 36341734014 _ _ (by norm_num) i19 r20
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r21 : runs (comp 1179648 542) 16384 3 1032192 80844 39933653363 = some (84379, 43669611404) := by
  decide +kernel
theorem i21 : Inv 1081344 84379 43669611404 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 1032192 80844 39933653363 _ _ (by norm_num) i20 r21
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r22 : runs (comp 1179648 542) 16384 3 1081344 84379 43669611404 = some (87917, 47582358164) := by
  decide +kernel
theorem i22 : Inv 1130496 87917 47582358164 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 1081344 84379 43669611404 _ _ (by norm_num) i21 r22
  norm_num at h
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r23 : runs (comp 1179648 542) 16384 3 1130496 87917 47582358164 = some (91465, 51680921434) := by
  decide +kernel
theorem i23 : Inv 1179648 91465 51680921434 := by
  have h := runs_sound 1179648 (comp 1179648 542) sieve 16384 3 1130496 87917 47582358164 _ _ (by norm_num) i22 r23
  norm_num at h
  exact h

end OMA.Mandl

theorem OMA.solution : OMA.R_oeis_a240568_R1.H3 :=
  fun n h8 hlt => OMA.Mandl.i23.2.2 n h8 (by omega)
