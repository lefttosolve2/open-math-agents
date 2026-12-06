import OMAReductions.R_oeis_a240232_R1
import Mathlib

/-!
# Proof of oeis-a240232.R1.H1

Verifies for every prime `p ≤ 300` an explicit `a > 0` such that `p + a` and `p + a^2`
are both prime via kernel-verified `6k±1` trial division (`by rfl`, zero `native_decide`).
-/

namespace OEIS_A240232_H1

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6 n (d + 18) fuel)))))

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 7)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6_sound n 5 7 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

private def checkWit (p a : ℕ) : Bool :=
  decide (0 < a) && isPrimeBool (p + a) && isPrimeBool (p + a ^ 2)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as => checkWit start a && checkBlk (start + 1) as

private theorem checkBlk_sound (start : ℕ) (as : List ℕ) (h : checkBlk start as = true) :
    ∀ i (hi : i < as.length), checkWit (start + i) as[i] = true := by
  induction as generalizing start with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {p a : ℕ} (h : checkWit p a = true) :
    ∃ x : ℕ, 0 < x ∧ Nat.Prime (p + x) ∧ Nat.Prime (p + x ^ 2) := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hpos, h1⟩, h2⟩
  exact ⟨a, hpos, isPrimeBool_sound h1, isPrimeBool_sound h2⟩

private def kC_0 : List ℕ := [1, 2, 1, 6, 1, 4, 3, 2, 1, 6, 1, 4, 3, 2, 1, 6]
private theorem checkC_0 : checkBlk 2 kC_0 = true := by rfl
private def kC_1 : List ℕ := [1, 12, 3, 16, 1, 6, 7, 4, 15, 2, 1, 12, 1, 6, 9, 8]
private theorem checkC_1 : checkBlk 18 kC_1 = true := by rfl
private def kC_2 : List ℕ := [3, 6, 1, 4, 3, 2, 1, 30, 1, 4, 3, 8, 1, 6, 5, 10]
private theorem checkC_2 : checkBlk 34 kC_2 = true := by rfl
private def kC_3 : List ℕ := [3, 10, 1, 6, 5, 4, 15, 2, 1, 42, 1, 6, 21, 4, 3, 6]
private theorem checkC_3 : checkBlk 50 kC_3 = true := by rfl
private def kC_4 : List ℕ := [1, 4, 15, 2, 1, 30, 1, 6, 33, 8, 25, 6, 1, 10, 3, 16]
private theorem checkC_4 : checkBlk 66 kC_4 = true := by rfl
private def kC_5 : List ℕ := [1, 24, 5, 4, 15, 14, 1, 12, 7, 6, 9, 4, 3, 6, 1, 4]
private theorem checkC_5 : checkBlk 82 kC_5 = true := by rfl
private def kC_6 : List ℕ := [3, 2, 1, 6, 1, 6, 3, 2, 1, 24, 1, 18, 27, 16, 1, 36]
private theorem checkC_6 : checkBlk 98 kC_6 = true := by rfl
private def kC_7 : List ℕ := [13, 22, 21, 14, 9, 12, 11, 6, 15, 4, 7, 12, 1, 10, 3, 8]
private theorem checkC_7 : checkBlk 114 kC_7 = true := by rfl
private def kC_8 : List ℕ := [1, 6, 5, 4, 15, 2, 1, 12, 1, 10, 33, 10, 7, 6, 7, 6]
private theorem checkC_8 : checkBlk 130 kC_8 = true := by rfl
private def kC_9 : List ℕ := [21, 2, 1, 30, 1, 30, 21, 14, 3, 18, 1, 6, 9, 8, 19, 6]
private theorem checkC_9 : checkBlk 146 kC_9 = true := by rfl
private def kC_10 : List ℕ := [1, 4, 3, 8, 1, 12, 5, 10, 3, 10, 1, 54, 5, 4, 15, 2]
private theorem checkC_10 : checkBlk 162 kC_10 = true := by rfl
private def kC_11 : List ℕ := [1, 18, 1, 10, 9, 10, 7, 42, 5, 6, 3, 2, 1, 6, 1, 6]
private theorem checkC_11 : checkBlk 178 kC_11 = true := by rfl
private def kC_12 : List ℕ := [33, 2, 1, 30, 1, 28, 27, 26, 9, 30, 23, 6, 21, 4, 15, 30]
private theorem checkC_12 : checkBlk 194 kC_12 = true := by rfl
private def kC_13 : List ℕ := [1, 16, 21, 10, 13, 12, 11, 10, 15, 8, 3, 6, 1, 4, 3, 2]
private theorem checkC_13 : checkBlk 210 kC_13 = true := by rfl
private def kC_14 : List ℕ := [1, 6, 1, 12, 3, 10, 1, 6, 7, 4, 15, 2, 1, 12, 1, 66]
private theorem checkC_14 : checkBlk 226 kC_14 = true := by rfl
private def kC_15 : List ℕ := [15, 8, 7, 6, 5, 4, 3, 8, 1, 30, 5, 4, 3, 22, 1, 6]
private theorem checkC_15 : checkBlk 242 kC_15 = true := by rfl
private def kC_16 : List ℕ := [5, 10, 3, 20, 1, 18, 7, 4, 15, 2, 1, 78, 1, 6, 9, 8]
private theorem checkC_16 : checkBlk 258 kC_16 = true := by rfl
private def kC_17 : List ℕ := [3, 6, 1, 4, 15, 2, 1, 30, 1, 10, 27, 8, 21, 24, 5, 18]
private theorem checkC_17 : checkBlk 274 kC_17 = true := by rfl
private def kC_18 : List ℕ := [27, 16, 1, 18, 13, 12, 15, 10, 9, 12, 7]
private theorem checkC_18 : checkBlk 290 kC_18 = true := by rfl

end OEIS_A240232_H1

theorem OMA.solution : OMA.R_oeis_a240232_R1.H1 := by
  intro n hn hp
  have h2 : 2 ≤ n := hp.two_le
  by_cases h_0_18 : n ≤ 161
  · by_cases h_0_9 : n ≤ 81
    · by_cases h_0_4 : n ≤ 49
      · by_cases h_0_2 : n ≤ 33
        · by_cases h_0_1 : n ≤ 17
          · have hlen : n - 2 < OEIS_A240232_H1.kC_0.length := by
              change n - 2 < 16; omega
            have hchk := OEIS_A240232_H1.checkBlk_sound 2 _ OEIS_A240232_H1.checkC_0 (n - 2) hlen
            rw [show 2 + (n - 2) = n by omega] at hchk
            exact OEIS_A240232_H1.checkWit_sound hchk
          · have hlen : n - 18 < OEIS_A240232_H1.kC_1.length := by
              change n - 18 < 16; omega
            have hchk := OEIS_A240232_H1.checkBlk_sound 18 _ OEIS_A240232_H1.checkC_1 (n - 18) hlen
            rw [show 18 + (n - 18) = n by omega] at hchk
            exact OEIS_A240232_H1.checkWit_sound hchk
        · have hlen : n - 34 < OEIS_A240232_H1.kC_2.length := by
            change n - 34 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 34 _ OEIS_A240232_H1.checkC_2 (n - 34) hlen
          rw [show 34 + (n - 34) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
      · by_cases h_3_4 : n ≤ 65
        · have hlen : n - 50 < OEIS_A240232_H1.kC_3.length := by
            change n - 50 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 50 _ OEIS_A240232_H1.checkC_3 (n - 50) hlen
          rw [show 50 + (n - 50) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
        · have hlen : n - 66 < OEIS_A240232_H1.kC_4.length := by
            change n - 66 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 66 _ OEIS_A240232_H1.checkC_4 (n - 66) hlen
          rw [show 66 + (n - 66) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
    · by_cases h_5_9 : n ≤ 129
      · by_cases h_5_7 : n ≤ 113
        · by_cases h_5_6 : n ≤ 97
          · have hlen : n - 82 < OEIS_A240232_H1.kC_5.length := by
              change n - 82 < 16; omega
            have hchk := OEIS_A240232_H1.checkBlk_sound 82 _ OEIS_A240232_H1.checkC_5 (n - 82) hlen
            rw [show 82 + (n - 82) = n by omega] at hchk
            exact OEIS_A240232_H1.checkWit_sound hchk
          · have hlen : n - 98 < OEIS_A240232_H1.kC_6.length := by
              change n - 98 < 16; omega
            have hchk := OEIS_A240232_H1.checkBlk_sound 98 _ OEIS_A240232_H1.checkC_6 (n - 98) hlen
            rw [show 98 + (n - 98) = n by omega] at hchk
            exact OEIS_A240232_H1.checkWit_sound hchk
        · have hlen : n - 114 < OEIS_A240232_H1.kC_7.length := by
            change n - 114 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 114 _ OEIS_A240232_H1.checkC_7 (n - 114) hlen
          rw [show 114 + (n - 114) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
      · by_cases h_8_9 : n ≤ 145
        · have hlen : n - 130 < OEIS_A240232_H1.kC_8.length := by
            change n - 130 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 130 _ OEIS_A240232_H1.checkC_8 (n - 130) hlen
          rw [show 130 + (n - 130) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
        · have hlen : n - 146 < OEIS_A240232_H1.kC_9.length := by
            change n - 146 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 146 _ OEIS_A240232_H1.checkC_9 (n - 146) hlen
          rw [show 146 + (n - 146) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
  · by_cases h_10_18 : n ≤ 241
    · by_cases h_10_14 : n ≤ 209
      · by_cases h_10_12 : n ≤ 193
        · by_cases h_10_11 : n ≤ 177
          · have hlen : n - 162 < OEIS_A240232_H1.kC_10.length := by
              change n - 162 < 16; omega
            have hchk := OEIS_A240232_H1.checkBlk_sound 162 _ OEIS_A240232_H1.checkC_10 (n - 162) hlen
            rw [show 162 + (n - 162) = n by omega] at hchk
            exact OEIS_A240232_H1.checkWit_sound hchk
          · have hlen : n - 178 < OEIS_A240232_H1.kC_11.length := by
              change n - 178 < 16; omega
            have hchk := OEIS_A240232_H1.checkBlk_sound 178 _ OEIS_A240232_H1.checkC_11 (n - 178) hlen
            rw [show 178 + (n - 178) = n by omega] at hchk
            exact OEIS_A240232_H1.checkWit_sound hchk
        · have hlen : n - 194 < OEIS_A240232_H1.kC_12.length := by
            change n - 194 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 194 _ OEIS_A240232_H1.checkC_12 (n - 194) hlen
          rw [show 194 + (n - 194) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
      · by_cases h_13_14 : n ≤ 225
        · have hlen : n - 210 < OEIS_A240232_H1.kC_13.length := by
            change n - 210 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 210 _ OEIS_A240232_H1.checkC_13 (n - 210) hlen
          rw [show 210 + (n - 210) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
        · have hlen : n - 226 < OEIS_A240232_H1.kC_14.length := by
            change n - 226 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 226 _ OEIS_A240232_H1.checkC_14 (n - 226) hlen
          rw [show 226 + (n - 226) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
    · by_cases h_15_18 : n ≤ 273
      · by_cases h_15_16 : n ≤ 257
        · have hlen : n - 242 < OEIS_A240232_H1.kC_15.length := by
            change n - 242 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 242 _ OEIS_A240232_H1.checkC_15 (n - 242) hlen
          rw [show 242 + (n - 242) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
        · have hlen : n - 258 < OEIS_A240232_H1.kC_16.length := by
            change n - 258 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 258 _ OEIS_A240232_H1.checkC_16 (n - 258) hlen
          rw [show 258 + (n - 258) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
      · by_cases h_17_18 : n ≤ 289
        · have hlen : n - 274 < OEIS_A240232_H1.kC_17.length := by
            change n - 274 < 16; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 274 _ OEIS_A240232_H1.checkC_17 (n - 274) hlen
          rw [show 274 + (n - 274) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
        · have hlen : n - 290 < OEIS_A240232_H1.kC_18.length := by
            change n - 290 < 11; omega
          have hchk := OEIS_A240232_H1.checkBlk_sound 290 _ OEIS_A240232_H1.checkC_18 (n - 290) hlen
          rw [show 290 + (n - 290) = n by omega] at hchk
          exact OEIS_A240232_H1.checkWit_sound hchk
