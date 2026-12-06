import OMAReductions.R_oeis_a398132_R1
import Mathlib

/-!
# Proof of oeis-a398132.R1.H1

Verifies for every prime `3 < n ≤ 400` explicit primes `p = n - d` and `q = n + d`
via kernel-verified `6k±1` trial division (`by rfl`, zero `native_decide`).
-/

namespace OEIS_A398132_H1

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
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 2)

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
    have hnd_s := noDiv6_sound n 5 2 (by omega) (by omega) hnd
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

private def checkWit (n d : ℕ) : Bool :=
  decide (0 < d) && decide (d < n) && isPrimeBool (n - d) && isPrimeBool (n + d)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => checkWit start d && checkBlk (start + 1) ds

private theorem checkBlk_sound (start : ℕ) (ds : List ℕ) (h : checkBlk start ds = true) :
    ∀ i (hi : i < ds.length), checkWit (start + i) ds[i] = true := by
  induction ds generalizing start with
  | nil => intro i hi; simp at hi
  | cons d rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n d : ℕ} (h : checkWit n d = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hpos, hlt⟩, hp⟩, hq⟩
  exact ⟨n - d, n + d, isPrimeBool_sound hp, isPrimeBool_sound hq, by omega, by omega, by omega⟩

private def kC_0 : List ℕ := [1, 2, 1, 4, 3, 2, 3, 6, 1, 6, 3, 2, 3, 6, 1, 12]
private theorem checkC_0 : checkBlk 4 kC_0 = true := by rfl
private def kC_1 : List ℕ := [3, 2, 9, 6, 5, 6, 3, 4, 9, 12, 1, 12, 9, 4, 3, 6]
private theorem checkC_1 : checkBlk 20 kC_1 = true := by rfl
private def kC_2 : List ℕ := [5, 6, 9, 2, 3, 12, 1, 24, 3, 2, 15, 6, 5, 12, 3, 8]
private theorem checkC_2 : checkBlk 36 kC_2 = true := by rfl
private def kC_3 : List ℕ := [9, 6, 7, 12, 3, 4, 15, 12, 1, 18, 9, 4, 3, 6, 5, 6]
private theorem checkC_3 : checkBlk 52 kC_3 = true := by rfl
private def kC_4 : List ℕ := [15, 2, 3, 12, 1, 6, 15, 4, 3, 6, 5, 18, 9, 2, 15, 24]
private theorem checkC_4 : checkBlk 68 kC_4 = true := by rfl
private def kC_5 : List ℕ := [5, 12, 3, 14, 9, 18, 7, 12, 9, 4, 15, 6, 7, 30, 9, 2]
private theorem checkC_5 : checkBlk 84 kC_5 = true := by rfl
private def kC_6 : List ℕ := [3, 12, 1, 6, 3, 2, 3, 6, 1, 30, 3, 2, 15, 24, 13, 12]
private theorem checkC_6 : checkBlk 100 kC_6 = true := by rfl
private def kC_7 : List ℕ := [15, 10, 9, 12, 7, 18, 9, 14, 15, 12, 13, 24, 21, 2, 21, 18]
private theorem checkC_7 : checkBlk 116 kC_7 = true := by rfl
private def kC_8 : List ℕ := [5, 6, 3, 4, 27, 30, 1, 12, 9, 10, 15, 6, 5, 6, 33, 10]
private theorem checkC_8 : checkBlk 132 kC_8 = true := by rfl
private def kC_9 : List ℕ := [9, 18, 1, 12, 15, 4, 3, 18, 7, 6, 9, 8, 3, 12, 5, 36]
private theorem checkC_9 : checkBlk 148 kC_9 = true := by rfl
private def kC_10 : List ℕ := [15, 2, 15, 30, 5, 12, 3, 8, 9, 6, 7, 18, 3, 4, 15, 12]
private theorem checkC_10 : checkBlk 164 kC_10 = true := by rfl
private def kC_11 : List ℕ := [1, 18, 9, 10, 27, 6, 5, 6, 9, 8, 9, 42, 1, 30, 3, 2]
private theorem checkC_11 : checkBlk 180 kC_11 = true := by rfl
private def kC_12 : List ℕ := [3, 30, 1, 42, 27, 10, 9, 24, 7, 6, 27, 16, 15, 18, 13, 12]
private theorem checkC_12 : checkBlk 196 kC_12 = true := by rfl
private def kC_13 : List ℕ := [15, 14, 15, 18, 17, 6, 21, 8, 9, 30, 11, 60, 27, 2, 3, 30]
private theorem checkC_13 : checkBlk 212 kC_13 = true := by rfl
private def kC_14 : List ℕ := [1, 48, 3, 2, 9, 6, 5, 6, 3, 4, 39, 12, 1, 30, 9, 14]
private theorem checkC_14 : checkBlk 228 kC_14 = true := by rfl
private def kC_15 : List ℕ := [33, 6, 5, 24, 9, 8, 21, 12, 11, 24, 3, 14, 15, 6, 19, 18]
private theorem checkC_15 : checkBlk 244 kC_15 = true := by rfl
private def kC_16 : List ℕ := [3, 10, 21, 6, 7, 42, 3, 4, 39, 12, 1, 42, 9, 4, 3, 6]
private theorem checkC_16 : checkBlk 260 kC_16 = true := by rfl
private def kC_17 : List ℕ := [5, 6, 15, 2, 3, 12, 1, 54, 27, 8, 45, 6, 5, 18, 21, 20]
private theorem checkC_17 : checkBlk 276 kC_17 = true := by rfl
private def kC_18 : List ℕ := [15, 24, 13, 12, 15, 14, 15, 18, 7, 30, 9, 10, 27, 12, 25, 24]
private theorem checkC_18 : checkBlk 292 kC_18 = true := by rfl
private def kC_19 : List ℕ := [39, 2, 3, 42, 1, 36, 3, 2, 33, 36, 35, 12, 27, 10, 9, 30]
private theorem checkC_19 : checkBlk 308 kC_19 = true := by rfl
private def kC_20 : List ℕ := [7, 12, 33, 10, 21, 18, 17, 18, 15, 16, 3, 18, 23, 30, 21, 8]
private theorem checkC_20 : checkBlk 324 kC_20 = true := by rfl
private def kC_21 : List ℕ := [9, 48, 5, 6, 75, 8, 33, 36, 1, 18, 3, 2, 15, 6, 5, 18]
private theorem checkC_21 : checkBlk 340 kC_21 = true := by rfl
private def kC_22 : List ℕ := [3, 10, 9, 42, 7, 12, 69, 4, 15, 18, 7, 30, 15, 10, 3, 12]
private theorem checkC_22 : checkBlk 356 kC_22 = true := by rfl
private def kC_23 : List ℕ := [25, 6, 15, 8, 3, 24, 5, 30, 21, 2, 15, 36, 5, 12, 3, 14]
private theorem checkC_23 : checkBlk 372 kC_23 = true := by rfl
private def kC_24 : List ℕ := [9, 30, 7, 18, 9, 4, 15, 6, 13, 24, 45, 2, 21]
private theorem checkC_24 : checkBlk 388 kC_24 = true := by rfl

end OEIS_A398132_H1

theorem OMA.solution : OMA.R_oeis_a398132_R1.H1 := by
  intro n hn _ h3
  by_cases h_0_24 : n ≤ 211
  · by_cases h_0_12 : n ≤ 115
    · by_cases h_0_6 : n ≤ 67
      · by_cases h_0_3 : n ≤ 35
        · by_cases h_0_1 : n ≤ 19
          · have hlen : n - 4 < OEIS_A398132_H1.kC_0.length := by
              change n - 4 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 4 _ OEIS_A398132_H1.checkC_0 (n - 4) hlen
            rw [show 4 + (n - 4) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
          · have hlen : n - 20 < OEIS_A398132_H1.kC_1.length := by
              change n - 20 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 20 _ OEIS_A398132_H1.checkC_1 (n - 20) hlen
            rw [show 20 + (n - 20) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
        · by_cases h_2_3 : n ≤ 51
          · have hlen : n - 36 < OEIS_A398132_H1.kC_2.length := by
              change n - 36 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 36 _ OEIS_A398132_H1.checkC_2 (n - 36) hlen
            rw [show 36 + (n - 36) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
          · have hlen : n - 52 < OEIS_A398132_H1.kC_3.length := by
              change n - 52 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 52 _ OEIS_A398132_H1.checkC_3 (n - 52) hlen
            rw [show 52 + (n - 52) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
      · by_cases h_4_6 : n ≤ 99
        · by_cases h_4_5 : n ≤ 83
          · have hlen : n - 68 < OEIS_A398132_H1.kC_4.length := by
              change n - 68 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 68 _ OEIS_A398132_H1.checkC_4 (n - 68) hlen
            rw [show 68 + (n - 68) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
          · have hlen : n - 84 < OEIS_A398132_H1.kC_5.length := by
              change n - 84 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 84 _ OEIS_A398132_H1.checkC_5 (n - 84) hlen
            rw [show 84 + (n - 84) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
        · have hlen : n - 100 < OEIS_A398132_H1.kC_6.length := by
            change n - 100 < 16; omega
          have hchk := OEIS_A398132_H1.checkBlk_sound 100 _ OEIS_A398132_H1.checkC_6 (n - 100) hlen
          rw [show 100 + (n - 100) = n by omega] at hchk
          exact OEIS_A398132_H1.checkWit_sound hchk
    · by_cases h_7_12 : n ≤ 163
      · by_cases h_7_9 : n ≤ 147
        · by_cases h_7_8 : n ≤ 131
          · have hlen : n - 116 < OEIS_A398132_H1.kC_7.length := by
              change n - 116 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 116 _ OEIS_A398132_H1.checkC_7 (n - 116) hlen
            rw [show 116 + (n - 116) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
          · have hlen : n - 132 < OEIS_A398132_H1.kC_8.length := by
              change n - 132 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 132 _ OEIS_A398132_H1.checkC_8 (n - 132) hlen
            rw [show 132 + (n - 132) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
        · have hlen : n - 148 < OEIS_A398132_H1.kC_9.length := by
            change n - 148 < 16; omega
          have hchk := OEIS_A398132_H1.checkBlk_sound 148 _ OEIS_A398132_H1.checkC_9 (n - 148) hlen
          rw [show 148 + (n - 148) = n by omega] at hchk
          exact OEIS_A398132_H1.checkWit_sound hchk
      · by_cases h_10_12 : n ≤ 195
        · by_cases h_10_11 : n ≤ 179
          · have hlen : n - 164 < OEIS_A398132_H1.kC_10.length := by
              change n - 164 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 164 _ OEIS_A398132_H1.checkC_10 (n - 164) hlen
            rw [show 164 + (n - 164) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
          · have hlen : n - 180 < OEIS_A398132_H1.kC_11.length := by
              change n - 180 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 180 _ OEIS_A398132_H1.checkC_11 (n - 180) hlen
            rw [show 180 + (n - 180) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
        · have hlen : n - 196 < OEIS_A398132_H1.kC_12.length := by
            change n - 196 < 16; omega
          have hchk := OEIS_A398132_H1.checkBlk_sound 196 _ OEIS_A398132_H1.checkC_12 (n - 196) hlen
          rw [show 196 + (n - 196) = n by omega] at hchk
          exact OEIS_A398132_H1.checkWit_sound hchk
  · by_cases h_13_24 : n ≤ 307
    · by_cases h_13_18 : n ≤ 259
      · by_cases h_13_15 : n ≤ 243
        · by_cases h_13_14 : n ≤ 227
          · have hlen : n - 212 < OEIS_A398132_H1.kC_13.length := by
              change n - 212 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 212 _ OEIS_A398132_H1.checkC_13 (n - 212) hlen
            rw [show 212 + (n - 212) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
          · have hlen : n - 228 < OEIS_A398132_H1.kC_14.length := by
              change n - 228 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 228 _ OEIS_A398132_H1.checkC_14 (n - 228) hlen
            rw [show 228 + (n - 228) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
        · have hlen : n - 244 < OEIS_A398132_H1.kC_15.length := by
            change n - 244 < 16; omega
          have hchk := OEIS_A398132_H1.checkBlk_sound 244 _ OEIS_A398132_H1.checkC_15 (n - 244) hlen
          rw [show 244 + (n - 244) = n by omega] at hchk
          exact OEIS_A398132_H1.checkWit_sound hchk
      · by_cases h_16_18 : n ≤ 291
        · by_cases h_16_17 : n ≤ 275
          · have hlen : n - 260 < OEIS_A398132_H1.kC_16.length := by
              change n - 260 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 260 _ OEIS_A398132_H1.checkC_16 (n - 260) hlen
            rw [show 260 + (n - 260) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
          · have hlen : n - 276 < OEIS_A398132_H1.kC_17.length := by
              change n - 276 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 276 _ OEIS_A398132_H1.checkC_17 (n - 276) hlen
            rw [show 276 + (n - 276) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
        · have hlen : n - 292 < OEIS_A398132_H1.kC_18.length := by
            change n - 292 < 16; omega
          have hchk := OEIS_A398132_H1.checkBlk_sound 292 _ OEIS_A398132_H1.checkC_18 (n - 292) hlen
          rw [show 292 + (n - 292) = n by omega] at hchk
          exact OEIS_A398132_H1.checkWit_sound hchk
    · by_cases h_19_24 : n ≤ 355
      · by_cases h_19_21 : n ≤ 339
        · by_cases h_19_20 : n ≤ 323
          · have hlen : n - 308 < OEIS_A398132_H1.kC_19.length := by
              change n - 308 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 308 _ OEIS_A398132_H1.checkC_19 (n - 308) hlen
            rw [show 308 + (n - 308) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
          · have hlen : n - 324 < OEIS_A398132_H1.kC_20.length := by
              change n - 324 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 324 _ OEIS_A398132_H1.checkC_20 (n - 324) hlen
            rw [show 324 + (n - 324) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
        · have hlen : n - 340 < OEIS_A398132_H1.kC_21.length := by
            change n - 340 < 16; omega
          have hchk := OEIS_A398132_H1.checkBlk_sound 340 _ OEIS_A398132_H1.checkC_21 (n - 340) hlen
          rw [show 340 + (n - 340) = n by omega] at hchk
          exact OEIS_A398132_H1.checkWit_sound hchk
      · by_cases h_22_24 : n ≤ 387
        · by_cases h_22_23 : n ≤ 371
          · have hlen : n - 356 < OEIS_A398132_H1.kC_22.length := by
              change n - 356 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 356 _ OEIS_A398132_H1.checkC_22 (n - 356) hlen
            rw [show 356 + (n - 356) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
          · have hlen : n - 372 < OEIS_A398132_H1.kC_23.length := by
              change n - 372 < 16; omega
            have hchk := OEIS_A398132_H1.checkBlk_sound 372 _ OEIS_A398132_H1.checkC_23 (n - 372) hlen
            rw [show 372 + (n - 372) = n by omega] at hchk
            exact OEIS_A398132_H1.checkWit_sound hchk
        · have hlen : n - 388 < OEIS_A398132_H1.kC_24.length := by
            change n - 388 < 13; omega
          have hchk := OEIS_A398132_H1.checkBlk_sound 388 _ OEIS_A398132_H1.checkC_24 (n - 388) hlen
          rw [show 388 + (n - 388) = n by omega] at hchk
          exact OEIS_A398132_H1.checkWit_sound hchk
