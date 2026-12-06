import OMAReductions.R_oeis_a235644_R1
import Mathlib

/-!
# Proof of oeis-a235644.R1.H1

Verifies for every `1 ≤ n ≤ 500` an explicit lesser twin prime `p` decomposing `12 * (3 * n^2)`
into `(p, p + 2)` and `(q, q + 2)` via kernel-verified `6k±1` trial division (`by decide +kernel`, zero
`native_decide`).
-/

namespace OEIS_A235644_H1

open OMA.S_oeis_a235644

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
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 125)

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
    have hnd_s := noDiv6_sound n 5 125 (by omega) (by omega) hnd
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

private def checkWit (n p : ℕ) : Bool :=
  let s := 18 * n ^ 2
  decide (p < s) && decide (2 * p + 2 ≤ s) &&
  isPrimeBool p && isPrimeBool (p + 2) &&
  isPrimeBool (s - 2 - p) && isPrimeBool (s - p)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => checkWit start p && checkBlk (start + 1) ps

private theorem checkBlk_sound (start : ℕ) (ps : List ℕ) (h : checkBlk start ps = true) :
    ∀ i (hi : i < ps.length), checkWit (start + i) ps[i] = true := by
  induction ps generalizing start with
  | nil => intro i hi; simp at hi
  | cons p rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n p : ℕ} (h : checkWit n p = true) : 1 ≤ a (3 * n ^ 2) := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hlt, hle⟩, hp1⟩, hp2⟩, hq1⟩, hq2⟩ := h
  unfold a
  have h6 : 6 * (3 * n ^ 2) = 18 * n ^ 2 := by ring
  rw [h6]
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle,
    isPrimeBool_sound hp1, isPrimeBool_sound hp2, isPrimeBool_sound hq1, isPrimeBool_sound hq2⟩⟩

private def pC_0 : List ℕ := [5, 11, 11, 5, 17, 5, 59, 59, 5, 11, 149, 41, 41, 59, 29, 59]
private theorem checkC_0 : checkBlk 1 pC_0 = true := by decide +kernel
private def pC_1 : List ℕ := [101, 179, 137, 71, 59, 281, 59, 227, 179, 5, 881, 29, 269, 11, 5, 179]
private theorem checkC_1 : checkBlk 17 pC_1 = true := by decide +kernel
private def pC_2 : List ℕ := [59, 59, 11, 269, 269, 59, 137, 137, 857, 29, 101, 5, 107, 1619, 419, 59]
private theorem checkC_2 : checkBlk 33 pC_2 = true := by decide +kernel
private def pC_3 : List ℕ := [809, 227, 137, 191, 11, 197, 29, 179, 29, 461, 1277, 17, 29, 41, 29, 857]
private theorem checkC_3 : checkBlk 49 pC_3 = true := by decide +kernel
private def pC_4 : List ℕ := [59, 269, 311, 11, 29, 197, 59, 29, 1481, 5, 41, 1289, 59, 41, 269, 179]
private theorem checkC_4 : checkBlk 65 pC_4 = true := by decide +kernel
private def pC_5 : List ℕ := [107, 11, 269, 149, 419, 179, 521, 191, 419, 41, 197, 269, 101, 1277, 59, 179]
private theorem checkC_5 : checkBlk 81 pC_5 = true := by decide +kernel
private def pC_6 : List ℕ := [41, 431, 659, 101, 107, 1451, 71, 5, 11, 419, 419, 1019, 569, 239, 59, 11]
private theorem checkC_6 : checkBlk 97 pC_6 = true := by decide +kernel
private def pC_7 : List ℕ := [71, 5, 11, 149, 269, 659, 617, 41, 17, 11, 311, 179, 59, 59, 281, 599]
private theorem checkC_7 : checkBlk 113 pC_7 = true := by decide +kernel
private def pC_8 : List ℕ := [59, 821, 1949, 1049, 101, 617, 179, 1019, 1619, 419, 5, 59, 197, 521, 431, 17]
private theorem checkC_8 : checkBlk 129 pC_8 = true := by decide +kernel
private def pC_9 : List ℕ := [1277, 5, 29, 1289, 227, 17, 5, 71, 239, 149, 59, 659, 521, 149, 137, 1151]
private theorem checkC_9 : checkBlk 145 pC_9 = true := by decide +kernel
private def pC_10 : List ℕ := [2267, 59, 71, 1229, 17, 179, 659, 11, 17, 179, 179, 59, 11, 5, 17, 197]
private theorem checkC_10 : checkBlk 161 pC_10 = true := by decide +kernel
private def pC_11 : List ℕ := [419, 269, 1487, 29, 1049, 149, 659, 419, 1487, 107, 59, 461, 107, 29, 59, 11]
private theorem checkC_11 : checkBlk 177 pC_11 = true := by decide +kernel
private def pC_12 : List ℕ := [431, 137, 101, 599, 311, 179, 1319, 431, 59, 41, 269, 5, 29, 227, 101, 239]
private theorem checkC_12 : checkBlk 193 pC_12 = true := by decide +kernel
private def pC_13 : List ℕ := [197, 11, 857, 311, 821, 137, 137, 197, 1619, 2141, 1319, 269, 149, 641, 71, 569]
private theorem checkC_13 : checkBlk 209 pC_13 = true := by decide +kernel
private def pC_14 : List ℕ := [17, 17, 2711, 59, 137, 617, 1019, 101, 179, 1487, 227, 179, 59, 59, 419, 41]
private theorem checkC_14 : checkBlk 225 pC_14 = true := by decide +kernel
private def pC_15 : List ℕ := [149, 569, 11, 5, 179, 617, 269, 5639, 569, 3167, 659, 101, 41, 1949, 311, 227]
private theorem checkC_15 : checkBlk 241 pC_15 = true := by decide +kernel
private def pC_16 : List ℕ := [41, 101, 17, 197, 179, 4721, 431, 59, 101, 197, 29, 239, 5, 11, 179, 461]
private theorem checkC_16 : checkBlk 257 pC_16 = true := by decide +kernel
private def pC_17 : List ℕ := [29, 197, 197, 347, 11, 29, 197, 17, 5, 239, 11, 1319, 11, 419, 59, 3461]
private theorem checkC_17 : checkBlk 273 pC_17 = true := by decide +kernel
private def pC_18 : List ℕ := [5, 59, 179, 599, 41, 29, 239, 197, 809, 4931, 2969, 311, 197, 311, 71, 107]
private theorem checkC_18 : checkBlk 289 pC_18 = true := by decide +kernel
private def pC_19 : List ℕ := [179, 5, 59, 29, 2267, 41, 857, 179, 11, 29, 197, 29, 311, 521, 17, 59]
private theorem checkC_19 : checkBlk 305 pC_19 = true := by decide +kernel
private def pC_20 : List ℕ := [2309, 29, 419, 179, 641, 17, 71, 2729, 107, 881, 617, 101, 11, 137, 281, 17]
private theorem checkC_20 : checkBlk 321 pC_20 = true := by decide +kernel
private def pC_21 : List ℕ := [521, 311, 857, 347, 59, 281, 29, 197, 197, 347, 101, 1229, 2339, 1031, 617, 881]
private theorem checkC_21 : checkBlk 337 pC_21 = true := by decide +kernel
private def pC_22 : List ℕ := [11, 137, 179, 17, 29, 311, 1049, 137, 2999, 11, 4721, 347, 101, 179, 311, 1019]
private theorem checkC_22 : checkBlk 353 pC_22 = true := by decide +kernel
private def pC_23 : List ℕ := [347, 2801, 227, 101, 311, 2237, 149, 137, 71, 179, 29, 11, 17, 821, 431, 239]
private theorem checkC_23 : checkBlk 369 pC_23 = true := by decide +kernel
private def pC_24 : List ℕ := [101, 1049, 431, 191, 17, 311, 1697, 1049, 311, 5, 521, 857, 881, 101, 29, 197]
private theorem checkC_24 : checkBlk 385 pC_24 = true := by decide +kernel
private def pC_25 : List ℕ := [347, 149, 149, 617, 71, 239, 281, 11, 5, 59, 659, 71, 311, 197, 1301, 137]
private theorem checkC_25 : checkBlk 401 pC_25 = true := by decide +kernel
private def pC_26 : List ℕ := [311, 71, 659, 101, 1277, 599, 59, 5, 617, 197, 11, 521, 5, 1031, 569, 3359]
private theorem checkC_26 : checkBlk 417 pC_26 = true := by decide +kernel
private def pC_27 : List ℕ := [71, 17, 521, 59, 11, 11, 197, 227, 827, 881, 461, 227, 191, 227, 2129, 179]
private theorem checkC_27 : checkBlk 433 pC_27 = true := by decide +kernel
private def pC_28 : List ℕ := [419, 41, 599, 2111, 41, 269, 29, 269, 29, 179, 5, 641, 197, 239, 59, 5]
private theorem checkC_28 : checkBlk 449 pC_28 = true := by decide +kernel
private def pC_29 : List ℕ := [179, 269, 881, 29, 269, 101, 659, 191, 599, 419, 227, 419, 521, 3389, 4517, 179]
private theorem checkC_29 : checkBlk 465 pC_29 = true := by decide +kernel
private def pC_30 : List ℕ := [179, 71, 179, 857, 179, 179, 431, 281, 17, 881, 269, 269, 1229, 149, 311, 1427]
private theorem checkC_30 : checkBlk 481 pC_30 = true := by decide +kernel
private def pC_31 : List ℕ := [311, 521, 419, 3119]
private theorem checkC_31 : checkBlk 497 pC_31 = true := by decide +kernel

end OEIS_A235644_H1

theorem OMA.solution : OMA.R_oeis_a235644_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_31 : n ≤ 256
  · by_cases h_0_15 : n ≤ 128
    · by_cases h_0_7 : n ≤ 64
      · by_cases h_0_3 : n ≤ 32
        · by_cases h_0_1 : n ≤ 16
          · have hlen : n - 1 < OEIS_A235644_H1.pC_0.length := by
              change n - 1 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 1 _ OEIS_A235644_H1.checkC_0 (n - 1) hlen
            rw [show 1 + (n - 1) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 17 < OEIS_A235644_H1.pC_1.length := by
              change n - 17 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 17 _ OEIS_A235644_H1.checkC_1 (n - 17) hlen
            rw [show 17 + (n - 17) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
        · by_cases h_2_3 : n ≤ 48
          · have hlen : n - 33 < OEIS_A235644_H1.pC_2.length := by
              change n - 33 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 33 _ OEIS_A235644_H1.checkC_2 (n - 33) hlen
            rw [show 33 + (n - 33) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 49 < OEIS_A235644_H1.pC_3.length := by
              change n - 49 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 49 _ OEIS_A235644_H1.checkC_3 (n - 49) hlen
            rw [show 49 + (n - 49) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
      · by_cases h_4_7 : n ≤ 96
        · by_cases h_4_5 : n ≤ 80
          · have hlen : n - 65 < OEIS_A235644_H1.pC_4.length := by
              change n - 65 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 65 _ OEIS_A235644_H1.checkC_4 (n - 65) hlen
            rw [show 65 + (n - 65) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 81 < OEIS_A235644_H1.pC_5.length := by
              change n - 81 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 81 _ OEIS_A235644_H1.checkC_5 (n - 81) hlen
            rw [show 81 + (n - 81) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
        · by_cases h_6_7 : n ≤ 112
          · have hlen : n - 97 < OEIS_A235644_H1.pC_6.length := by
              change n - 97 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 97 _ OEIS_A235644_H1.checkC_6 (n - 97) hlen
            rw [show 97 + (n - 97) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 113 < OEIS_A235644_H1.pC_7.length := by
              change n - 113 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 113 _ OEIS_A235644_H1.checkC_7 (n - 113) hlen
            rw [show 113 + (n - 113) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
    · by_cases h_8_15 : n ≤ 192
      · by_cases h_8_11 : n ≤ 160
        · by_cases h_8_9 : n ≤ 144
          · have hlen : n - 129 < OEIS_A235644_H1.pC_8.length := by
              change n - 129 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 129 _ OEIS_A235644_H1.checkC_8 (n - 129) hlen
            rw [show 129 + (n - 129) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 145 < OEIS_A235644_H1.pC_9.length := by
              change n - 145 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 145 _ OEIS_A235644_H1.checkC_9 (n - 145) hlen
            rw [show 145 + (n - 145) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
        · by_cases h_10_11 : n ≤ 176
          · have hlen : n - 161 < OEIS_A235644_H1.pC_10.length := by
              change n - 161 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 161 _ OEIS_A235644_H1.checkC_10 (n - 161) hlen
            rw [show 161 + (n - 161) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 177 < OEIS_A235644_H1.pC_11.length := by
              change n - 177 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 177 _ OEIS_A235644_H1.checkC_11 (n - 177) hlen
            rw [show 177 + (n - 177) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
      · by_cases h_12_15 : n ≤ 224
        · by_cases h_12_13 : n ≤ 208
          · have hlen : n - 193 < OEIS_A235644_H1.pC_12.length := by
              change n - 193 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 193 _ OEIS_A235644_H1.checkC_12 (n - 193) hlen
            rw [show 193 + (n - 193) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 209 < OEIS_A235644_H1.pC_13.length := by
              change n - 209 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 209 _ OEIS_A235644_H1.checkC_13 (n - 209) hlen
            rw [show 209 + (n - 209) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
        · by_cases h_14_15 : n ≤ 240
          · have hlen : n - 225 < OEIS_A235644_H1.pC_14.length := by
              change n - 225 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 225 _ OEIS_A235644_H1.checkC_14 (n - 225) hlen
            rw [show 225 + (n - 225) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 241 < OEIS_A235644_H1.pC_15.length := by
              change n - 241 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 241 _ OEIS_A235644_H1.checkC_15 (n - 241) hlen
            rw [show 241 + (n - 241) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
  · by_cases h_16_31 : n ≤ 384
    · by_cases h_16_23 : n ≤ 320
      · by_cases h_16_19 : n ≤ 288
        · by_cases h_16_17 : n ≤ 272
          · have hlen : n - 257 < OEIS_A235644_H1.pC_16.length := by
              change n - 257 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 257 _ OEIS_A235644_H1.checkC_16 (n - 257) hlen
            rw [show 257 + (n - 257) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 273 < OEIS_A235644_H1.pC_17.length := by
              change n - 273 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 273 _ OEIS_A235644_H1.checkC_17 (n - 273) hlen
            rw [show 273 + (n - 273) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
        · by_cases h_18_19 : n ≤ 304
          · have hlen : n - 289 < OEIS_A235644_H1.pC_18.length := by
              change n - 289 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 289 _ OEIS_A235644_H1.checkC_18 (n - 289) hlen
            rw [show 289 + (n - 289) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 305 < OEIS_A235644_H1.pC_19.length := by
              change n - 305 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 305 _ OEIS_A235644_H1.checkC_19 (n - 305) hlen
            rw [show 305 + (n - 305) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
      · by_cases h_20_23 : n ≤ 352
        · by_cases h_20_21 : n ≤ 336
          · have hlen : n - 321 < OEIS_A235644_H1.pC_20.length := by
              change n - 321 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 321 _ OEIS_A235644_H1.checkC_20 (n - 321) hlen
            rw [show 321 + (n - 321) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 337 < OEIS_A235644_H1.pC_21.length := by
              change n - 337 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 337 _ OEIS_A235644_H1.checkC_21 (n - 337) hlen
            rw [show 337 + (n - 337) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
        · by_cases h_22_23 : n ≤ 368
          · have hlen : n - 353 < OEIS_A235644_H1.pC_22.length := by
              change n - 353 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 353 _ OEIS_A235644_H1.checkC_22 (n - 353) hlen
            rw [show 353 + (n - 353) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 369 < OEIS_A235644_H1.pC_23.length := by
              change n - 369 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 369 _ OEIS_A235644_H1.checkC_23 (n - 369) hlen
            rw [show 369 + (n - 369) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
    · by_cases h_24_31 : n ≤ 448
      · by_cases h_24_27 : n ≤ 416
        · by_cases h_24_25 : n ≤ 400
          · have hlen : n - 385 < OEIS_A235644_H1.pC_24.length := by
              change n - 385 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 385 _ OEIS_A235644_H1.checkC_24 (n - 385) hlen
            rw [show 385 + (n - 385) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 401 < OEIS_A235644_H1.pC_25.length := by
              change n - 401 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 401 _ OEIS_A235644_H1.checkC_25 (n - 401) hlen
            rw [show 401 + (n - 401) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
        · by_cases h_26_27 : n ≤ 432
          · have hlen : n - 417 < OEIS_A235644_H1.pC_26.length := by
              change n - 417 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 417 _ OEIS_A235644_H1.checkC_26 (n - 417) hlen
            rw [show 417 + (n - 417) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 433 < OEIS_A235644_H1.pC_27.length := by
              change n - 433 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 433 _ OEIS_A235644_H1.checkC_27 (n - 433) hlen
            rw [show 433 + (n - 433) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
      · by_cases h_28_31 : n ≤ 480
        · by_cases h_28_29 : n ≤ 464
          · have hlen : n - 449 < OEIS_A235644_H1.pC_28.length := by
              change n - 449 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 449 _ OEIS_A235644_H1.checkC_28 (n - 449) hlen
            rw [show 449 + (n - 449) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 465 < OEIS_A235644_H1.pC_29.length := by
              change n - 465 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 465 _ OEIS_A235644_H1.checkC_29 (n - 465) hlen
            rw [show 465 + (n - 465) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
        · by_cases h_30_31 : n ≤ 496
          · have hlen : n - 481 < OEIS_A235644_H1.pC_30.length := by
              change n - 481 < 16; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 481 _ OEIS_A235644_H1.checkC_30 (n - 481) hlen
            rw [show 481 + (n - 481) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
          · have hlen : n - 497 < OEIS_A235644_H1.pC_31.length := by
              change n - 497 < 4; omega
            have hchk := OEIS_A235644_H1.checkBlk_sound 497 _ OEIS_A235644_H1.checkC_31 (n - 497) hlen
            rw [show 497 + (n - 497) = n by omega] at hchk
            exact OEIS_A235644_H1.checkWit_sound hchk
