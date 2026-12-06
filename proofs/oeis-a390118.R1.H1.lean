import OMAReductions.R_oeis_a390118_R1
import Mathlib

/-!
# Proof of oeis-a390118.R1.H1

Verifies for every `1 < n ≤ 300` an explicit `(m, p)` with `0 < m ≤ (n + 5) * (n - 1)`,
`p` prime, and `m * n + 1 = p^2` via kernel-verified `6k±1` trial division (`by rfl`, zero `native_decide`).
-/

namespace OEIS_A390118_H1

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
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 5)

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
    have hnd_s := noDiv6_sound n 5 5 (by omega) (by omega) hnd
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

private def checkWit (n : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (0 < w.1) && decide (w.1 ≤ (n + 5) * (n - 1)) && isPrimeBool w.2 && decide (w.1 * n + 1 = w.2 ^ 2)

private def checkBlk (start : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | w :: ws => checkWit start w && checkBlk (start + 1) ws

private theorem checkBlk_sound (start : ℕ) (ws : List (ℕ × ℕ)) (h : checkBlk start ws = true) :
    ∀ i (hi : i < ws.length), checkWit (start + i) ws[i] = true := by
  induction ws generalizing start with
  | nil => intro i hi; simp at hi
  | cons w rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n : ℕ} {w : ℕ × ℕ} (h : checkWit n w = true) :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2 := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hpos, hbd⟩, hp⟩, heq⟩
  exact ⟨w.1, w.2, hpos, hbd, isPrimeBool_sound hp, heq⟩

private def kC_0 : List (ℕ × ℕ) := [(4, 3), (1, 2), (2, 3), (24, 11), (4, 5), (24, 13), (1, 3), (32, 17), (12, 11), (48, 23), (2, 5), (216, 53), (12, 13), (8, 11), (3, 7), (264, 67)]
private theorem checkC_0 : checkBlk 2 kC_0 = true := by rfl
private def kC_1 : List (ℕ × ℕ) := [(16, 17), (72, 37), (6, 11), (8, 13), (24, 23), (96, 47), (1, 5), (408, 101), (108, 53), (104, 53), (6, 13), (120, 59), (4, 11), (120, 61), (9, 17), (16, 23)]
private theorem checkC_1 : checkBlk 18 kC_1 = true := by rfl
private def kC_2 : List (ℕ × ℕ) := [(132, 67), (24, 29), (8, 17), (144, 73), (36, 37), (72, 53), (3, 11), (168, 83), (4, 13), (696, 173), (12, 23), (8, 19), (48, 47), (1680, 281), (1, 7), (192, 97)]
private theorem checkC_2 : checkBlk 34 kC_2 = true := by rfl
private def kC_3 : List (ℕ × ℕ) := [(204, 101), (88, 67), (54, 53), (216, 107), (52, 53), (144, 89), (3, 13), (24, 37), (60, 59), (2112, 353), (2, 11), (2208, 367), (60, 61), (80, 71), (15, 31), (96, 79)]
private theorem checkC_3 : checkBlk 50 kC_3 = true := by rfl
private def kC_4 : List (ℕ × ℕ) := [(8, 23), (1080, 269), (66, 67), (32, 47), (12, 29), (1128, 283), (4, 17), (1176, 293), (72, 73), (136, 101), (18, 37), (24, 43), (36, 53), (312, 157), (12, 31), (328, 163)]
private theorem checkC_4 : checkBlk 66 kC_4 = true := by rfl
private def kC_5 : List (ℕ × ℕ) := [(84, 83), (336, 167), (2, 13), (120, 101), (348, 173), (40, 59), (6, 23), (360, 179), (4, 19), (360, 181), (24, 47), (40, 61), (840, 281), (240, 151), (3, 17), (384, 193)]
private theorem checkC_5 : checkBlk 82 kC_5 = true := by rfl
private def kC_6 : List (ℕ × ℕ) := [(96, 97), (80, 89), (102, 101), (3648, 607), (44, 67), (3696, 617), (27, 53), (8, 29), (108, 107), (3840, 641), (26, 53), (3912, 653), (72, 89), (48, 73), (15, 41), (456, 227)]
private theorem checkC_6 : checkBlk 98 kC_6 = true := by rfl
private def kC_7 : List (ℕ × ℕ) := [(12, 37), (168, 139), (30, 59), (24, 53), (1056, 353), (480, 239), (1, 11), (480, 241), (1104, 367), (56, 83), (30, 61), (504, 251), (40, 71), (2040, 509), (126, 127), (232, 173)]
private theorem checkC_7 : checkBlk 114 kC_7 = true := by rfl
private def kC_8 : List (ℕ × ℕ) := [(48, 79), (528, 263), (4, 23), (96, 113), (540, 269), (88, 109), (33, 67), (2184, 547), (16, 47), (552, 277), (6, 29), (560, 281), (564, 283), (120, 131), (2, 17), (24, 59)]
private theorem checkC_8 : checkBlk 130 kC_8 = true := by rfl
private def kC_9 : List (ℕ × ℕ) := [(588, 293), (64, 97), (36, 73), (9552, 1193), (68, 101), (5448, 907), (9, 37), (480, 271), (12, 43), (24, 61), (18, 53), (624, 313), (156, 157), (72, 107), (6, 31), (120, 139)]
private theorem checkC_9 : checkBlk 146 kC_9 = true := by rfl
private def kC_10 : List (ℕ × ℕ) := [(164, 163), (2616, 653), (42, 83), (48, 89), (168, 167), (16680, 1669), (1, 13), (672, 337), (60, 101), (8, 37), (174, 173), (696, 347), (20, 59), (360, 251), (3, 23), (704, 353)]
private theorem checkC_10 : checkBlk 162 kC_10 = true := by rfl
private def kC_11 : List (ℕ × ℕ) := [(180, 179), (720, 359), (2, 19), (6528, 1087), (180, 181), (736, 367), (12, 47), (120, 149), (20, 61), (24, 67), (420, 281), (760, 379), (120, 151), (768, 383), (5, 31), (3096, 773)]
private theorem checkC_11 : checkBlk 178 kC_11 = true := by rfl
private def kC_12 : List (ℕ × ℕ) := [(192, 193), (32, 79), (48, 97), (3144, 787), (40, 89), (792, 397), (51, 101), (360, 269), (1824, 607), (600, 349), (22, 67), (816, 409), (1848, 617), (3304, 827), (30, 79), (840, 419)]
private theorem checkC_12 : checkBlk 194 kC_12 = true := by rfl
private def kC_13 : List (ℕ × ℕ) := [(4, 29), (840, 421), (54, 107), (376, 283), (1920, 641), (864, 431), (13, 53), (864, 433), (1956, 653), (392, 293), (36, 89), (48, 103), (24, 73), (14256, 1783), (42, 97), (176, 199)]
private theorem checkC_13 : checkBlk 210 kC_13 = true := by rfl
private def kC_14 : List (ℕ × ℕ) := [(228, 227), (3624, 907), (6, 37), (912, 457), (84, 139), (8, 43), (15, 59), (936, 467), (12, 53), (336, 281), (528, 353), (104, 157), (240, 239), (960, 479), (4, 31), (8688, 1447)]
private theorem checkC_14 : checkBlk 226 kC_14 = true := by rfl
private def kC_15 : List (ℕ × ℕ) := [(240, 241), (976, 487), (552, 367), (984, 491), (28, 83), (1320, 571), (15, 61), (112, 167), (252, 251), (1008, 503), (20, 71), (840, 461), (1020, 509), (40, 101), (63, 127), (9264, 1543)]
private theorem checkC_15 : checkBlk 242 kC_15 = true := by rfl
private def kC_16 : List (ℕ × ℕ) := [(116, 173), (192, 223), (24, 79), (208, 233), (264, 263), (4200, 1051), (2, 23), (168, 211), (48, 113), (120, 179), (270, 269), (9672, 1613), (44, 109), (1080, 541), (39, 103), (120, 181)]
private theorem checkC_16 : checkBlk 258 kC_16 = true := by rfl
private def kC_17 : List (ℕ × ℕ) := [(1092, 547), (144, 199), (8, 47), (4440, 1109), (276, 277), (672, 433), (3, 29), (1128, 563), (280, 281), (10176, 1697), (282, 283), (80, 151), (60, 131), (24, 83), (1, 17), (1152, 577)]
private theorem checkC_17 : checkBlk 274 kC_17 = true := by rfl
private def kC_18 : List (ℕ × ℕ) := [(12, 59), (128, 193), (294, 293), (1176, 587), (32, 97), (1704, 709), (18, 73), (40, 109), (4776, 1193), (1200, 599), (34, 101)]
private theorem checkC_18 : checkBlk 290 kC_18 = true := by rfl

end OEIS_A390118_H1

theorem OMA.solution : OMA.R_oeis_a390118_R1.H1 := by
  intro n hn h1
  by_cases h_0_18 : n ≤ 161
  · by_cases h_0_9 : n ≤ 81
    · by_cases h_0_4 : n ≤ 49
      · by_cases h_0_2 : n ≤ 33
        · by_cases h_0_1 : n ≤ 17
          · have hlen : n - 2 < OEIS_A390118_H1.kC_0.length := by
              change n - 2 < 16; omega
            have hchk := OEIS_A390118_H1.checkBlk_sound 2 _ OEIS_A390118_H1.checkC_0 (n - 2) hlen
            rw [show 2 + (n - 2) = n by omega] at hchk
            exact OEIS_A390118_H1.checkWit_sound hchk
          · have hlen : n - 18 < OEIS_A390118_H1.kC_1.length := by
              change n - 18 < 16; omega
            have hchk := OEIS_A390118_H1.checkBlk_sound 18 _ OEIS_A390118_H1.checkC_1 (n - 18) hlen
            rw [show 18 + (n - 18) = n by omega] at hchk
            exact OEIS_A390118_H1.checkWit_sound hchk
        · have hlen : n - 34 < OEIS_A390118_H1.kC_2.length := by
            change n - 34 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 34 _ OEIS_A390118_H1.checkC_2 (n - 34) hlen
          rw [show 34 + (n - 34) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
      · by_cases h_3_4 : n ≤ 65
        · have hlen : n - 50 < OEIS_A390118_H1.kC_3.length := by
            change n - 50 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 50 _ OEIS_A390118_H1.checkC_3 (n - 50) hlen
          rw [show 50 + (n - 50) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
        · have hlen : n - 66 < OEIS_A390118_H1.kC_4.length := by
            change n - 66 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 66 _ OEIS_A390118_H1.checkC_4 (n - 66) hlen
          rw [show 66 + (n - 66) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
    · by_cases h_5_9 : n ≤ 129
      · by_cases h_5_7 : n ≤ 113
        · by_cases h_5_6 : n ≤ 97
          · have hlen : n - 82 < OEIS_A390118_H1.kC_5.length := by
              change n - 82 < 16; omega
            have hchk := OEIS_A390118_H1.checkBlk_sound 82 _ OEIS_A390118_H1.checkC_5 (n - 82) hlen
            rw [show 82 + (n - 82) = n by omega] at hchk
            exact OEIS_A390118_H1.checkWit_sound hchk
          · have hlen : n - 98 < OEIS_A390118_H1.kC_6.length := by
              change n - 98 < 16; omega
            have hchk := OEIS_A390118_H1.checkBlk_sound 98 _ OEIS_A390118_H1.checkC_6 (n - 98) hlen
            rw [show 98 + (n - 98) = n by omega] at hchk
            exact OEIS_A390118_H1.checkWit_sound hchk
        · have hlen : n - 114 < OEIS_A390118_H1.kC_7.length := by
            change n - 114 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 114 _ OEIS_A390118_H1.checkC_7 (n - 114) hlen
          rw [show 114 + (n - 114) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
      · by_cases h_8_9 : n ≤ 145
        · have hlen : n - 130 < OEIS_A390118_H1.kC_8.length := by
            change n - 130 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 130 _ OEIS_A390118_H1.checkC_8 (n - 130) hlen
          rw [show 130 + (n - 130) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
        · have hlen : n - 146 < OEIS_A390118_H1.kC_9.length := by
            change n - 146 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 146 _ OEIS_A390118_H1.checkC_9 (n - 146) hlen
          rw [show 146 + (n - 146) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
  · by_cases h_10_18 : n ≤ 241
    · by_cases h_10_14 : n ≤ 209
      · by_cases h_10_12 : n ≤ 193
        · by_cases h_10_11 : n ≤ 177
          · have hlen : n - 162 < OEIS_A390118_H1.kC_10.length := by
              change n - 162 < 16; omega
            have hchk := OEIS_A390118_H1.checkBlk_sound 162 _ OEIS_A390118_H1.checkC_10 (n - 162) hlen
            rw [show 162 + (n - 162) = n by omega] at hchk
            exact OEIS_A390118_H1.checkWit_sound hchk
          · have hlen : n - 178 < OEIS_A390118_H1.kC_11.length := by
              change n - 178 < 16; omega
            have hchk := OEIS_A390118_H1.checkBlk_sound 178 _ OEIS_A390118_H1.checkC_11 (n - 178) hlen
            rw [show 178 + (n - 178) = n by omega] at hchk
            exact OEIS_A390118_H1.checkWit_sound hchk
        · have hlen : n - 194 < OEIS_A390118_H1.kC_12.length := by
            change n - 194 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 194 _ OEIS_A390118_H1.checkC_12 (n - 194) hlen
          rw [show 194 + (n - 194) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
      · by_cases h_13_14 : n ≤ 225
        · have hlen : n - 210 < OEIS_A390118_H1.kC_13.length := by
            change n - 210 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 210 _ OEIS_A390118_H1.checkC_13 (n - 210) hlen
          rw [show 210 + (n - 210) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
        · have hlen : n - 226 < OEIS_A390118_H1.kC_14.length := by
            change n - 226 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 226 _ OEIS_A390118_H1.checkC_14 (n - 226) hlen
          rw [show 226 + (n - 226) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
    · by_cases h_15_18 : n ≤ 273
      · by_cases h_15_16 : n ≤ 257
        · have hlen : n - 242 < OEIS_A390118_H1.kC_15.length := by
            change n - 242 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 242 _ OEIS_A390118_H1.checkC_15 (n - 242) hlen
          rw [show 242 + (n - 242) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
        · have hlen : n - 258 < OEIS_A390118_H1.kC_16.length := by
            change n - 258 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 258 _ OEIS_A390118_H1.checkC_16 (n - 258) hlen
          rw [show 258 + (n - 258) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
      · by_cases h_17_18 : n ≤ 289
        · have hlen : n - 274 < OEIS_A390118_H1.kC_17.length := by
            change n - 274 < 16; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 274 _ OEIS_A390118_H1.checkC_17 (n - 274) hlen
          rw [show 274 + (n - 274) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
        · have hlen : n - 290 < OEIS_A390118_H1.kC_18.length := by
            change n - 290 < 11; omega
          have hchk := OEIS_A390118_H1.checkBlk_sound 290 _ OEIS_A390118_H1.checkC_18 (n - 290) hlen
          rw [show 290 + (n - 290) = n by omega] at hchk
          exact OEIS_A390118_H1.checkWit_sound hchk
