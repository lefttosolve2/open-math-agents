import OMAReductions.R_oeis_a303934_R1
import Mathlib

/-!
# Proof of oeis-a303934.R1.H1

Verifies for every `1 < n ≤ 300` an explicit prime `p` and squarefree `2^k + 5^m`
with `2 * n = p + 2^k + 5^m` (`by rfl`, zero `native_decide`).
-/

namespace OEIS_A303934_H1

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
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 4)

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
    have hnd_s := noDiv6_sound n 5 4 (by omega) (by omega) hnd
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

private def pairKM : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (2, 0)
  | 3 => (1, 1)
  | 4 => (3, 1)
  | 5 => (4, 0)
  | 6 => (4, 1)
  | 7 => (2, 2)
  | 8 => (3, 2)
  | 9 => (5, 1)
  | 10 => (5, 2)
  | _ => (1, 3)

private def isSqfree127 (n : ℕ) : Bool :=
  decide (0 < n) && decide (n ≤ 127) && (List.range 12).all (fun d => decide (d = 1) || !decide (d * d ∣ n))

private theorem isSqfree127_sound {n : ℕ} (h : isSqfree127 n = true) : Squarefree n := by
  simp only [isSqfree127, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range] at h
  rcases h with ⟨⟨hn0, hn127⟩, hall⟩
  intro d ⟨t, ht⟩
  by_cases hd12 : d < 12
  · rcases hall d hd12 with rfl | hndvd
    · exact isUnit_one
    · exfalso; exact hndvd ⟨t, ht⟩
  · have : 12 * 12 ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp at ht; omega
    · have : d * d ≤ d * d * t := Nat.le_mul_of_pos_right _ htpos
      omega

private theorem pairKM_sqfree {idx : ℕ} (h : idx < 12) : Squarefree (2 ^ (pairKM idx).1 + 5 ^ (pairKM idx).2) := by
  interval_cases idx <;> exact isSqfree127_sound (by rfl)

private def checkWit (n : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (w.2 < 12) && isPrimeBool w.1 && decide (2 * n = w.1 + 2 ^ (pairKM w.2).1 + 5 ^ (pairKM w.2).2)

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
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hlt, hp⟩, heq⟩
  exact ⟨w.1, (pairKM w.2).1, (pairKM w.2).2, isPrimeBool_sound hp, pairKM_sqfree hlt, heq⟩

private def kC_0 : List (ℕ × ℕ) := [(2, 0), (3, 1), (5, 1), (7, 1), (7, 2), (11, 1), (13, 1), (13, 2), (17, 1), (19, 1), (19, 2), (23, 1), (23, 2), (23, 3), (29, 1), (31, 1)]
private theorem checkC_0 : checkBlk 2 kC_0 = true := by rfl
private def kC_1 : List (ℕ × ℕ) := [(31, 2), (31, 3), (37, 1), (37, 2), (41, 1), (43, 1), (43, 2), (47, 1), (47, 2), (47, 3), (53, 1), (53, 2), (53, 3), (59, 1), (61, 1), (61, 2)]
private theorem checkC_1 : checkBlk 18 kC_1 = true := by rfl
private def kC_2 : List (ℕ × ℕ) := [(61, 3), (67, 1), (67, 2), (71, 1), (73, 1), (73, 2), (73, 3), (79, 1), (79, 2), (83, 1), (83, 2), (83, 3), (89, 1), (89, 2), (89, 3), (61, 9)]
private theorem checkC_2 : checkBlk 34 kC_2 = true := by rfl
private def kC_3 : List (ℕ × ℕ) := [(97, 1), (97, 2), (101, 1), (103, 1), (103, 2), (107, 1), (109, 1), (109, 2), (113, 1), (113, 2), (113, 3), (109, 4), (107, 5), (113, 4), (107, 6), (127, 1)]
private theorem checkC_3 : checkBlk 50 kC_3 = true := by rfl
private def kC_4 : List (ℕ × ℕ) := [(127, 2), (131, 1), (131, 2), (131, 3), (137, 1), (139, 1), (139, 2), (139, 3), (131, 5), (137, 4), (149, 1), (151, 1), (151, 2), (151, 3), (157, 1), (157, 2)]
private theorem checkC_4 : checkBlk 66 kC_4 = true := by rfl
private def kC_5 : List (ℕ × ℕ) := [(157, 3), (163, 1), (163, 2), (167, 1), (167, 2), (167, 3), (173, 1), (173, 2), (173, 3), (179, 1), (181, 1), (181, 2), (181, 3), (173, 5), (179, 4), (191, 1)]
private theorem checkC_5 : checkBlk 82 kC_5 = true := by rfl
private def kC_6 : List (ℕ × ℕ) := [(193, 1), (193, 2), (197, 1), (199, 1), (199, 2), (199, 3), (191, 5), (197, 4), (199, 4), (211, 1), (211, 2), (211, 3), (199, 6), (193, 7), (211, 4), (223, 1)]
private theorem checkC_6 : checkBlk 98 kC_6 = true := by rfl
private def kC_7 : List (ℕ × ℕ) := [(223, 2), (227, 1), (229, 1), (229, 2), (233, 1), (233, 2), (233, 3), (239, 1), (241, 1), (241, 2), (241, 3), (233, 5), (239, 4), (251, 1), (251, 2), (251, 3)]
private theorem checkC_7 : checkBlk 114 kC_7 = true := by rfl
private def kC_8 : List (ℕ × ℕ) := [(257, 1), (257, 2), (257, 3), (263, 1), (263, 2), (263, 3), (269, 1), (271, 1), (271, 2), (271, 3), (277, 1), (277, 2), (281, 1), (283, 1), (283, 2), (283, 3)]
private theorem checkC_8 : checkBlk 130 kC_8 = true := by rfl
private def kC_9 : List (ℕ × ℕ) := [(271, 6), (281, 4), (293, 1), (293, 2), (293, 3), (281, 6), (283, 6), (293, 4), (271, 9), (307, 1), (307, 2), (311, 1), (313, 1), (313, 2), (317, 1), (317, 2)]
private theorem checkC_9 : checkBlk 146 kC_9 = true := by rfl
private def kC_10 : List (ℕ × ℕ) := [(317, 3), (313, 4), (311, 5), (317, 4), (311, 6), (331, 1), (331, 2), (331, 3), (337, 1), (337, 2), (337, 3), (317, 7), (331, 5), (347, 1), (349, 1), (349, 2)]
private theorem checkC_10 : checkBlk 162 kC_10 = true := by rfl
private def kC_11 : List (ℕ × ℕ) := [(353, 1), (353, 2), (353, 3), (359, 1), (359, 2), (359, 3), (347, 6), (367, 1), (367, 2), (367, 3), (373, 1), (373, 2), (373, 3), (379, 1), (379, 2), (383, 1)]
private theorem checkC_11 : checkBlk 178 kC_11 = true := by rfl
private def kC_12 : List (ℕ × ℕ) := [(383, 2), (383, 3), (389, 1), (389, 2), (389, 3), (271, 11), (397, 1), (397, 2), (401, 1), (401, 2), (401, 3), (397, 4), (409, 1), (409, 2), (409, 3), (401, 5)]
private theorem checkC_12 : checkBlk 194 kC_12 = true := by rfl
private def kC_13 : List (ℕ × ℕ) := [(383, 9), (419, 1), (421, 1), (421, 2), (421, 3), (409, 6), (419, 4), (431, 1), (433, 1), (433, 2), (433, 3), (439, 1), (439, 2), (443, 1), (443, 2), (443, 3)]
private theorem checkC_13 : checkBlk 210 kC_13 = true := by rfl
private def kC_14 : List (ℕ × ℕ) := [(449, 1), (449, 2), (449, 3), (421, 9), (457, 1), (457, 2), (461, 1), (463, 1), (463, 2), (467, 1), (467, 2), (467, 3), (463, 4), (461, 5), (467, 4), (479, 1)]
private theorem checkC_14 : checkBlk 226 kC_14 = true := by rfl
private def kC_15 : List (ℕ × ℕ) := [(479, 2), (479, 3), (467, 6), (487, 1), (487, 2), (491, 1), (491, 2), (491, 3), (487, 4), (499, 1), (499, 2), (503, 1), (503, 2), (503, 3), (509, 1), (509, 2)]
private theorem checkC_15 : checkBlk 242 kC_15 = true := by rfl
private def kC_16 : List (ℕ × ℕ) := [(509, 3), (461, 10), (503, 5), (509, 4), (521, 1), (523, 1), (523, 2), (523, 3), (503, 7), (521, 4), (523, 4), (521, 5), (523, 5), (521, 6), (541, 1), (541, 2)]
private theorem checkC_16 : checkBlk 258 kC_16 = true := by rfl
private def kC_17 : List (ℕ × ℕ) := [(541, 3), (547, 1), (547, 2), (547, 3), (523, 8), (541, 5), (557, 1), (557, 2), (557, 3), (563, 1), (563, 2), (563, 3), (569, 1), (571, 1), (571, 2), (571, 3)]
private theorem checkC_17 : checkBlk 274 kC_17 = true := by rfl
private def kC_18 : List (ℕ × ℕ) := [(577, 1), (577, 2), (577, 3), (569, 5), (571, 5), (587, 1), (587, 2), (587, 3), (593, 1), (593, 2), (593, 3)]
private theorem checkC_18 : checkBlk 290 kC_18 = true := by rfl

end OEIS_A303934_H1

theorem OMA.solution : OMA.R_oeis_a303934_R1.H1 := by
  intro n hn h1
  by_cases h_0_18 : n ≤ 161
  · by_cases h_0_9 : n ≤ 81
    · by_cases h_0_4 : n ≤ 49
      · by_cases h_0_2 : n ≤ 33
        · by_cases h_0_1 : n ≤ 17
          · have hlen : n - 2 < OEIS_A303934_H1.kC_0.length := by
              change n - 2 < 16; omega
            have hchk := OEIS_A303934_H1.checkBlk_sound 2 _ OEIS_A303934_H1.checkC_0 (n - 2) hlen
            rw [show 2 + (n - 2) = n by omega] at hchk
            exact OEIS_A303934_H1.checkWit_sound hchk
          · have hlen : n - 18 < OEIS_A303934_H1.kC_1.length := by
              change n - 18 < 16; omega
            have hchk := OEIS_A303934_H1.checkBlk_sound 18 _ OEIS_A303934_H1.checkC_1 (n - 18) hlen
            rw [show 18 + (n - 18) = n by omega] at hchk
            exact OEIS_A303934_H1.checkWit_sound hchk
        · have hlen : n - 34 < OEIS_A303934_H1.kC_2.length := by
            change n - 34 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 34 _ OEIS_A303934_H1.checkC_2 (n - 34) hlen
          rw [show 34 + (n - 34) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
      · by_cases h_3_4 : n ≤ 65
        · have hlen : n - 50 < OEIS_A303934_H1.kC_3.length := by
            change n - 50 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 50 _ OEIS_A303934_H1.checkC_3 (n - 50) hlen
          rw [show 50 + (n - 50) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
        · have hlen : n - 66 < OEIS_A303934_H1.kC_4.length := by
            change n - 66 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 66 _ OEIS_A303934_H1.checkC_4 (n - 66) hlen
          rw [show 66 + (n - 66) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
    · by_cases h_5_9 : n ≤ 129
      · by_cases h_5_7 : n ≤ 113
        · by_cases h_5_6 : n ≤ 97
          · have hlen : n - 82 < OEIS_A303934_H1.kC_5.length := by
              change n - 82 < 16; omega
            have hchk := OEIS_A303934_H1.checkBlk_sound 82 _ OEIS_A303934_H1.checkC_5 (n - 82) hlen
            rw [show 82 + (n - 82) = n by omega] at hchk
            exact OEIS_A303934_H1.checkWit_sound hchk
          · have hlen : n - 98 < OEIS_A303934_H1.kC_6.length := by
              change n - 98 < 16; omega
            have hchk := OEIS_A303934_H1.checkBlk_sound 98 _ OEIS_A303934_H1.checkC_6 (n - 98) hlen
            rw [show 98 + (n - 98) = n by omega] at hchk
            exact OEIS_A303934_H1.checkWit_sound hchk
        · have hlen : n - 114 < OEIS_A303934_H1.kC_7.length := by
            change n - 114 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 114 _ OEIS_A303934_H1.checkC_7 (n - 114) hlen
          rw [show 114 + (n - 114) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
      · by_cases h_8_9 : n ≤ 145
        · have hlen : n - 130 < OEIS_A303934_H1.kC_8.length := by
            change n - 130 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 130 _ OEIS_A303934_H1.checkC_8 (n - 130) hlen
          rw [show 130 + (n - 130) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
        · have hlen : n - 146 < OEIS_A303934_H1.kC_9.length := by
            change n - 146 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 146 _ OEIS_A303934_H1.checkC_9 (n - 146) hlen
          rw [show 146 + (n - 146) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
  · by_cases h_10_18 : n ≤ 241
    · by_cases h_10_14 : n ≤ 209
      · by_cases h_10_12 : n ≤ 193
        · by_cases h_10_11 : n ≤ 177
          · have hlen : n - 162 < OEIS_A303934_H1.kC_10.length := by
              change n - 162 < 16; omega
            have hchk := OEIS_A303934_H1.checkBlk_sound 162 _ OEIS_A303934_H1.checkC_10 (n - 162) hlen
            rw [show 162 + (n - 162) = n by omega] at hchk
            exact OEIS_A303934_H1.checkWit_sound hchk
          · have hlen : n - 178 < OEIS_A303934_H1.kC_11.length := by
              change n - 178 < 16; omega
            have hchk := OEIS_A303934_H1.checkBlk_sound 178 _ OEIS_A303934_H1.checkC_11 (n - 178) hlen
            rw [show 178 + (n - 178) = n by omega] at hchk
            exact OEIS_A303934_H1.checkWit_sound hchk
        · have hlen : n - 194 < OEIS_A303934_H1.kC_12.length := by
            change n - 194 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 194 _ OEIS_A303934_H1.checkC_12 (n - 194) hlen
          rw [show 194 + (n - 194) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
      · by_cases h_13_14 : n ≤ 225
        · have hlen : n - 210 < OEIS_A303934_H1.kC_13.length := by
            change n - 210 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 210 _ OEIS_A303934_H1.checkC_13 (n - 210) hlen
          rw [show 210 + (n - 210) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
        · have hlen : n - 226 < OEIS_A303934_H1.kC_14.length := by
            change n - 226 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 226 _ OEIS_A303934_H1.checkC_14 (n - 226) hlen
          rw [show 226 + (n - 226) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
    · by_cases h_15_18 : n ≤ 273
      · by_cases h_15_16 : n ≤ 257
        · have hlen : n - 242 < OEIS_A303934_H1.kC_15.length := by
            change n - 242 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 242 _ OEIS_A303934_H1.checkC_15 (n - 242) hlen
          rw [show 242 + (n - 242) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
        · have hlen : n - 258 < OEIS_A303934_H1.kC_16.length := by
            change n - 258 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 258 _ OEIS_A303934_H1.checkC_16 (n - 258) hlen
          rw [show 258 + (n - 258) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
      · by_cases h_17_18 : n ≤ 289
        · have hlen : n - 274 < OEIS_A303934_H1.kC_17.length := by
            change n - 274 < 16; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 274 _ OEIS_A303934_H1.checkC_17 (n - 274) hlen
          rw [show 274 + (n - 274) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
        · have hlen : n - 290 < OEIS_A303934_H1.kC_18.length := by
            change n - 290 < 11; omega
          have hchk := OEIS_A303934_H1.checkBlk_sound 290 _ OEIS_A303934_H1.checkC_18 (n - 290) hlen
          rw [show 290 + (n - 290) = n by omega] at hchk
          exact OEIS_A303934_H1.checkWit_sound hchk
