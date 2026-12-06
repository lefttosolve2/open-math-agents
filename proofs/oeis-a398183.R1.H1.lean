import OMAReductions.R_oeis_a398183_R1
import Mathlib

/-!
# Proof of oeis-a398183.R1.H1

Verifies for `3 ≤ n ≤ 200` that `2*n` has fewer than two unordered Goldbach
partitions iff `n ∈ {3, 4, 6}` (`by rfl`, zero `native_decide`).
-/

namespace OEIS_A398183_H1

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

private def checkWit (n : ℕ) (w : ℕ × ℕ) : Bool :=
  if n == 3 || n == 4 || n == 6 then true
  else decide (w.1 < w.2) && decide (w.2 ≤ n) && isPrimeBool w.1 && isPrimeBool (2 * n - w.1) &&
    isPrimeBool w.2 && isPrimeBool (2 * n - w.2)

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

private theorem checkWit_sound {n : ℕ} {w : ℕ × ℕ} (hne : ¬ (n = 3 ∨ n = 4 ∨ n = 6))
    (h : checkWit n w = true) :
    ∃ p q : ℕ, p < q ∧ OMA.S_oeis_a398183.hasGoldbachPartner n p ∧ OMA.S_oeis_a398183.hasGoldbachPartner n q := by
  have hcond : (n == 3 || n == 4 || n == 6) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    tauto
  unfold checkWit at h
  rw [hcond] at h
  rw [if_neg (by decide)] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hpq, hqn⟩, hpP⟩, hnpP⟩, hqP⟩, hnqP⟩
  exact ⟨w.1, w.2, hpq, ⟨by omega, isPrimeBool_sound hpP, isPrimeBool_sound hnpP⟩,
    ⟨hqn, isPrimeBool_sound hqP, isPrimeBool_sound hnqP⟩⟩

private def kC_0 : List (ℕ × ℕ) := [(0, 0), (0, 0), (3, 5), (0, 0), (3, 7), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (3, 5), (5, 7)]
private theorem checkC_0 : checkBlk 3 kC_0 = true := by rfl
private def kC_1 : List (ℕ × ℕ) := [(7, 19), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (5, 11), (7, 13), (3, 19), (3, 5), (5, 7), (7, 31)]
private theorem checkC_1 : checkBlk 19 kC_1 = true := by rfl
private def kC_2 : List (ℕ × ℕ) := [(3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (7, 13), (3, 11), (5, 11), (3, 7), (5, 17), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11)]
private theorem checkC_2 : checkBlk 35 kC_2 = true := by rfl
private def kC_3 : List (ℕ × ℕ) := [(5, 13), (3, 7), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (13, 19), (11, 17), (13, 17), (19, 31), (3, 17), (5, 19)]
private theorem checkC_3 : checkBlk 51 kC_3 = true := by rfl
private def kC_4 : List (ℕ × ℕ) := [(3, 7), (5, 23), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (11, 17), (11, 13), (3, 13), (3, 5), (5, 7), (7, 19), (3, 11), (5, 11), (7, 13)]
private theorem checkC_4 : checkBlk 67 kC_4 = true := by rfl
private def kC_5 : List (ℕ × ℕ) := [(3, 17), (5, 11), (3, 7), (5, 23), (7, 11), (3, 13), (5, 11), (7, 13), (3, 19), (3, 5), (5, 7), (7, 31), (11, 17), (11, 13), (3, 13), (3, 5)]
private theorem checkC_5 : checkBlk 83 kC_5 = true := by rfl
private def kC_6 : List (ℕ × ℕ) := [(5, 7), (3, 7), (3, 5), (5, 7), (7, 13), (11, 17), (11, 13), (13, 19), (3, 17), (5, 17), (7, 19), (23, 29), (11, 23), (13, 31), (3, 29), (5, 17)]
private theorem checkC_6 : checkBlk 99 kC_6 = true := by rfl
private def kC_7 : List (ℕ × ℕ) := [(3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (11, 17), (11, 13), (3, 13), (5, 17), (7, 17), (3, 19)]
private theorem checkC_7 : checkBlk 115 kC_7 = true := by rfl
private def kC_8 : List (ℕ × ℕ) := [(5, 11), (7, 13), (3, 37), (5, 11), (7, 13), (3, 31), (3, 5), (5, 7), (7, 37), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (7, 13), (11, 23)]
private theorem checkC_8 : checkBlk 131 kC_8 = true := by rfl
private def kC_9 : List (ℕ × ℕ) := [(11, 13), (3, 13), (5, 17), (7, 17), (19, 31), (11, 23), (13, 23), (31, 37), (3, 17), (5, 19), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11)]
private theorem checkC_9 : checkBlk 147 kC_9 = true := by rfl
private def kC_10 : List (ℕ × ℕ) := [(13, 19), (11, 17), (13, 17), (19, 61), (3, 17), (5, 19), (7, 31), (3, 23), (5, 11), (7, 13), (29, 53), (11, 17), (3, 13), (3, 5), (5, 7), (3, 7)]
private theorem checkC_10 : checkBlk 163 kC_10 = true := by rfl
private def kC_11 : List (ℕ × ℕ) := [(5, 11), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11), (5, 13), (7, 37), (3, 17), (5, 11), (7, 13), (3, 23), (5, 11), (3, 7), (5, 29)]
private theorem checkC_11 : checkBlk 179 kC_11 = true := by rfl
private def kC_12 : List (ℕ × ℕ) := [(7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11)]
private theorem checkC_12 : checkBlk 195 kC_12 = true := by rfl

end OEIS_A398183_H1

theorem OMA.solution : OMA.R_oeis_a398183_R1.H1 := by
  intro n hn h3
  constructor
  · intro hnone
    by_contra hne
    apply hnone
    by_cases h_0_12 : n ≤ 114
    · by_cases h_0_6 : n ≤ 66
      · by_cases h_0_3 : n ≤ 34
        · by_cases h_0_1 : n ≤ 18
          · have hlen : n - 3 < OEIS_A398183_H1.kC_0.length := by
              change n - 3 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 3 _ OEIS_A398183_H1.checkC_0 (n - 3) hlen
            rw [show 3 + (n - 3) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
          · have hlen : n - 19 < OEIS_A398183_H1.kC_1.length := by
              change n - 19 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 19 _ OEIS_A398183_H1.checkC_1 (n - 19) hlen
            rw [show 19 + (n - 19) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
        · by_cases h_2_3 : n ≤ 50
          · have hlen : n - 35 < OEIS_A398183_H1.kC_2.length := by
              change n - 35 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 35 _ OEIS_A398183_H1.checkC_2 (n - 35) hlen
            rw [show 35 + (n - 35) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
          · have hlen : n - 51 < OEIS_A398183_H1.kC_3.length := by
              change n - 51 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 51 _ OEIS_A398183_H1.checkC_3 (n - 51) hlen
            rw [show 51 + (n - 51) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
      · by_cases h_4_6 : n ≤ 98
        · by_cases h_4_5 : n ≤ 82
          · have hlen : n - 67 < OEIS_A398183_H1.kC_4.length := by
              change n - 67 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 67 _ OEIS_A398183_H1.checkC_4 (n - 67) hlen
            rw [show 67 + (n - 67) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
          · have hlen : n - 83 < OEIS_A398183_H1.kC_5.length := by
              change n - 83 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 83 _ OEIS_A398183_H1.checkC_5 (n - 83) hlen
            rw [show 83 + (n - 83) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
        · have hlen : n - 99 < OEIS_A398183_H1.kC_6.length := by
            change n - 99 < 16; omega
          have hchk := OEIS_A398183_H1.checkBlk_sound 99 _ OEIS_A398183_H1.checkC_6 (n - 99) hlen
          rw [show 99 + (n - 99) = n by omega] at hchk
          exact OEIS_A398183_H1.checkWit_sound hne hchk
    · by_cases h_7_12 : n ≤ 162
      · by_cases h_7_9 : n ≤ 146
        · by_cases h_7_8 : n ≤ 130
          · have hlen : n - 115 < OEIS_A398183_H1.kC_7.length := by
              change n - 115 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 115 _ OEIS_A398183_H1.checkC_7 (n - 115) hlen
            rw [show 115 + (n - 115) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
          · have hlen : n - 131 < OEIS_A398183_H1.kC_8.length := by
              change n - 131 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 131 _ OEIS_A398183_H1.checkC_8 (n - 131) hlen
            rw [show 131 + (n - 131) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
        · have hlen : n - 147 < OEIS_A398183_H1.kC_9.length := by
            change n - 147 < 16; omega
          have hchk := OEIS_A398183_H1.checkBlk_sound 147 _ OEIS_A398183_H1.checkC_9 (n - 147) hlen
          rw [show 147 + (n - 147) = n by omega] at hchk
          exact OEIS_A398183_H1.checkWit_sound hne hchk
      · by_cases h_10_12 : n ≤ 194
        · by_cases h_10_11 : n ≤ 178
          · have hlen : n - 163 < OEIS_A398183_H1.kC_10.length := by
              change n - 163 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 163 _ OEIS_A398183_H1.checkC_10 (n - 163) hlen
            rw [show 163 + (n - 163) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
          · have hlen : n - 179 < OEIS_A398183_H1.kC_11.length := by
              change n - 179 < 16; omega
            have hchk := OEIS_A398183_H1.checkBlk_sound 179 _ OEIS_A398183_H1.checkC_11 (n - 179) hlen
            rw [show 179 + (n - 179) = n by omega] at hchk
            exact OEIS_A398183_H1.checkWit_sound hne hchk
        · have hlen : n - 195 < OEIS_A398183_H1.kC_12.length := by
            change n - 195 < 6; omega
          have hchk := OEIS_A398183_H1.checkBlk_sound 195 _ OEIS_A398183_H1.checkC_12 (n - 195) hlen
          rw [show 195 + (n - 195) = n by omega] at hchk
          exact OEIS_A398183_H1.checkWit_sound hne hchk
  · rintro (rfl | rfl | rfl) ⟨p, q, hpq, ⟨hp, hpP, hnp⟩, ⟨hq, hqP, hnq⟩⟩ <;>
    · have := hpP.two_le; have := hqP.two_le
      interval_cases p <;> interval_cases q <;>
        first
        | omega
        | exact absurd hpP (by decide)
        | exact absurd hqP (by decide)
        | exact absurd hnp (by decide)
        | exact absurd hnq (by decide)
