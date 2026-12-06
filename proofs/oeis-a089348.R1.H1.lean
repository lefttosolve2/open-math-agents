import OMAReductions.R_oeis_a089348_R1
import Mathlib

/-!
# Proof of oeis-a089348.R1.H1

Proves `a n < 10 * n ^ 2 + 1` for all `2 < n ≤ 3000` by exhibiting for each `n` a positive
witness `k < n` with `10 * k * n + 1` prime via `6k±1` trial division (`by rfl`, zero
`native_decide`).
-/

namespace OEIS_A089348_H1

open OMA.S_oeis_a089348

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
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 50)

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
    have hnd_s := noDiv6_sound n 5 50 (by omega) (by omega) hnd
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

private def checkWit (n k : ℕ) : Bool :=
  decide (0 < k) && decide (k < n) && isPrimeBool (10 * k * n + 1)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => checkWit start k && checkBlk (start + 1) ks

private theorem checkBlk_sound (start : ℕ) (ks : List ℕ) (h : checkBlk start ks = true) :
    ∀ i (hi : i < ks.length), checkWit (start + i) ks[i] = true := by
  induction ks generalizing start with
  | nil => intro i hi; simp at hi
  | cons k rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n k : ℕ} (h : checkWit n k = true) : a n < 10 * n ^ 2 + 1 := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hkpos, hklt⟩, hp⟩ := h
  have hpr : (10 * k * n + 1).Prime := isPrimeBool_sound hp
  have hle : a n ≤ 10 * k * n + 1 := Nat.sInf_le ⟨hpr, k, hkpos, rfl⟩
  have hlt : 10 * k * n + 1 < 10 * n ^ 2 + 1 := by nlinarith
  omega

private def kC_0 : List ℕ := [1, 1, 2, 1, 1, 3, 2, 1, 3, 2, 1, 2, 1, 4, 6, 1]
private def kC_1 : List ℕ := [1, 2, 1, 3, 2, 1, 1, 2, 1, 1, 5, 2, 1, 2, 1, 3]
private def kC_2 : List ℕ := [2, 5, 4, 2, 3, 1, 2, 1, 1, 2, 4, 1, 2, 7, 1, 6]
private def kC_3 : List ℕ := [2, 1, 2, 1, 6, 5, 1, 3, 2, 1, 3, 3, 1, 1, 2, 1]
private def kC_4 : List ℕ := [3, 2, 1, 1, 3, 3, 9, 2, 1, 1, 3, 3, 3, 2, 1, 1]
private def kC_5 : List ℕ := [14, 3, 3, 2, 2, 1, 3, 2, 1, 6, 2, 1, 2, 5, 1, 6]
private def kC_6 : List ℕ := [1, 3, 5, 1, 1, 2, 1, 1, 2, 2, 1, 3, 2, 3, 3, 2]
private def kC_7 : List ℕ := [1, 5, 1, 1, 2, 1, 3, 2, 1, 7, 9, 2, 4, 6, 1, 1]
private def kC_8 : List ℕ := [2, 1, 7, 3, 3, 1, 2, 1, 9, 2, 3, 3, 2, 6, 1, 6]
private def kC_9 : List ℕ := [1, 1, 5, 2, 1, 2, 1, 3, 3, 2, 1, 5, 2, 1, 2, 1]
private def kC_10 : List ℕ := [4, 8, 2, 7, 3, 2, 4, 3, 4, 1, 2, 1, 4, 3, 2, 4]
private def kC_11 : List ℕ := [2, 1, 1, 8, 1, 3, 2, 1, 1, 2, 4, 1, 2, 4, 1, 2]
private def kC_12 : List ℕ := [1, 3, 5, 5, 6, 2, 1, 4, 3, 3, 3, 5, 3, 1, 3, 2]
private def kC_13 : List ℕ := [1, 2, 1, 1, 3, 1, 4, 11, 3, 7, 2, 1, 3, 2, 1, 3]
private def kC_14 : List ℕ := [5, 1, 3, 8, 1, 3, 3, 1, 1, 2, 1, 1, 6, 2, 1, 5]
private def kC_15 : List ℕ := [2, 1, 3, 5, 3, 5, 5, 9, 2, 1, 1, 2, 1, 3, 9, 3]
private def kC_16 : List ℕ := [1, 5, 6, 1, 2, 2, 3, 15, 1, 9, 2, 3, 1, 2, 1, 1]
private def kC_17 : List ℕ := [2, 2, 3, 5, 1, 1, 3, 2, 4, 3, 1, 1, 2, 3, 6, 2]
private def kC_18 : List ℕ := [2, 3, 2, 2, 4, 6, 1, 3, 2, 1, 1, 5, 3, 1, 2, 1]
private def kC_19 : List ℕ := [4, 3, 5, 4, 2, 1, 3, 3, 2, 4, 3, 1, 1, 3, 2, 1]
private def kC_20 : List ℕ := [6, 2, 1, 2, 1, 4, 2, 1, 3, 8, 1, 15, 2, 1, 1, 2]
private def kC_21 : List ℕ := [1, 7, 8, 2, 4, 3, 7, 1, 5, 2, 1, 2, 1, 4, 9, 1]
private def kC_22 : List ℕ := [3, 2, 1, 1, 3, 4, 3, 3, 1, 4, 5, 2, 1, 5, 1, 1]
private def kC_23 : List ℕ := [3, 3, 6, 2, 3, 1, 2, 2, 4, 5, 2, 1, 3, 2, 1, 5]
private def kC_24 : List ℕ := [2, 1, 8, 3, 1, 2, 1, 3, 2, 5, 4, 3, 3, 1, 5, 1]
private def kC_25 : List ℕ := [6, 2, 1, 9, 3, 2, 1, 3, 1, 4, 3, 3, 3, 9, 3, 3]
private def kC_26 : List ℕ := [8, 1, 1, 5, 1, 1, 2, 1, 1, 3, 2, 6, 9, 2, 4, 2]
private def kC_27 : List ℕ := [4, 6, 2, 2, 1, 8, 2, 1, 2, 1, 1, 3, 2, 1, 11, 2]
private def kC_28 : List ℕ := [4, 2, 3, 6, 5, 1, 3, 2, 1, 4, 2, 1, 4, 2, 1, 6]
private def kC_29 : List ℕ := [2, 6, 1, 6, 2, 1, 2, 3, 1, 2, 4, 3, 8, 1, 3, 3]
private def kC_30 : List ℕ := [1, 13, 3, 1, 1, 8, 2, 6, 3, 4, 1, 3, 1, 4, 2, 6]
private def kC_31 : List ℕ := [4, 11, 1, 1, 2, 3, 1, 5, 2, 1, 2, 1, 3, 3, 3, 6]
private def kC_32 : List ℕ := [2, 2, 1, 3, 5, 3, 8, 3, 1, 9, 2, 1, 9, 1, 6, 2]
private def kC_33 : List ℕ := [7, 9, 3, 5, 1, 5, 3, 1, 2, 4, 3, 9, 1, 1, 11, 3]
private def kC_34 : List ℕ := [1, 12, 4, 1, 5, 1, 1, 5, 3, 7, 5, 1, 1, 5, 3, 4]
private def kC_35 : List ℕ := [2, 1, 1, 2, 3, 3, 6, 1, 1, 9, 3, 1, 5, 4, 4, 3]
private def kC_36 : List ℕ := [1, 1, 2, 1, 3, 2, 1, 1, 6, 1, 4, 2, 2, 3, 3, 4]
private def kC_37 : List ℕ := [3, 3, 2, 1, 2, 4, 1, 2, 4, 3, 2, 3, 3, 2, 1, 1]
private def kC_38 : List ℕ := [11, 1, 1, 2, 1, 3, 5, 3, 7, 2, 1, 1, 3, 6, 6, 6]
private def kC_39 : List ℕ := [1, 4, 8, 1, 1, 2, 4, 7, 3, 1, 9, 3, 2, 4, 2, 1]
private def kC_40 : List ℕ := [10, 8, 1, 3, 2, 1, 1, 2, 3, 1, 6, 4, 1, 2, 1, 1]
private def kC_41 : List ℕ := [6, 3, 7, 2, 3, 4, 6, 1, 3, 8, 1, 1, 2, 2, 4, 9]
private def kC_42 : List ℕ := [5, 1, 5, 1, 1, 6, 3, 4, 9, 1, 3, 2, 1, 3, 2, 5]
private def kC_43 : List ℕ := [1, 2, 5, 6, 2, 1, 1, 11, 1, 1, 3, 3, 6, 2, 4, 9]
private def kC_44 : List ℕ := [3, 5, 10, 9, 2, 1, 3, 2, 1, 2, 2, 7, 5, 2, 1, 3]
private def kC_45 : List ℕ := [2, 4, 3, 7, 7, 2, 3, 4, 2, 1, 1, 6, 1, 7, 2, 5]
private def kC_46 : List ℕ := [3, 9, 1, 7, 3, 4, 1, 3, 4, 1, 8, 3, 3, 6, 2, 1]
private def kC_47 : List ℕ := [2, 1, 12, 2, 1, 7, 9, 1, 7, 3, 7, 12, 3, 1, 1, 2]
private def kC_48 : List ℕ := [3, 4, 2, 1, 3, 8, 2, 4, 2, 2, 3, 2, 2, 1, 5, 3]
private def kC_49 : List ℕ := [4, 2, 3, 1, 5, 3, 4, 2, 1, 7, 3, 5, 3, 2, 1, 3]
private def kC_50 : List ℕ := [2, 3, 3, 3, 2, 1, 6, 1, 1, 12, 3, 3, 2, 1, 1, 2]
private def kC_51 : List ℕ := [1, 4, 2, 1, 1, 2, 7, 3, 5, 2, 1, 6, 1, 6, 2, 8]
private def kC_52 : List ℕ := [6, 5, 2, 4, 3, 4, 4, 3, 1, 3, 2, 1, 3, 11, 2, 1]
private def kC_53 : List ℕ := [2, 1, 9, 3, 5, 6, 6, 1, 3, 3, 5, 6, 5, 1, 3, 2]
private def kC_54 : List ℕ := [2, 1, 5, 2, 4, 3, 1, 1, 3, 1, 4, 8, 2, 4, 3, 1]
private def kC_55 : List ℕ := [1, 2, 4, 1, 5, 2, 12, 3, 3, 15, 5, 1, 1, 2, 1, 6]
private def kC_56 : List ℕ := [2, 1, 1, 2, 2, 1, 11, 2, 3, 3, 1, 6, 12, 3, 9, 8]
private def kC_57 : List ℕ := [1, 1, 2, 1, 4, 2, 3, 1, 2, 1, 3, 2, 2, 1, 5, 3]
private def kC_58 : List ℕ := [1, 3, 2, 1, 2, 3, 1, 5, 1, 3, 5, 1, 1, 8, 3, 1]
private def kC_59 : List ℕ := [3, 7, 1, 2, 1, 1, 3, 2, 1, 2, 2, 4, 2, 1, 7, 8]
private def kC_60 : List ℕ := [1, 3, 2, 1, 12, 9, 2, 3, 2, 1, 3, 3, 2, 4, 2, 1]
private def kC_61 : List ℕ := [1, 3, 1, 6, 2, 2, 1, 3, 1, 3, 3, 1, 7, 2, 1, 1]
private def kC_62 : List ℕ := [3, 3, 15, 2, 7, 7, 2, 5, 3, 11, 2, 1, 3, 2, 1, 2]
private def kC_63 : List ℕ := [1, 7, 2, 1, 1, 6, 2, 1, 5, 4, 1, 2, 5, 4, 9, 2]
private def kC_64 : List ℕ := [1, 3, 3, 1, 3, 1, 1, 2, 3, 3, 20, 4, 1, 6, 3, 4]
private def kC_65 : List ℕ := [6, 3, 4, 2, 7, 7, 2, 1, 3, 12, 1, 6, 2, 2, 4, 3]
private def kC_66 : List ℕ := [3, 1, 2, 5, 1, 5, 1, 3, 2, 5, 1, 2, 1, 7, 3, 2]
private def kC_67 : List ℕ := [3, 2, 1, 1, 3, 2, 18, 5, 1, 9, 2, 1, 3, 5, 1, 9]
private def kC_68 : List ℕ := [2, 2, 4, 2, 4, 6, 3, 2, 3, 5, 4, 7, 3, 5, 3, 3]
private def kC_69 : List ℕ := [1, 9, 6, 3, 3, 6, 1, 6, 11, 1, 1, 5, 2, 3, 6, 2]
private def kC_70 : List ℕ := [13, 2, 1, 1, 2, 4, 3, 5, 1, 1, 8, 4, 1, 2, 2, 3]
private def kC_71 : List ℕ := [3, 7, 1, 3, 2, 13, 2, 2, 1, 2, 1, 3, 2, 2, 3, 2]
private def kC_72 : List ℕ := [1, 10, 11, 5, 7, 2, 4, 1, 5, 9, 4, 2, 4, 1, 5, 1]
private def kC_73 : List ℕ := [7, 5, 1, 3, 3, 3, 3, 2, 2, 1, 5, 1, 1, 3, 14, 4]
private def kC_74 : List ℕ := [2, 2, 3, 2, 3, 4, 5, 1, 3, 6, 1, 1, 2, 2, 1, 3]
private def kC_75 : List ℕ := [2, 1, 3, 2, 1, 3, 2, 1, 6, 4, 9, 2, 3, 1, 20, 3]
private def kC_76 : List ℕ := [3, 5, 1, 10, 3, 1, 1, 3, 4, 1, 3, 1, 3, 8, 5, 3]
private def kC_77 : List ℕ := [5, 6, 4, 8, 1, 1, 2, 1, 7, 3, 1, 6, 5, 3, 1, 3]
private def kC_78 : List ℕ := [1, 3, 3, 1, 9, 2, 5, 4, 6, 1, 1, 3, 2, 1, 2, 2]
private def kC_79 : List ℕ := [1, 6, 11, 18, 6, 1, 9, 6, 4, 3, 2, 1, 1, 2, 2, 1]
private def kC_80 : List ℕ := [5, 1, 6, 5, 2, 4, 3, 2, 1, 2, 3, 1, 3, 6, 9, 5]
private def kC_81 : List ℕ := [2, 1, 2, 2, 4, 6, 4, 3, 2, 2, 4, 3, 5, 1, 2, 4]
private def kC_82 : List ℕ := [1, 2, 1, 3, 5, 6, 3, 8, 11, 1, 2, 5, 6, 2, 1, 3]
private def kC_83 : List ℕ := [6, 2, 1, 2, 2, 4, 3, 1, 6, 2, 1, 1, 2, 1, 1, 2]
private def kC_84 : List ℕ := [4, 9, 2, 4, 3, 5, 2, 7, 5, 5, 6, 5, 1, 3, 8, 2]
private def kC_85 : List ℕ := [4, 2, 4, 7, 3, 1, 1, 5, 1, 1, 8, 2, 1, 3, 2, 1]
private def kC_86 : List ℕ := [2, 4, 7, 15, 1, 1, 2, 4, 3, 3, 6, 1, 17, 1, 1, 6]
private def kC_87 : List ℕ := [2, 6, 2, 2, 7, 2, 1, 3, 6, 2, 1, 3, 1, 1, 2, 2]
private def kC_88 : List ℕ := [3, 9, 3, 7, 3, 6, 4, 5, 3, 6, 14, 1, 4, 8, 1, 4]
private def kC_89 : List ℕ := [2, 1, 12, 3, 2, 1, 2, 1, 3, 6, 7, 12, 6, 1, 1, 3]
private def kC_90 : List ℕ := [1, 3, 2, 1, 3, 2, 9, 7, 2, 6, 3, 5, 1, 1, 3, 4]
private def kC_91 : List ℕ := [1, 2, 2, 1, 3, 7, 3, 6, 5, 3, 3, 2, 3, 6, 1, 1]
private def kC_92 : List ℕ := [2, 3, 1, 6, 2, 6, 5, 1, 1, 5, 1, 4, 2, 2, 1, 3]
private def kC_93 : List ℕ := [5, 6, 9, 2, 1, 2, 6, 4, 3, 6, 4, 3, 1, 3, 8, 1]
private def kC_94 : List ℕ := [7, 2, 1, 1, 18, 1, 1, 6, 4, 1, 2, 3, 4, 5, 3, 7]
private def kC_95 : List ℕ := [3, 1, 3, 8, 1, 3, 8, 6, 7, 6, 1, 3, 3, 1, 6, 3]
private def kC_96 : List ℕ := [1, 1, 6, 2, 6, 2, 1, 1, 2, 3, 3, 6, 1, 4, 3, 1]
private def kC_97 : List ℕ := [1, 2, 7, 1, 2, 1, 3, 3, 17, 1, 6, 1, 1, 3, 4, 4]
private def kC_98 : List ℕ := [6, 3, 1, 2, 3, 1, 2, 5, 1, 2, 3, 4, 3, 3, 6, 2]
private def kC_99 : List ℕ := [2, 1, 5, 1, 6, 5, 3, 4, 6, 3, 1, 5, 1, 1, 5, 4]
private def kC_100 : List ℕ := [3, 3, 5, 1, 2, 12, 1, 6, 1, 10, 2, 1, 4, 2, 2, 3]
private def kC_101 : List ℕ := [2, 2, 12, 2, 1, 6, 3, 3, 7, 2, 3, 1, 2, 13, 3, 5]
private def kC_102 : List ℕ := [6, 1, 6, 1, 3, 2, 1, 1, 8, 4, 1, 5, 2, 1, 9, 8]
private def kC_103 : List ℕ := [3, 5, 5, 4, 14, 1, 3, 2, 2, 3, 3, 5, 1, 3, 1, 1]
private def kC_104 : List ℕ := [12, 4, 1, 3, 3, 7, 2, 1, 6, 2, 3, 3, 2, 2, 1, 2]
private def kC_105 : List ℕ := [1, 7, 3, 2, 1, 5, 3, 1, 5, 1, 1, 3, 4, 9, 2, 1]
private def kC_106 : List ℕ := [3, 3, 1, 1, 2, 1, 3, 8, 2, 3, 5, 7, 7, 3, 2, 3]
private def kC_107 : List ℕ := [2, 3, 3, 2, 1, 7, 2, 4, 1, 3, 2, 6, 5, 6, 1, 5]
private def kC_108 : List ℕ := [7, 1, 3, 1, 1, 2, 4, 6, 2, 1, 9, 2, 1, 3, 5, 6]
private def kC_109 : List ℕ := [1, 2, 1, 3, 11, 3, 4, 2, 1, 4, 2, 1, 6, 2, 2, 3]
private def kC_110 : List ℕ := [8, 2, 3, 3, 11, 1, 2, 2, 4, 3, 2, 6, 6, 1, 4, 6]
private def kC_111 : List ℕ := [1, 3, 5, 5, 10, 15, 1, 10, 3, 1, 1, 2, 1, 1, 3, 4]
private def kC_112 : List ℕ := [7, 3, 1, 1, 6, 3, 6, 8, 2, 1, 3, 1, 6, 2, 6, 9]
private def kC_113 : List ℕ := [3, 1, 1, 3, 7, 6, 2, 1, 1, 3, 1, 6, 5, 3, 1, 9]
private def kC_114 : List ℕ := [2, 4, 6, 1, 1, 9, 7, 1, 3, 2, 1, 2, 2, 1, 2, 4]
private def kC_115 : List ℕ := [3, 6, 1, 1, 3, 1, 4, 3, 2, 1, 2, 1, 4, 3, 3, 9]
private def kC_116 : List ℕ := [2, 2, 4, 6, 4, 3, 5, 1, 1, 2, 1, 1, 3, 2, 1, 5]
private def kC_117 : List ℕ := [2, 4, 3, 2, 4, 3, 3, 6, 5, 5, 4, 6, 3, 4, 2, 3]
private def kC_118 : List ℕ := [1, 11, 2, 3, 9, 6, 3, 3, 5, 1, 8, 4, 1, 11, 1, 9]
private def kC_119 : List ℕ := [11, 1, 3, 2, 3, 1, 2, 1, 6, 2, 6, 1, 3, 3, 1, 6]
private def kC_120 : List ℕ := [1, 4, 2, 3, 4, 2, 5, 1, 6, 5, 3, 6, 6, 9, 3, 1]
private def kC_121 : List ℕ := [1, 5, 2, 1, 2, 1, 4, 2, 1, 3, 8, 1, 4, 2, 1, 1]
private def kC_122 : List ℕ := [11, 4, 1, 2, 2, 4, 3, 2, 13, 3, 2, 1, 2, 1, 7, 9]
private def kC_123 : List ℕ := [10, 7, 2, 3, 1, 2, 2, 3, 2, 1, 4, 11, 10, 1, 5, 1]
private def kC_124 : List ℕ := [3, 2, 1, 4, 2, 2, 3, 8, 2, 1, 12, 5, 1, 8, 1, 1]
private def kC_125 : List ℕ := [3, 7, 1, 8, 1, 18, 3, 1, 3, 2, 12, 10, 8, 1, 4, 2]
private def kC_126 : List ℕ := [4, 1, 3, 3, 1, 6, 4, 1, 3, 7, 7, 3, 13, 3, 8, 1]
private def kC_127 : List ℕ := [3, 8, 7, 3, 9, 2, 1, 2, 1, 1, 5, 3, 7, 2, 3, 6]
private def kC_128 : List ℕ := [5, 1, 7, 2, 1, 3, 2, 2, 4, 2, 1, 3, 8, 1, 4, 3]
private def kC_129 : List ℕ := [2, 1, 2, 8, 3, 9, 1, 10, 11, 2, 1, 11, 5, 3, 2, 2]
private def kC_130 : List ℕ := [6, 2, 4, 3, 6, 2, 4, 2, 3, 1, 3, 4, 3, 5, 2, 1]
private def kC_131 : List ℕ := [2, 1, 1, 18, 1, 6, 2, 1, 3, 3, 2, 1, 2, 1, 3, 2]
private def kC_132 : List ℕ := [5, 6, 8, 3, 1, 3, 1, 1, 2, 4, 9, 3, 4, 3, 5, 3]
private def kC_133 : List ℕ := [9, 2, 8, 1, 2, 3, 6, 11, 1, 1, 2, 2, 7, 5, 2, 3]
private def kC_134 : List ℕ := [5, 1, 1, 6, 6, 1, 3, 3, 4, 6, 7, 10, 5, 1, 1, 9]
private def kC_135 : List ℕ := [2, 3, 3, 1, 3, 5, 3, 1, 6, 2, 7, 2, 1, 4, 2, 4]
private def kC_136 : List ℕ := [3, 5, 7, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 3, 4, 6]
private def kC_137 : List ℕ := [3, 1, 4, 2, 1, 4, 2, 2, 1, 6, 1, 4, 6, 4, 1, 2]
private def kC_138 : List ℕ := [1, 3, 5, 2, 15, 6, 1, 3, 2, 3, 6, 6, 8, 3, 2, 4]
private def kC_139 : List ℕ := [1, 3, 1, 6, 2, 2, 6, 3, 2, 6, 2, 1, 1, 6, 3, 3]
private def kC_140 : List ℕ := [6, 1, 10, 14, 3, 1, 11, 1, 1, 5, 1, 1, 3, 2, 1, 2]
private def kC_141 : List ℕ := [2, 3, 5, 1, 3, 2, 1, 4, 2, 2, 1, 5, 4, 1, 11, 1]
private def kC_142 : List ℕ := [1, 3, 2, 4, 3, 5, 1, 2, 3, 3, 9, 1, 1, 8, 5, 1]
private def kC_143 : List ℕ := [2, 1, 3, 3, 4, 1, 8, 4, 4, 3, 1, 1, 2, 1, 3, 5]
private def kC_144 : List ℕ := [1, 1, 2, 4, 6, 5, 1, 6, 2, 3, 4, 5, 2, 1, 8, 2]
private def kC_145 : List ℕ := [3, 5, 1, 7, 5, 6, 1, 2, 1, 1, 3, 2, 3, 9, 1, 3]
private def kC_146 : List ℕ := [12, 3, 7, 5, 1, 3, 2, 3, 7, 12, 7, 3, 6, 2, 1, 3]
private def kC_147 : List ℕ := [4, 1, 5, 1, 10, 6, 2, 15, 3, 3, 3, 3, 1, 12, 2, 7]
private def kC_148 : List ℕ := [4, 2, 3, 1, 2, 1, 10, 3, 2, 1, 12, 5, 1, 2, 2, 4]
private def kC_149 : List ℕ := [2, 6, 3, 6, 1, 3, 8, 2, 4, 3, 1, 1, 2, 1, 3, 8]
private def kC_150 : List ℕ := [3, 6, 9, 1, 1, 5, 1, 4, 2, 1, 21, 2, 1, 3, 2, 1]
private def kC_151 : List ℕ := [15, 5, 7, 3, 5, 2, 1, 15, 2, 1, 3, 3, 3, 11, 2, 10]
private def kC_152 : List ℕ := [15, 4, 1, 2, 1, 7, 2, 1, 3, 5, 3, 4, 8, 1, 3, 5]
private def kC_153 : List ℕ := [4, 3, 5, 2, 1, 2, 1, 4, 3, 2, 1, 8, 1, 4, 3, 4]
private def kC_154 : List ℕ := [1, 5, 1, 3, 3, 3, 6, 2, 6, 4, 3, 1, 7, 5, 4, 1]
private def kC_155 : List ℕ := [8, 1, 1, 5, 2, 9, 6, 2, 3, 3, 4, 3, 8, 2, 1, 3]
private def kC_156 : List ℕ := [4, 6, 2, 5, 1, 5, 2, 3, 3, 9, 4, 14, 1, 1, 2, 8]
private def kC_157 : List ℕ := [6, 2, 1, 3, 3, 4, 10, 2, 2, 3, 8, 1, 4, 6, 2, 1]
private def kC_158 : List ℕ := [3, 1, 3, 6, 5, 3, 2, 9, 1, 9, 1, 3, 11, 6, 7, 5]
private def kC_159 : List ℕ := [1, 3, 3, 2, 7, 3, 2, 1, 3, 1, 6, 8, 3, 1, 3, 1]
private def kC_160 : List ℕ := [7, 5, 8, 9, 2, 2, 4, 3, 2, 4, 2, 1, 4, 2, 1, 6]
private def kC_161 : List ℕ := [2, 1, 3, 9, 3, 1, 3, 2, 3, 3, 4, 7, 3, 3, 1, 8]
private def kC_162 : List ℕ := [1, 4, 2, 1, 7, 8, 2, 1, 9, 1, 12, 2, 4, 3, 2, 2]
private def kC_163 : List ℕ := [1, 8, 5, 1, 2, 1, 1, 2, 3, 4, 9, 5, 3, 3, 1, 1]
private def kC_164 : List ℕ := [2, 2, 7, 3, 8, 1, 12, 4, 4, 2, 1, 15, 6, 3, 3, 9]
private def kC_165 : List ℕ := [1, 4, 2, 6, 3, 6, 2, 1, 3, 3, 4, 3, 2, 1, 5, 2]
private def kC_166 : List ℕ := [1, 2, 4, 3, 9, 1, 7, 8, 4, 1, 2, 1, 1, 2, 1, 3]
private def kC_167 : List ℕ := [3, 5, 6, 3, 7, 1, 6, 1, 3, 2, 7, 1, 3, 1, 1, 3]
private def kC_168 : List ℕ := [4, 1, 2, 2, 1, 6, 3, 1, 5, 2, 1, 5, 1, 4, 2, 1]
private def kC_169 : List ℕ := [7, 8, 1, 4, 3, 5, 13, 3, 6, 7, 5, 2, 1, 2, 1, 4]
private def kC_170 : List ℕ := [9, 1, 4, 2, 1, 1, 2, 2, 3, 5, 4, 3, 3, 1, 4, 3]
private def kC_171 : List ℕ := [3, 7, 3, 3, 1, 2, 3, 4, 2, 1, 3, 2, 2, 3, 2, 1]
private def kC_172 : List ℕ := [1, 9, 4, 1, 6, 2, 1, 5, 1, 10, 5, 3, 4, 5, 1, 1]
private def kC_173 : List ℕ := [15, 2, 4, 3, 1, 6, 2, 3, 1, 3, 2, 22, 2, 2, 1, 2]
private def kC_174 : List ℕ := [6, 3, 6, 1, 4, 3, 3, 1, 2, 1, 3, 5, 7, 1, 12, 2]
private def kC_175 : List ℕ := [1, 2, 1, 3, 3, 1, 4, 6, 1, 4, 3, 3, 1, 3, 9, 1]
private def kC_176 : List ℕ := [11, 1, 1, 5, 3, 9, 2, 4, 3, 6, 3, 10, 5, 3, 3, 2]
private def kC_177 : List ℕ := [1, 3, 5, 15, 6, 3, 1, 7, 5, 4, 6, 2, 2, 4, 15, 4]
private def kC_178 : List ℕ := [3, 2, 9, 1, 15, 7, 1, 6, 1, 7, 2, 1, 1, 20, 2, 1]
private def kC_179 : List ℕ := [3, 5, 4, 5, 1, 3, 5, 6, 1, 6, 1, 3, 3, 2, 13, 2]
private def kC_180 : List ℕ := [3, 4, 11, 7, 1, 8, 2, 1, 9, 1, 12, 2, 2, 1, 11, 8]
private def kC_181 : List ℕ := [7, 11, 4, 1, 2, 3, 3, 3, 3, 6, 5, 1, 7, 5, 1, 3]
private def kC_182 : List ℕ := [6, 2, 3, 3, 1, 1, 3, 1, 1, 2, 1, 4, 3, 9, 7, 2]
private def kC_183 : List ℕ := [1, 3, 2, 4, 12, 5, 2, 7, 21, 1, 1, 3, 4, 3, 2, 2]
private def kC_184 : List ℕ := [3, 5, 3, 1, 2, 4, 1, 9, 3, 3, 2, 1, 3, 3, 1, 3]
private def kC_185 : List ℕ := [5, 1, 3, 5, 1, 3, 3, 3, 6, 2, 7, 1, 6, 1, 6, 2]
private def kC_186 : List ℕ := [2, 15, 2, 5, 3, 3, 1, 6, 3, 1, 3, 8, 5, 1, 6, 3]
private def kC_187 : List ℕ := [10, 2, 4, 4, 2, 3]

private theorem checkC_0 : checkBlk 3 kC_0 = true := by rfl
private theorem checkC_1 : checkBlk 19 kC_1 = true := by rfl
private theorem checkC_2 : checkBlk 35 kC_2 = true := by rfl
private theorem checkC_3 : checkBlk 51 kC_3 = true := by rfl
private theorem checkC_4 : checkBlk 67 kC_4 = true := by rfl
private theorem checkC_5 : checkBlk 83 kC_5 = true := by rfl
private theorem checkC_6 : checkBlk 99 kC_6 = true := by rfl
private theorem checkC_7 : checkBlk 115 kC_7 = true := by rfl
private theorem checkC_8 : checkBlk 131 kC_8 = true := by rfl
private theorem checkC_9 : checkBlk 147 kC_9 = true := by rfl
private theorem checkC_10 : checkBlk 163 kC_10 = true := by rfl
private theorem checkC_11 : checkBlk 179 kC_11 = true := by rfl
private theorem checkC_12 : checkBlk 195 kC_12 = true := by rfl
private theorem checkC_13 : checkBlk 211 kC_13 = true := by rfl
private theorem checkC_14 : checkBlk 227 kC_14 = true := by rfl
private theorem checkC_15 : checkBlk 243 kC_15 = true := by rfl
private theorem checkC_16 : checkBlk 259 kC_16 = true := by rfl
private theorem checkC_17 : checkBlk 275 kC_17 = true := by rfl
private theorem checkC_18 : checkBlk 291 kC_18 = true := by rfl
private theorem checkC_19 : checkBlk 307 kC_19 = true := by rfl
private theorem checkC_20 : checkBlk 323 kC_20 = true := by rfl
private theorem checkC_21 : checkBlk 339 kC_21 = true := by rfl
private theorem checkC_22 : checkBlk 355 kC_22 = true := by rfl
private theorem checkC_23 : checkBlk 371 kC_23 = true := by rfl
private theorem checkC_24 : checkBlk 387 kC_24 = true := by rfl
private theorem checkC_25 : checkBlk 403 kC_25 = true := by rfl
private theorem checkC_26 : checkBlk 419 kC_26 = true := by rfl
private theorem checkC_27 : checkBlk 435 kC_27 = true := by rfl
private theorem checkC_28 : checkBlk 451 kC_28 = true := by rfl
private theorem checkC_29 : checkBlk 467 kC_29 = true := by rfl
private theorem checkC_30 : checkBlk 483 kC_30 = true := by rfl
private theorem checkC_31 : checkBlk 499 kC_31 = true := by rfl
private theorem checkC_32 : checkBlk 515 kC_32 = true := by rfl
private theorem checkC_33 : checkBlk 531 kC_33 = true := by rfl
private theorem checkC_34 : checkBlk 547 kC_34 = true := by rfl
private theorem checkC_35 : checkBlk 563 kC_35 = true := by rfl
private theorem checkC_36 : checkBlk 579 kC_36 = true := by rfl
private theorem checkC_37 : checkBlk 595 kC_37 = true := by rfl
private theorem checkC_38 : checkBlk 611 kC_38 = true := by rfl
private theorem checkC_39 : checkBlk 627 kC_39 = true := by rfl
private theorem checkC_40 : checkBlk 643 kC_40 = true := by rfl
private theorem checkC_41 : checkBlk 659 kC_41 = true := by rfl
private theorem checkC_42 : checkBlk 675 kC_42 = true := by rfl
private theorem checkC_43 : checkBlk 691 kC_43 = true := by rfl
private theorem checkC_44 : checkBlk 707 kC_44 = true := by rfl
private theorem checkC_45 : checkBlk 723 kC_45 = true := by rfl
private theorem checkC_46 : checkBlk 739 kC_46 = true := by rfl
private theorem checkC_47 : checkBlk 755 kC_47 = true := by rfl
private theorem checkC_48 : checkBlk 771 kC_48 = true := by rfl
private theorem checkC_49 : checkBlk 787 kC_49 = true := by rfl
private theorem checkC_50 : checkBlk 803 kC_50 = true := by rfl
private theorem checkC_51 : checkBlk 819 kC_51 = true := by rfl
private theorem checkC_52 : checkBlk 835 kC_52 = true := by rfl
private theorem checkC_53 : checkBlk 851 kC_53 = true := by rfl
private theorem checkC_54 : checkBlk 867 kC_54 = true := by rfl
private theorem checkC_55 : checkBlk 883 kC_55 = true := by rfl
private theorem checkC_56 : checkBlk 899 kC_56 = true := by rfl
private theorem checkC_57 : checkBlk 915 kC_57 = true := by rfl
private theorem checkC_58 : checkBlk 931 kC_58 = true := by rfl
private theorem checkC_59 : checkBlk 947 kC_59 = true := by rfl
private theorem checkC_60 : checkBlk 963 kC_60 = true := by rfl
private theorem checkC_61 : checkBlk 979 kC_61 = true := by rfl
private theorem checkC_62 : checkBlk 995 kC_62 = true := by rfl
private theorem checkC_63 : checkBlk 1011 kC_63 = true := by rfl
private theorem checkC_64 : checkBlk 1027 kC_64 = true := by rfl
private theorem checkC_65 : checkBlk 1043 kC_65 = true := by rfl
private theorem checkC_66 : checkBlk 1059 kC_66 = true := by rfl
private theorem checkC_67 : checkBlk 1075 kC_67 = true := by rfl
private theorem checkC_68 : checkBlk 1091 kC_68 = true := by rfl
private theorem checkC_69 : checkBlk 1107 kC_69 = true := by rfl
private theorem checkC_70 : checkBlk 1123 kC_70 = true := by rfl
private theorem checkC_71 : checkBlk 1139 kC_71 = true := by rfl
private theorem checkC_72 : checkBlk 1155 kC_72 = true := by rfl
private theorem checkC_73 : checkBlk 1171 kC_73 = true := by rfl
private theorem checkC_74 : checkBlk 1187 kC_74 = true := by rfl
private theorem checkC_75 : checkBlk 1203 kC_75 = true := by rfl
private theorem checkC_76 : checkBlk 1219 kC_76 = true := by rfl
private theorem checkC_77 : checkBlk 1235 kC_77 = true := by rfl
private theorem checkC_78 : checkBlk 1251 kC_78 = true := by rfl
private theorem checkC_79 : checkBlk 1267 kC_79 = true := by rfl
private theorem checkC_80 : checkBlk 1283 kC_80 = true := by rfl
private theorem checkC_81 : checkBlk 1299 kC_81 = true := by rfl
private theorem checkC_82 : checkBlk 1315 kC_82 = true := by rfl
private theorem checkC_83 : checkBlk 1331 kC_83 = true := by rfl
private theorem checkC_84 : checkBlk 1347 kC_84 = true := by rfl
private theorem checkC_85 : checkBlk 1363 kC_85 = true := by rfl
private theorem checkC_86 : checkBlk 1379 kC_86 = true := by rfl
private theorem checkC_87 : checkBlk 1395 kC_87 = true := by rfl
private theorem checkC_88 : checkBlk 1411 kC_88 = true := by rfl
private theorem checkC_89 : checkBlk 1427 kC_89 = true := by rfl
private theorem checkC_90 : checkBlk 1443 kC_90 = true := by rfl
private theorem checkC_91 : checkBlk 1459 kC_91 = true := by rfl
private theorem checkC_92 : checkBlk 1475 kC_92 = true := by rfl
private theorem checkC_93 : checkBlk 1491 kC_93 = true := by rfl
private theorem checkC_94 : checkBlk 1507 kC_94 = true := by rfl
private theorem checkC_95 : checkBlk 1523 kC_95 = true := by rfl
private theorem checkC_96 : checkBlk 1539 kC_96 = true := by rfl
private theorem checkC_97 : checkBlk 1555 kC_97 = true := by rfl
private theorem checkC_98 : checkBlk 1571 kC_98 = true := by rfl
private theorem checkC_99 : checkBlk 1587 kC_99 = true := by rfl
private theorem checkC_100 : checkBlk 1603 kC_100 = true := by rfl
private theorem checkC_101 : checkBlk 1619 kC_101 = true := by rfl
private theorem checkC_102 : checkBlk 1635 kC_102 = true := by rfl
private theorem checkC_103 : checkBlk 1651 kC_103 = true := by rfl
private theorem checkC_104 : checkBlk 1667 kC_104 = true := by rfl
private theorem checkC_105 : checkBlk 1683 kC_105 = true := by rfl
private theorem checkC_106 : checkBlk 1699 kC_106 = true := by rfl
private theorem checkC_107 : checkBlk 1715 kC_107 = true := by rfl
private theorem checkC_108 : checkBlk 1731 kC_108 = true := by rfl
private theorem checkC_109 : checkBlk 1747 kC_109 = true := by rfl
private theorem checkC_110 : checkBlk 1763 kC_110 = true := by rfl
private theorem checkC_111 : checkBlk 1779 kC_111 = true := by rfl
private theorem checkC_112 : checkBlk 1795 kC_112 = true := by rfl
private theorem checkC_113 : checkBlk 1811 kC_113 = true := by rfl
private theorem checkC_114 : checkBlk 1827 kC_114 = true := by rfl
private theorem checkC_115 : checkBlk 1843 kC_115 = true := by rfl
private theorem checkC_116 : checkBlk 1859 kC_116 = true := by rfl
private theorem checkC_117 : checkBlk 1875 kC_117 = true := by rfl
private theorem checkC_118 : checkBlk 1891 kC_118 = true := by rfl
private theorem checkC_119 : checkBlk 1907 kC_119 = true := by rfl
private theorem checkC_120 : checkBlk 1923 kC_120 = true := by rfl
private theorem checkC_121 : checkBlk 1939 kC_121 = true := by rfl
private theorem checkC_122 : checkBlk 1955 kC_122 = true := by rfl
private theorem checkC_123 : checkBlk 1971 kC_123 = true := by rfl
private theorem checkC_124 : checkBlk 1987 kC_124 = true := by rfl
private theorem checkC_125 : checkBlk 2003 kC_125 = true := by rfl
private theorem checkC_126 : checkBlk 2019 kC_126 = true := by rfl
private theorem checkC_127 : checkBlk 2035 kC_127 = true := by rfl
private theorem checkC_128 : checkBlk 2051 kC_128 = true := by rfl
private theorem checkC_129 : checkBlk 2067 kC_129 = true := by rfl
private theorem checkC_130 : checkBlk 2083 kC_130 = true := by rfl
private theorem checkC_131 : checkBlk 2099 kC_131 = true := by rfl
private theorem checkC_132 : checkBlk 2115 kC_132 = true := by rfl
private theorem checkC_133 : checkBlk 2131 kC_133 = true := by rfl
private theorem checkC_134 : checkBlk 2147 kC_134 = true := by rfl
private theorem checkC_135 : checkBlk 2163 kC_135 = true := by rfl
private theorem checkC_136 : checkBlk 2179 kC_136 = true := by rfl
private theorem checkC_137 : checkBlk 2195 kC_137 = true := by rfl
private theorem checkC_138 : checkBlk 2211 kC_138 = true := by rfl
private theorem checkC_139 : checkBlk 2227 kC_139 = true := by rfl
private theorem checkC_140 : checkBlk 2243 kC_140 = true := by rfl
private theorem checkC_141 : checkBlk 2259 kC_141 = true := by rfl
private theorem checkC_142 : checkBlk 2275 kC_142 = true := by rfl
private theorem checkC_143 : checkBlk 2291 kC_143 = true := by rfl
private theorem checkC_144 : checkBlk 2307 kC_144 = true := by rfl
private theorem checkC_145 : checkBlk 2323 kC_145 = true := by rfl
private theorem checkC_146 : checkBlk 2339 kC_146 = true := by rfl
private theorem checkC_147 : checkBlk 2355 kC_147 = true := by rfl
private theorem checkC_148 : checkBlk 2371 kC_148 = true := by rfl
private theorem checkC_149 : checkBlk 2387 kC_149 = true := by rfl
private theorem checkC_150 : checkBlk 2403 kC_150 = true := by rfl
private theorem checkC_151 : checkBlk 2419 kC_151 = true := by rfl
private theorem checkC_152 : checkBlk 2435 kC_152 = true := by rfl
private theorem checkC_153 : checkBlk 2451 kC_153 = true := by rfl
private theorem checkC_154 : checkBlk 2467 kC_154 = true := by rfl
private theorem checkC_155 : checkBlk 2483 kC_155 = true := by rfl
private theorem checkC_156 : checkBlk 2499 kC_156 = true := by rfl
private theorem checkC_157 : checkBlk 2515 kC_157 = true := by rfl
private theorem checkC_158 : checkBlk 2531 kC_158 = true := by rfl
private theorem checkC_159 : checkBlk 2547 kC_159 = true := by rfl
private theorem checkC_160 : checkBlk 2563 kC_160 = true := by rfl
private theorem checkC_161 : checkBlk 2579 kC_161 = true := by rfl
private theorem checkC_162 : checkBlk 2595 kC_162 = true := by rfl
private theorem checkC_163 : checkBlk 2611 kC_163 = true := by rfl
private theorem checkC_164 : checkBlk 2627 kC_164 = true := by rfl
private theorem checkC_165 : checkBlk 2643 kC_165 = true := by rfl
private theorem checkC_166 : checkBlk 2659 kC_166 = true := by rfl
private theorem checkC_167 : checkBlk 2675 kC_167 = true := by rfl
private theorem checkC_168 : checkBlk 2691 kC_168 = true := by rfl
private theorem checkC_169 : checkBlk 2707 kC_169 = true := by rfl
private theorem checkC_170 : checkBlk 2723 kC_170 = true := by rfl
private theorem checkC_171 : checkBlk 2739 kC_171 = true := by rfl
private theorem checkC_172 : checkBlk 2755 kC_172 = true := by rfl
private theorem checkC_173 : checkBlk 2771 kC_173 = true := by rfl
private theorem checkC_174 : checkBlk 2787 kC_174 = true := by rfl
private theorem checkC_175 : checkBlk 2803 kC_175 = true := by rfl
private theorem checkC_176 : checkBlk 2819 kC_176 = true := by rfl
private theorem checkC_177 : checkBlk 2835 kC_177 = true := by rfl
private theorem checkC_178 : checkBlk 2851 kC_178 = true := by rfl
private theorem checkC_179 : checkBlk 2867 kC_179 = true := by rfl
private theorem checkC_180 : checkBlk 2883 kC_180 = true := by rfl
private theorem checkC_181 : checkBlk 2899 kC_181 = true := by rfl
private theorem checkC_182 : checkBlk 2915 kC_182 = true := by rfl
private theorem checkC_183 : checkBlk 2931 kC_183 = true := by rfl
private theorem checkC_184 : checkBlk 2947 kC_184 = true := by rfl
private theorem checkC_185 : checkBlk 2963 kC_185 = true := by rfl
private theorem checkC_186 : checkBlk 2979 kC_186 = true := by rfl
private theorem checkC_187 : checkBlk 2995 kC_187 = true := by rfl

end OEIS_A089348_H1

theorem OMA.solution : OMA.R_oeis_a089348_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_187 : n ≤ 1506
  · by_cases h_0_93 : n ≤ 754
    · by_cases h_0_46 : n ≤ 386
      · by_cases h_0_23 : n ≤ 194
        · by_cases h_0_11 : n ≤ 98
          · by_cases h_0_5 : n ≤ 50
            · by_cases h_0_2 : n ≤ 34
              · by_cases h_0_1 : n ≤ 18
                · have hlen : n - 3 < OEIS_A089348_H1.kC_0.length := by
                    change n - 3 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 3 _ OEIS_A089348_H1.checkC_0 (n - 3) hlen
                  rw [show 3 + (n - 3) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 19 < OEIS_A089348_H1.kC_1.length := by
                    change n - 19 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 19 _ OEIS_A089348_H1.checkC_1 (n - 19) hlen
                  rw [show 19 + (n - 19) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 35 < OEIS_A089348_H1.kC_2.length := by
                  change n - 35 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 35 _ OEIS_A089348_H1.checkC_2 (n - 35) hlen
                rw [show 35 + (n - 35) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 82
              · by_cases h_3_4 : n ≤ 66
                · have hlen : n - 51 < OEIS_A089348_H1.kC_3.length := by
                    change n - 51 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 51 _ OEIS_A089348_H1.checkC_3 (n - 51) hlen
                  rw [show 51 + (n - 51) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 67 < OEIS_A089348_H1.kC_4.length := by
                    change n - 67 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 67 _ OEIS_A089348_H1.checkC_4 (n - 67) hlen
                  rw [show 67 + (n - 67) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 83 < OEIS_A089348_H1.kC_5.length := by
                  change n - 83 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 83 _ OEIS_A089348_H1.checkC_5 (n - 83) hlen
                rw [show 83 + (n - 83) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 146
            · by_cases h_6_8 : n ≤ 130
              · by_cases h_6_7 : n ≤ 114
                · have hlen : n - 99 < OEIS_A089348_H1.kC_6.length := by
                    change n - 99 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 99 _ OEIS_A089348_H1.checkC_6 (n - 99) hlen
                  rw [show 99 + (n - 99) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 115 < OEIS_A089348_H1.kC_7.length := by
                    change n - 115 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 115 _ OEIS_A089348_H1.checkC_7 (n - 115) hlen
                  rw [show 115 + (n - 115) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 131 < OEIS_A089348_H1.kC_8.length := by
                  change n - 131 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 131 _ OEIS_A089348_H1.checkC_8 (n - 131) hlen
                rw [show 131 + (n - 131) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 178
              · by_cases h_9_10 : n ≤ 162
                · have hlen : n - 147 < OEIS_A089348_H1.kC_9.length := by
                    change n - 147 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 147 _ OEIS_A089348_H1.checkC_9 (n - 147) hlen
                  rw [show 147 + (n - 147) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 163 < OEIS_A089348_H1.kC_10.length := by
                    change n - 163 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 163 _ OEIS_A089348_H1.checkC_10 (n - 163) hlen
                  rw [show 163 + (n - 163) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 179 < OEIS_A089348_H1.kC_11.length := by
                  change n - 179 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 179 _ OEIS_A089348_H1.checkC_11 (n - 179) hlen
                rw [show 179 + (n - 179) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 290
          · by_cases h_12_17 : n ≤ 242
            · by_cases h_12_14 : n ≤ 226
              · by_cases h_12_13 : n ≤ 210
                · have hlen : n - 195 < OEIS_A089348_H1.kC_12.length := by
                    change n - 195 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 195 _ OEIS_A089348_H1.checkC_12 (n - 195) hlen
                  rw [show 195 + (n - 195) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 211 < OEIS_A089348_H1.kC_13.length := by
                    change n - 211 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 211 _ OEIS_A089348_H1.checkC_13 (n - 211) hlen
                  rw [show 211 + (n - 211) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 227 < OEIS_A089348_H1.kC_14.length := by
                  change n - 227 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 227 _ OEIS_A089348_H1.checkC_14 (n - 227) hlen
                rw [show 227 + (n - 227) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 274
              · by_cases h_15_16 : n ≤ 258
                · have hlen : n - 243 < OEIS_A089348_H1.kC_15.length := by
                    change n - 243 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 243 _ OEIS_A089348_H1.checkC_15 (n - 243) hlen
                  rw [show 243 + (n - 243) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 259 < OEIS_A089348_H1.kC_16.length := by
                    change n - 259 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 259 _ OEIS_A089348_H1.checkC_16 (n - 259) hlen
                  rw [show 259 + (n - 259) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 275 < OEIS_A089348_H1.kC_17.length := by
                  change n - 275 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 275 _ OEIS_A089348_H1.checkC_17 (n - 275) hlen
                rw [show 275 + (n - 275) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 338
            · by_cases h_18_20 : n ≤ 322
              · by_cases h_18_19 : n ≤ 306
                · have hlen : n - 291 < OEIS_A089348_H1.kC_18.length := by
                    change n - 291 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 291 _ OEIS_A089348_H1.checkC_18 (n - 291) hlen
                  rw [show 291 + (n - 291) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 307 < OEIS_A089348_H1.kC_19.length := by
                    change n - 307 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 307 _ OEIS_A089348_H1.checkC_19 (n - 307) hlen
                  rw [show 307 + (n - 307) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 323 < OEIS_A089348_H1.kC_20.length := by
                  change n - 323 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 323 _ OEIS_A089348_H1.checkC_20 (n - 323) hlen
                rw [show 323 + (n - 323) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 370
              · by_cases h_21_22 : n ≤ 354
                · have hlen : n - 339 < OEIS_A089348_H1.kC_21.length := by
                    change n - 339 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 339 _ OEIS_A089348_H1.checkC_21 (n - 339) hlen
                  rw [show 339 + (n - 339) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 355 < OEIS_A089348_H1.kC_22.length := by
                    change n - 355 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 355 _ OEIS_A089348_H1.checkC_22 (n - 355) hlen
                  rw [show 355 + (n - 355) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 371 < OEIS_A089348_H1.kC_23.length := by
                  change n - 371 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 371 _ OEIS_A089348_H1.checkC_23 (n - 371) hlen
                rw [show 371 + (n - 371) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 578
        · by_cases h_24_35 : n ≤ 482
          · by_cases h_24_29 : n ≤ 434
            · by_cases h_24_26 : n ≤ 418
              · by_cases h_24_25 : n ≤ 402
                · have hlen : n - 387 < OEIS_A089348_H1.kC_24.length := by
                    change n - 387 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 387 _ OEIS_A089348_H1.checkC_24 (n - 387) hlen
                  rw [show 387 + (n - 387) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 403 < OEIS_A089348_H1.kC_25.length := by
                    change n - 403 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 403 _ OEIS_A089348_H1.checkC_25 (n - 403) hlen
                  rw [show 403 + (n - 403) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 419 < OEIS_A089348_H1.kC_26.length := by
                  change n - 419 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 419 _ OEIS_A089348_H1.checkC_26 (n - 419) hlen
                rw [show 419 + (n - 419) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 466
              · by_cases h_27_28 : n ≤ 450
                · have hlen : n - 435 < OEIS_A089348_H1.kC_27.length := by
                    change n - 435 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 435 _ OEIS_A089348_H1.checkC_27 (n - 435) hlen
                  rw [show 435 + (n - 435) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 451 < OEIS_A089348_H1.kC_28.length := by
                    change n - 451 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 451 _ OEIS_A089348_H1.checkC_28 (n - 451) hlen
                  rw [show 451 + (n - 451) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 467 < OEIS_A089348_H1.kC_29.length := by
                  change n - 467 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 467 _ OEIS_A089348_H1.checkC_29 (n - 467) hlen
                rw [show 467 + (n - 467) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 530
            · by_cases h_30_32 : n ≤ 514
              · by_cases h_30_31 : n ≤ 498
                · have hlen : n - 483 < OEIS_A089348_H1.kC_30.length := by
                    change n - 483 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 483 _ OEIS_A089348_H1.checkC_30 (n - 483) hlen
                  rw [show 483 + (n - 483) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 499 < OEIS_A089348_H1.kC_31.length := by
                    change n - 499 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 499 _ OEIS_A089348_H1.checkC_31 (n - 499) hlen
                  rw [show 499 + (n - 499) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 515 < OEIS_A089348_H1.kC_32.length := by
                  change n - 515 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 515 _ OEIS_A089348_H1.checkC_32 (n - 515) hlen
                rw [show 515 + (n - 515) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 562
              · by_cases h_33_34 : n ≤ 546
                · have hlen : n - 531 < OEIS_A089348_H1.kC_33.length := by
                    change n - 531 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 531 _ OEIS_A089348_H1.checkC_33 (n - 531) hlen
                  rw [show 531 + (n - 531) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 547 < OEIS_A089348_H1.kC_34.length := by
                    change n - 547 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 547 _ OEIS_A089348_H1.checkC_34 (n - 547) hlen
                  rw [show 547 + (n - 547) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 563 < OEIS_A089348_H1.kC_35.length := by
                  change n - 563 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 563 _ OEIS_A089348_H1.checkC_35 (n - 563) hlen
                rw [show 563 + (n - 563) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 674
          · by_cases h_36_41 : n ≤ 626
            · by_cases h_36_38 : n ≤ 610
              · by_cases h_36_37 : n ≤ 594
                · have hlen : n - 579 < OEIS_A089348_H1.kC_36.length := by
                    change n - 579 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 579 _ OEIS_A089348_H1.checkC_36 (n - 579) hlen
                  rw [show 579 + (n - 579) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 595 < OEIS_A089348_H1.kC_37.length := by
                    change n - 595 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 595 _ OEIS_A089348_H1.checkC_37 (n - 595) hlen
                  rw [show 595 + (n - 595) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 611 < OEIS_A089348_H1.kC_38.length := by
                  change n - 611 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 611 _ OEIS_A089348_H1.checkC_38 (n - 611) hlen
                rw [show 611 + (n - 611) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 658
              · by_cases h_39_40 : n ≤ 642
                · have hlen : n - 627 < OEIS_A089348_H1.kC_39.length := by
                    change n - 627 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 627 _ OEIS_A089348_H1.checkC_39 (n - 627) hlen
                  rw [show 627 + (n - 627) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 643 < OEIS_A089348_H1.kC_40.length := by
                    change n - 643 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 643 _ OEIS_A089348_H1.checkC_40 (n - 643) hlen
                  rw [show 643 + (n - 643) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 659 < OEIS_A089348_H1.kC_41.length := by
                  change n - 659 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 659 _ OEIS_A089348_H1.checkC_41 (n - 659) hlen
                rw [show 659 + (n - 659) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 722
            · by_cases h_42_44 : n ≤ 706
              · by_cases h_42_43 : n ≤ 690
                · have hlen : n - 675 < OEIS_A089348_H1.kC_42.length := by
                    change n - 675 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 675 _ OEIS_A089348_H1.checkC_42 (n - 675) hlen
                  rw [show 675 + (n - 675) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 691 < OEIS_A089348_H1.kC_43.length := by
                    change n - 691 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 691 _ OEIS_A089348_H1.checkC_43 (n - 691) hlen
                  rw [show 691 + (n - 691) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 707 < OEIS_A089348_H1.kC_44.length := by
                  change n - 707 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 707 _ OEIS_A089348_H1.checkC_44 (n - 707) hlen
                rw [show 707 + (n - 707) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 738
              · have hlen : n - 723 < OEIS_A089348_H1.kC_45.length := by
                  change n - 723 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 723 _ OEIS_A089348_H1.checkC_45 (n - 723) hlen
                rw [show 723 + (n - 723) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 739 < OEIS_A089348_H1.kC_46.length := by
                  change n - 739 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 739 _ OEIS_A089348_H1.checkC_46 (n - 739) hlen
                rw [show 739 + (n - 739) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1138
      · by_cases h_47_70 : n ≤ 946
        · by_cases h_47_58 : n ≤ 850
          · by_cases h_47_52 : n ≤ 802
            · by_cases h_47_49 : n ≤ 786
              · by_cases h_47_48 : n ≤ 770
                · have hlen : n - 755 < OEIS_A089348_H1.kC_47.length := by
                    change n - 755 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 755 _ OEIS_A089348_H1.checkC_47 (n - 755) hlen
                  rw [show 755 + (n - 755) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 771 < OEIS_A089348_H1.kC_48.length := by
                    change n - 771 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 771 _ OEIS_A089348_H1.checkC_48 (n - 771) hlen
                  rw [show 771 + (n - 771) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 787 < OEIS_A089348_H1.kC_49.length := by
                  change n - 787 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 787 _ OEIS_A089348_H1.checkC_49 (n - 787) hlen
                rw [show 787 + (n - 787) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 834
              · by_cases h_50_51 : n ≤ 818
                · have hlen : n - 803 < OEIS_A089348_H1.kC_50.length := by
                    change n - 803 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 803 _ OEIS_A089348_H1.checkC_50 (n - 803) hlen
                  rw [show 803 + (n - 803) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 819 < OEIS_A089348_H1.kC_51.length := by
                    change n - 819 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 819 _ OEIS_A089348_H1.checkC_51 (n - 819) hlen
                  rw [show 819 + (n - 819) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 835 < OEIS_A089348_H1.kC_52.length := by
                  change n - 835 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 835 _ OEIS_A089348_H1.checkC_52 (n - 835) hlen
                rw [show 835 + (n - 835) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 898
            · by_cases h_53_55 : n ≤ 882
              · by_cases h_53_54 : n ≤ 866
                · have hlen : n - 851 < OEIS_A089348_H1.kC_53.length := by
                    change n - 851 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 851 _ OEIS_A089348_H1.checkC_53 (n - 851) hlen
                  rw [show 851 + (n - 851) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 867 < OEIS_A089348_H1.kC_54.length := by
                    change n - 867 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 867 _ OEIS_A089348_H1.checkC_54 (n - 867) hlen
                  rw [show 867 + (n - 867) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 883 < OEIS_A089348_H1.kC_55.length := by
                  change n - 883 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 883 _ OEIS_A089348_H1.checkC_55 (n - 883) hlen
                rw [show 883 + (n - 883) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 930
              · by_cases h_56_57 : n ≤ 914
                · have hlen : n - 899 < OEIS_A089348_H1.kC_56.length := by
                    change n - 899 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 899 _ OEIS_A089348_H1.checkC_56 (n - 899) hlen
                  rw [show 899 + (n - 899) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 915 < OEIS_A089348_H1.kC_57.length := by
                    change n - 915 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 915 _ OEIS_A089348_H1.checkC_57 (n - 915) hlen
                  rw [show 915 + (n - 915) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 931 < OEIS_A089348_H1.kC_58.length := by
                  change n - 931 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 931 _ OEIS_A089348_H1.checkC_58 (n - 931) hlen
                rw [show 931 + (n - 931) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1042
          · by_cases h_59_64 : n ≤ 994
            · by_cases h_59_61 : n ≤ 978
              · by_cases h_59_60 : n ≤ 962
                · have hlen : n - 947 < OEIS_A089348_H1.kC_59.length := by
                    change n - 947 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 947 _ OEIS_A089348_H1.checkC_59 (n - 947) hlen
                  rw [show 947 + (n - 947) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 963 < OEIS_A089348_H1.kC_60.length := by
                    change n - 963 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 963 _ OEIS_A089348_H1.checkC_60 (n - 963) hlen
                  rw [show 963 + (n - 963) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 979 < OEIS_A089348_H1.kC_61.length := by
                  change n - 979 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 979 _ OEIS_A089348_H1.checkC_61 (n - 979) hlen
                rw [show 979 + (n - 979) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1026
              · by_cases h_62_63 : n ≤ 1010
                · have hlen : n - 995 < OEIS_A089348_H1.kC_62.length := by
                    change n - 995 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 995 _ OEIS_A089348_H1.checkC_62 (n - 995) hlen
                  rw [show 995 + (n - 995) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1011 < OEIS_A089348_H1.kC_63.length := by
                    change n - 1011 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1011 _ OEIS_A089348_H1.checkC_63 (n - 1011) hlen
                  rw [show 1011 + (n - 1011) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1027 < OEIS_A089348_H1.kC_64.length := by
                  change n - 1027 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1027 _ OEIS_A089348_H1.checkC_64 (n - 1027) hlen
                rw [show 1027 + (n - 1027) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1090
            · by_cases h_65_67 : n ≤ 1074
              · by_cases h_65_66 : n ≤ 1058
                · have hlen : n - 1043 < OEIS_A089348_H1.kC_65.length := by
                    change n - 1043 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1043 _ OEIS_A089348_H1.checkC_65 (n - 1043) hlen
                  rw [show 1043 + (n - 1043) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1059 < OEIS_A089348_H1.kC_66.length := by
                    change n - 1059 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1059 _ OEIS_A089348_H1.checkC_66 (n - 1059) hlen
                  rw [show 1059 + (n - 1059) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1075 < OEIS_A089348_H1.kC_67.length := by
                  change n - 1075 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1075 _ OEIS_A089348_H1.checkC_67 (n - 1075) hlen
                rw [show 1075 + (n - 1075) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1122
              · by_cases h_68_69 : n ≤ 1106
                · have hlen : n - 1091 < OEIS_A089348_H1.kC_68.length := by
                    change n - 1091 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1091 _ OEIS_A089348_H1.checkC_68 (n - 1091) hlen
                  rw [show 1091 + (n - 1091) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1107 < OEIS_A089348_H1.kC_69.length := by
                    change n - 1107 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1107 _ OEIS_A089348_H1.checkC_69 (n - 1107) hlen
                  rw [show 1107 + (n - 1107) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1123 < OEIS_A089348_H1.kC_70.length := by
                  change n - 1123 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1123 _ OEIS_A089348_H1.checkC_70 (n - 1123) hlen
                rw [show 1123 + (n - 1123) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1330
        · by_cases h_71_82 : n ≤ 1234
          · by_cases h_71_76 : n ≤ 1186
            · by_cases h_71_73 : n ≤ 1170
              · by_cases h_71_72 : n ≤ 1154
                · have hlen : n - 1139 < OEIS_A089348_H1.kC_71.length := by
                    change n - 1139 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1139 _ OEIS_A089348_H1.checkC_71 (n - 1139) hlen
                  rw [show 1139 + (n - 1139) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1155 < OEIS_A089348_H1.kC_72.length := by
                    change n - 1155 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1155 _ OEIS_A089348_H1.checkC_72 (n - 1155) hlen
                  rw [show 1155 + (n - 1155) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1171 < OEIS_A089348_H1.kC_73.length := by
                  change n - 1171 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1171 _ OEIS_A089348_H1.checkC_73 (n - 1171) hlen
                rw [show 1171 + (n - 1171) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1218
              · by_cases h_74_75 : n ≤ 1202
                · have hlen : n - 1187 < OEIS_A089348_H1.kC_74.length := by
                    change n - 1187 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1187 _ OEIS_A089348_H1.checkC_74 (n - 1187) hlen
                  rw [show 1187 + (n - 1187) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1203 < OEIS_A089348_H1.kC_75.length := by
                    change n - 1203 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1203 _ OEIS_A089348_H1.checkC_75 (n - 1203) hlen
                  rw [show 1203 + (n - 1203) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1219 < OEIS_A089348_H1.kC_76.length := by
                  change n - 1219 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1219 _ OEIS_A089348_H1.checkC_76 (n - 1219) hlen
                rw [show 1219 + (n - 1219) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1282
            · by_cases h_77_79 : n ≤ 1266
              · by_cases h_77_78 : n ≤ 1250
                · have hlen : n - 1235 < OEIS_A089348_H1.kC_77.length := by
                    change n - 1235 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1235 _ OEIS_A089348_H1.checkC_77 (n - 1235) hlen
                  rw [show 1235 + (n - 1235) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1251 < OEIS_A089348_H1.kC_78.length := by
                    change n - 1251 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1251 _ OEIS_A089348_H1.checkC_78 (n - 1251) hlen
                  rw [show 1251 + (n - 1251) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1267 < OEIS_A089348_H1.kC_79.length := by
                  change n - 1267 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1267 _ OEIS_A089348_H1.checkC_79 (n - 1267) hlen
                rw [show 1267 + (n - 1267) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1314
              · by_cases h_80_81 : n ≤ 1298
                · have hlen : n - 1283 < OEIS_A089348_H1.kC_80.length := by
                    change n - 1283 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1283 _ OEIS_A089348_H1.checkC_80 (n - 1283) hlen
                  rw [show 1283 + (n - 1283) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1299 < OEIS_A089348_H1.kC_81.length := by
                    change n - 1299 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1299 _ OEIS_A089348_H1.checkC_81 (n - 1299) hlen
                  rw [show 1299 + (n - 1299) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1315 < OEIS_A089348_H1.kC_82.length := by
                  change n - 1315 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1315 _ OEIS_A089348_H1.checkC_82 (n - 1315) hlen
                rw [show 1315 + (n - 1315) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1426
          · by_cases h_83_88 : n ≤ 1378
            · by_cases h_83_85 : n ≤ 1362
              · by_cases h_83_84 : n ≤ 1346
                · have hlen : n - 1331 < OEIS_A089348_H1.kC_83.length := by
                    change n - 1331 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1331 _ OEIS_A089348_H1.checkC_83 (n - 1331) hlen
                  rw [show 1331 + (n - 1331) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1347 < OEIS_A089348_H1.kC_84.length := by
                    change n - 1347 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1347 _ OEIS_A089348_H1.checkC_84 (n - 1347) hlen
                  rw [show 1347 + (n - 1347) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1363 < OEIS_A089348_H1.kC_85.length := by
                  change n - 1363 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1363 _ OEIS_A089348_H1.checkC_85 (n - 1363) hlen
                rw [show 1363 + (n - 1363) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1410
              · by_cases h_86_87 : n ≤ 1394
                · have hlen : n - 1379 < OEIS_A089348_H1.kC_86.length := by
                    change n - 1379 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1379 _ OEIS_A089348_H1.checkC_86 (n - 1379) hlen
                  rw [show 1379 + (n - 1379) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1395 < OEIS_A089348_H1.kC_87.length := by
                    change n - 1395 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1395 _ OEIS_A089348_H1.checkC_87 (n - 1395) hlen
                  rw [show 1395 + (n - 1395) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1411 < OEIS_A089348_H1.kC_88.length := by
                  change n - 1411 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1411 _ OEIS_A089348_H1.checkC_88 (n - 1411) hlen
                rw [show 1411 + (n - 1411) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1474
            · by_cases h_89_91 : n ≤ 1458
              · by_cases h_89_90 : n ≤ 1442
                · have hlen : n - 1427 < OEIS_A089348_H1.kC_89.length := by
                    change n - 1427 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1427 _ OEIS_A089348_H1.checkC_89 (n - 1427) hlen
                  rw [show 1427 + (n - 1427) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1443 < OEIS_A089348_H1.kC_90.length := by
                    change n - 1443 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1443 _ OEIS_A089348_H1.checkC_90 (n - 1443) hlen
                  rw [show 1443 + (n - 1443) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1459 < OEIS_A089348_H1.kC_91.length := by
                  change n - 1459 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1459 _ OEIS_A089348_H1.checkC_91 (n - 1459) hlen
                rw [show 1459 + (n - 1459) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1490
              · have hlen : n - 1475 < OEIS_A089348_H1.kC_92.length := by
                  change n - 1475 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1475 _ OEIS_A089348_H1.checkC_92 (n - 1475) hlen
                rw [show 1475 + (n - 1475) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1491 < OEIS_A089348_H1.kC_93.length := by
                  change n - 1491 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1491 _ OEIS_A089348_H1.checkC_93 (n - 1491) hlen
                rw [show 1491 + (n - 1491) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
  · by_cases h_94_187 : n ≤ 2258
    · by_cases h_94_140 : n ≤ 1890
      · by_cases h_94_117 : n ≤ 1698
        · by_cases h_94_105 : n ≤ 1602
          · by_cases h_94_99 : n ≤ 1554
            · by_cases h_94_96 : n ≤ 1538
              · by_cases h_94_95 : n ≤ 1522
                · have hlen : n - 1507 < OEIS_A089348_H1.kC_94.length := by
                    change n - 1507 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1507 _ OEIS_A089348_H1.checkC_94 (n - 1507) hlen
                  rw [show 1507 + (n - 1507) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1523 < OEIS_A089348_H1.kC_95.length := by
                    change n - 1523 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1523 _ OEIS_A089348_H1.checkC_95 (n - 1523) hlen
                  rw [show 1523 + (n - 1523) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1539 < OEIS_A089348_H1.kC_96.length := by
                  change n - 1539 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1539 _ OEIS_A089348_H1.checkC_96 (n - 1539) hlen
                rw [show 1539 + (n - 1539) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1586
              · by_cases h_97_98 : n ≤ 1570
                · have hlen : n - 1555 < OEIS_A089348_H1.kC_97.length := by
                    change n - 1555 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1555 _ OEIS_A089348_H1.checkC_97 (n - 1555) hlen
                  rw [show 1555 + (n - 1555) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1571 < OEIS_A089348_H1.kC_98.length := by
                    change n - 1571 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1571 _ OEIS_A089348_H1.checkC_98 (n - 1571) hlen
                  rw [show 1571 + (n - 1571) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1587 < OEIS_A089348_H1.kC_99.length := by
                  change n - 1587 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1587 _ OEIS_A089348_H1.checkC_99 (n - 1587) hlen
                rw [show 1587 + (n - 1587) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1650
            · by_cases h_100_102 : n ≤ 1634
              · by_cases h_100_101 : n ≤ 1618
                · have hlen : n - 1603 < OEIS_A089348_H1.kC_100.length := by
                    change n - 1603 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1603 _ OEIS_A089348_H1.checkC_100 (n - 1603) hlen
                  rw [show 1603 + (n - 1603) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1619 < OEIS_A089348_H1.kC_101.length := by
                    change n - 1619 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1619 _ OEIS_A089348_H1.checkC_101 (n - 1619) hlen
                  rw [show 1619 + (n - 1619) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1635 < OEIS_A089348_H1.kC_102.length := by
                  change n - 1635 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1635 _ OEIS_A089348_H1.checkC_102 (n - 1635) hlen
                rw [show 1635 + (n - 1635) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1682
              · by_cases h_103_104 : n ≤ 1666
                · have hlen : n - 1651 < OEIS_A089348_H1.kC_103.length := by
                    change n - 1651 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1651 _ OEIS_A089348_H1.checkC_103 (n - 1651) hlen
                  rw [show 1651 + (n - 1651) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1667 < OEIS_A089348_H1.kC_104.length := by
                    change n - 1667 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1667 _ OEIS_A089348_H1.checkC_104 (n - 1667) hlen
                  rw [show 1667 + (n - 1667) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1683 < OEIS_A089348_H1.kC_105.length := by
                  change n - 1683 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1683 _ OEIS_A089348_H1.checkC_105 (n - 1683) hlen
                rw [show 1683 + (n - 1683) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1794
          · by_cases h_106_111 : n ≤ 1746
            · by_cases h_106_108 : n ≤ 1730
              · by_cases h_106_107 : n ≤ 1714
                · have hlen : n - 1699 < OEIS_A089348_H1.kC_106.length := by
                    change n - 1699 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1699 _ OEIS_A089348_H1.checkC_106 (n - 1699) hlen
                  rw [show 1699 + (n - 1699) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1715 < OEIS_A089348_H1.kC_107.length := by
                    change n - 1715 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1715 _ OEIS_A089348_H1.checkC_107 (n - 1715) hlen
                  rw [show 1715 + (n - 1715) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1731 < OEIS_A089348_H1.kC_108.length := by
                  change n - 1731 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1731 _ OEIS_A089348_H1.checkC_108 (n - 1731) hlen
                rw [show 1731 + (n - 1731) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1778
              · by_cases h_109_110 : n ≤ 1762
                · have hlen : n - 1747 < OEIS_A089348_H1.kC_109.length := by
                    change n - 1747 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1747 _ OEIS_A089348_H1.checkC_109 (n - 1747) hlen
                  rw [show 1747 + (n - 1747) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1763 < OEIS_A089348_H1.kC_110.length := by
                    change n - 1763 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1763 _ OEIS_A089348_H1.checkC_110 (n - 1763) hlen
                  rw [show 1763 + (n - 1763) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1779 < OEIS_A089348_H1.kC_111.length := by
                  change n - 1779 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1779 _ OEIS_A089348_H1.checkC_111 (n - 1779) hlen
                rw [show 1779 + (n - 1779) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1842
            · by_cases h_112_114 : n ≤ 1826
              · by_cases h_112_113 : n ≤ 1810
                · have hlen : n - 1795 < OEIS_A089348_H1.kC_112.length := by
                    change n - 1795 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1795 _ OEIS_A089348_H1.checkC_112 (n - 1795) hlen
                  rw [show 1795 + (n - 1795) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1811 < OEIS_A089348_H1.kC_113.length := by
                    change n - 1811 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1811 _ OEIS_A089348_H1.checkC_113 (n - 1811) hlen
                  rw [show 1811 + (n - 1811) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1827 < OEIS_A089348_H1.kC_114.length := by
                  change n - 1827 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1827 _ OEIS_A089348_H1.checkC_114 (n - 1827) hlen
                rw [show 1827 + (n - 1827) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1874
              · by_cases h_115_116 : n ≤ 1858
                · have hlen : n - 1843 < OEIS_A089348_H1.kC_115.length := by
                    change n - 1843 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1843 _ OEIS_A089348_H1.checkC_115 (n - 1843) hlen
                  rw [show 1843 + (n - 1843) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1859 < OEIS_A089348_H1.kC_116.length := by
                    change n - 1859 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1859 _ OEIS_A089348_H1.checkC_116 (n - 1859) hlen
                  rw [show 1859 + (n - 1859) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1875 < OEIS_A089348_H1.kC_117.length := by
                  change n - 1875 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1875 _ OEIS_A089348_H1.checkC_117 (n - 1875) hlen
                rw [show 1875 + (n - 1875) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2082
        · by_cases h_118_129 : n ≤ 1986
          · by_cases h_118_123 : n ≤ 1938
            · by_cases h_118_120 : n ≤ 1922
              · by_cases h_118_119 : n ≤ 1906
                · have hlen : n - 1891 < OEIS_A089348_H1.kC_118.length := by
                    change n - 1891 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1891 _ OEIS_A089348_H1.checkC_118 (n - 1891) hlen
                  rw [show 1891 + (n - 1891) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1907 < OEIS_A089348_H1.kC_119.length := by
                    change n - 1907 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1907 _ OEIS_A089348_H1.checkC_119 (n - 1907) hlen
                  rw [show 1907 + (n - 1907) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1923 < OEIS_A089348_H1.kC_120.length := by
                  change n - 1923 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1923 _ OEIS_A089348_H1.checkC_120 (n - 1923) hlen
                rw [show 1923 + (n - 1923) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1970
              · by_cases h_121_122 : n ≤ 1954
                · have hlen : n - 1939 < OEIS_A089348_H1.kC_121.length := by
                    change n - 1939 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1939 _ OEIS_A089348_H1.checkC_121 (n - 1939) hlen
                  rw [show 1939 + (n - 1939) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 1955 < OEIS_A089348_H1.kC_122.length := by
                    change n - 1955 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1955 _ OEIS_A089348_H1.checkC_122 (n - 1955) hlen
                  rw [show 1955 + (n - 1955) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 1971 < OEIS_A089348_H1.kC_123.length := by
                  change n - 1971 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 1971 _ OEIS_A089348_H1.checkC_123 (n - 1971) hlen
                rw [show 1971 + (n - 1971) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2034
            · by_cases h_124_126 : n ≤ 2018
              · by_cases h_124_125 : n ≤ 2002
                · have hlen : n - 1987 < OEIS_A089348_H1.kC_124.length := by
                    change n - 1987 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 1987 _ OEIS_A089348_H1.checkC_124 (n - 1987) hlen
                  rw [show 1987 + (n - 1987) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2003 < OEIS_A089348_H1.kC_125.length := by
                    change n - 2003 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2003 _ OEIS_A089348_H1.checkC_125 (n - 2003) hlen
                  rw [show 2003 + (n - 2003) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2019 < OEIS_A089348_H1.kC_126.length := by
                  change n - 2019 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2019 _ OEIS_A089348_H1.checkC_126 (n - 2019) hlen
                rw [show 2019 + (n - 2019) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2066
              · by_cases h_127_128 : n ≤ 2050
                · have hlen : n - 2035 < OEIS_A089348_H1.kC_127.length := by
                    change n - 2035 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2035 _ OEIS_A089348_H1.checkC_127 (n - 2035) hlen
                  rw [show 2035 + (n - 2035) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2051 < OEIS_A089348_H1.kC_128.length := by
                    change n - 2051 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2051 _ OEIS_A089348_H1.checkC_128 (n - 2051) hlen
                  rw [show 2051 + (n - 2051) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2067 < OEIS_A089348_H1.kC_129.length := by
                  change n - 2067 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2067 _ OEIS_A089348_H1.checkC_129 (n - 2067) hlen
                rw [show 2067 + (n - 2067) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2178
          · by_cases h_130_135 : n ≤ 2130
            · by_cases h_130_132 : n ≤ 2114
              · by_cases h_130_131 : n ≤ 2098
                · have hlen : n - 2083 < OEIS_A089348_H1.kC_130.length := by
                    change n - 2083 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2083 _ OEIS_A089348_H1.checkC_130 (n - 2083) hlen
                  rw [show 2083 + (n - 2083) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2099 < OEIS_A089348_H1.kC_131.length := by
                    change n - 2099 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2099 _ OEIS_A089348_H1.checkC_131 (n - 2099) hlen
                  rw [show 2099 + (n - 2099) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2115 < OEIS_A089348_H1.kC_132.length := by
                  change n - 2115 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2115 _ OEIS_A089348_H1.checkC_132 (n - 2115) hlen
                rw [show 2115 + (n - 2115) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2162
              · by_cases h_133_134 : n ≤ 2146
                · have hlen : n - 2131 < OEIS_A089348_H1.kC_133.length := by
                    change n - 2131 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2131 _ OEIS_A089348_H1.checkC_133 (n - 2131) hlen
                  rw [show 2131 + (n - 2131) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2147 < OEIS_A089348_H1.kC_134.length := by
                    change n - 2147 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2147 _ OEIS_A089348_H1.checkC_134 (n - 2147) hlen
                  rw [show 2147 + (n - 2147) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2163 < OEIS_A089348_H1.kC_135.length := by
                  change n - 2163 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2163 _ OEIS_A089348_H1.checkC_135 (n - 2163) hlen
                rw [show 2163 + (n - 2163) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2226
            · by_cases h_136_138 : n ≤ 2210
              · by_cases h_136_137 : n ≤ 2194
                · have hlen : n - 2179 < OEIS_A089348_H1.kC_136.length := by
                    change n - 2179 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2179 _ OEIS_A089348_H1.checkC_136 (n - 2179) hlen
                  rw [show 2179 + (n - 2179) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2195 < OEIS_A089348_H1.kC_137.length := by
                    change n - 2195 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2195 _ OEIS_A089348_H1.checkC_137 (n - 2195) hlen
                  rw [show 2195 + (n - 2195) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2211 < OEIS_A089348_H1.kC_138.length := by
                  change n - 2211 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2211 _ OEIS_A089348_H1.checkC_138 (n - 2211) hlen
                rw [show 2211 + (n - 2211) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2242
              · have hlen : n - 2227 < OEIS_A089348_H1.kC_139.length := by
                  change n - 2227 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2227 _ OEIS_A089348_H1.checkC_139 (n - 2227) hlen
                rw [show 2227 + (n - 2227) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2243 < OEIS_A089348_H1.kC_140.length := by
                  change n - 2243 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2243 _ OEIS_A089348_H1.checkC_140 (n - 2243) hlen
                rw [show 2243 + (n - 2243) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
    · by_cases h_141_187 : n ≤ 2642
      · by_cases h_141_164 : n ≤ 2450
        · by_cases h_141_152 : n ≤ 2354
          · by_cases h_141_146 : n ≤ 2306
            · by_cases h_141_143 : n ≤ 2290
              · by_cases h_141_142 : n ≤ 2274
                · have hlen : n - 2259 < OEIS_A089348_H1.kC_141.length := by
                    change n - 2259 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2259 _ OEIS_A089348_H1.checkC_141 (n - 2259) hlen
                  rw [show 2259 + (n - 2259) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2275 < OEIS_A089348_H1.kC_142.length := by
                    change n - 2275 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2275 _ OEIS_A089348_H1.checkC_142 (n - 2275) hlen
                  rw [show 2275 + (n - 2275) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2291 < OEIS_A089348_H1.kC_143.length := by
                  change n - 2291 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2291 _ OEIS_A089348_H1.checkC_143 (n - 2291) hlen
                rw [show 2291 + (n - 2291) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2338
              · by_cases h_144_145 : n ≤ 2322
                · have hlen : n - 2307 < OEIS_A089348_H1.kC_144.length := by
                    change n - 2307 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2307 _ OEIS_A089348_H1.checkC_144 (n - 2307) hlen
                  rw [show 2307 + (n - 2307) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2323 < OEIS_A089348_H1.kC_145.length := by
                    change n - 2323 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2323 _ OEIS_A089348_H1.checkC_145 (n - 2323) hlen
                  rw [show 2323 + (n - 2323) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2339 < OEIS_A089348_H1.kC_146.length := by
                  change n - 2339 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2339 _ OEIS_A089348_H1.checkC_146 (n - 2339) hlen
                rw [show 2339 + (n - 2339) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2402
            · by_cases h_147_149 : n ≤ 2386
              · by_cases h_147_148 : n ≤ 2370
                · have hlen : n - 2355 < OEIS_A089348_H1.kC_147.length := by
                    change n - 2355 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2355 _ OEIS_A089348_H1.checkC_147 (n - 2355) hlen
                  rw [show 2355 + (n - 2355) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2371 < OEIS_A089348_H1.kC_148.length := by
                    change n - 2371 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2371 _ OEIS_A089348_H1.checkC_148 (n - 2371) hlen
                  rw [show 2371 + (n - 2371) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2387 < OEIS_A089348_H1.kC_149.length := by
                  change n - 2387 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2387 _ OEIS_A089348_H1.checkC_149 (n - 2387) hlen
                rw [show 2387 + (n - 2387) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2434
              · by_cases h_150_151 : n ≤ 2418
                · have hlen : n - 2403 < OEIS_A089348_H1.kC_150.length := by
                    change n - 2403 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2403 _ OEIS_A089348_H1.checkC_150 (n - 2403) hlen
                  rw [show 2403 + (n - 2403) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2419 < OEIS_A089348_H1.kC_151.length := by
                    change n - 2419 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2419 _ OEIS_A089348_H1.checkC_151 (n - 2419) hlen
                  rw [show 2419 + (n - 2419) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2435 < OEIS_A089348_H1.kC_152.length := by
                  change n - 2435 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2435 _ OEIS_A089348_H1.checkC_152 (n - 2435) hlen
                rw [show 2435 + (n - 2435) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
        · by_cases h_153_164 : n ≤ 2546
          · by_cases h_153_158 : n ≤ 2498
            · by_cases h_153_155 : n ≤ 2482
              · by_cases h_153_154 : n ≤ 2466
                · have hlen : n - 2451 < OEIS_A089348_H1.kC_153.length := by
                    change n - 2451 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2451 _ OEIS_A089348_H1.checkC_153 (n - 2451) hlen
                  rw [show 2451 + (n - 2451) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2467 < OEIS_A089348_H1.kC_154.length := by
                    change n - 2467 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2467 _ OEIS_A089348_H1.checkC_154 (n - 2467) hlen
                  rw [show 2467 + (n - 2467) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2483 < OEIS_A089348_H1.kC_155.length := by
                  change n - 2483 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2483 _ OEIS_A089348_H1.checkC_155 (n - 2483) hlen
                rw [show 2483 + (n - 2483) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2530
              · by_cases h_156_157 : n ≤ 2514
                · have hlen : n - 2499 < OEIS_A089348_H1.kC_156.length := by
                    change n - 2499 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2499 _ OEIS_A089348_H1.checkC_156 (n - 2499) hlen
                  rw [show 2499 + (n - 2499) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2515 < OEIS_A089348_H1.kC_157.length := by
                    change n - 2515 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2515 _ OEIS_A089348_H1.checkC_157 (n - 2515) hlen
                  rw [show 2515 + (n - 2515) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2531 < OEIS_A089348_H1.kC_158.length := by
                  change n - 2531 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2531 _ OEIS_A089348_H1.checkC_158 (n - 2531) hlen
                rw [show 2531 + (n - 2531) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_159_164 : n ≤ 2594
            · by_cases h_159_161 : n ≤ 2578
              · by_cases h_159_160 : n ≤ 2562
                · have hlen : n - 2547 < OEIS_A089348_H1.kC_159.length := by
                    change n - 2547 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2547 _ OEIS_A089348_H1.checkC_159 (n - 2547) hlen
                  rw [show 2547 + (n - 2547) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2563 < OEIS_A089348_H1.kC_160.length := by
                    change n - 2563 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2563 _ OEIS_A089348_H1.checkC_160 (n - 2563) hlen
                  rw [show 2563 + (n - 2563) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2579 < OEIS_A089348_H1.kC_161.length := by
                  change n - 2579 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2579 _ OEIS_A089348_H1.checkC_161 (n - 2579) hlen
                rw [show 2579 + (n - 2579) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_162_164 : n ≤ 2626
              · by_cases h_162_163 : n ≤ 2610
                · have hlen : n - 2595 < OEIS_A089348_H1.kC_162.length := by
                    change n - 2595 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2595 _ OEIS_A089348_H1.checkC_162 (n - 2595) hlen
                  rw [show 2595 + (n - 2595) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2611 < OEIS_A089348_H1.kC_163.length := by
                    change n - 2611 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2611 _ OEIS_A089348_H1.checkC_163 (n - 2611) hlen
                  rw [show 2611 + (n - 2611) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2627 < OEIS_A089348_H1.kC_164.length := by
                  change n - 2627 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2627 _ OEIS_A089348_H1.checkC_164 (n - 2627) hlen
                rw [show 2627 + (n - 2627) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
      · by_cases h_165_187 : n ≤ 2834
        · by_cases h_165_176 : n ≤ 2738
          · by_cases h_165_170 : n ≤ 2690
            · by_cases h_165_167 : n ≤ 2674
              · by_cases h_165_166 : n ≤ 2658
                · have hlen : n - 2643 < OEIS_A089348_H1.kC_165.length := by
                    change n - 2643 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2643 _ OEIS_A089348_H1.checkC_165 (n - 2643) hlen
                  rw [show 2643 + (n - 2643) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2659 < OEIS_A089348_H1.kC_166.length := by
                    change n - 2659 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2659 _ OEIS_A089348_H1.checkC_166 (n - 2659) hlen
                  rw [show 2659 + (n - 2659) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2675 < OEIS_A089348_H1.kC_167.length := by
                  change n - 2675 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2675 _ OEIS_A089348_H1.checkC_167 (n - 2675) hlen
                rw [show 2675 + (n - 2675) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_168_170 : n ≤ 2722
              · by_cases h_168_169 : n ≤ 2706
                · have hlen : n - 2691 < OEIS_A089348_H1.kC_168.length := by
                    change n - 2691 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2691 _ OEIS_A089348_H1.checkC_168 (n - 2691) hlen
                  rw [show 2691 + (n - 2691) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2707 < OEIS_A089348_H1.kC_169.length := by
                    change n - 2707 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2707 _ OEIS_A089348_H1.checkC_169 (n - 2707) hlen
                  rw [show 2707 + (n - 2707) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2723 < OEIS_A089348_H1.kC_170.length := by
                  change n - 2723 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2723 _ OEIS_A089348_H1.checkC_170 (n - 2723) hlen
                rw [show 2723 + (n - 2723) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_171_176 : n ≤ 2786
            · by_cases h_171_173 : n ≤ 2770
              · by_cases h_171_172 : n ≤ 2754
                · have hlen : n - 2739 < OEIS_A089348_H1.kC_171.length := by
                    change n - 2739 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2739 _ OEIS_A089348_H1.checkC_171 (n - 2739) hlen
                  rw [show 2739 + (n - 2739) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2755 < OEIS_A089348_H1.kC_172.length := by
                    change n - 2755 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2755 _ OEIS_A089348_H1.checkC_172 (n - 2755) hlen
                  rw [show 2755 + (n - 2755) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2771 < OEIS_A089348_H1.kC_173.length := by
                  change n - 2771 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2771 _ OEIS_A089348_H1.checkC_173 (n - 2771) hlen
                rw [show 2771 + (n - 2771) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_174_176 : n ≤ 2818
              · by_cases h_174_175 : n ≤ 2802
                · have hlen : n - 2787 < OEIS_A089348_H1.kC_174.length := by
                    change n - 2787 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2787 _ OEIS_A089348_H1.checkC_174 (n - 2787) hlen
                  rw [show 2787 + (n - 2787) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2803 < OEIS_A089348_H1.kC_175.length := by
                    change n - 2803 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2803 _ OEIS_A089348_H1.checkC_175 (n - 2803) hlen
                  rw [show 2803 + (n - 2803) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2819 < OEIS_A089348_H1.kC_176.length := by
                  change n - 2819 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2819 _ OEIS_A089348_H1.checkC_176 (n - 2819) hlen
                rw [show 2819 + (n - 2819) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
        · by_cases h_177_187 : n ≤ 2930
          · by_cases h_177_182 : n ≤ 2882
            · by_cases h_177_179 : n ≤ 2866
              · by_cases h_177_178 : n ≤ 2850
                · have hlen : n - 2835 < OEIS_A089348_H1.kC_177.length := by
                    change n - 2835 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2835 _ OEIS_A089348_H1.checkC_177 (n - 2835) hlen
                  rw [show 2835 + (n - 2835) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2851 < OEIS_A089348_H1.kC_178.length := by
                    change n - 2851 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2851 _ OEIS_A089348_H1.checkC_178 (n - 2851) hlen
                  rw [show 2851 + (n - 2851) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2867 < OEIS_A089348_H1.kC_179.length := by
                  change n - 2867 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2867 _ OEIS_A089348_H1.checkC_179 (n - 2867) hlen
                rw [show 2867 + (n - 2867) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_180_182 : n ≤ 2914
              · by_cases h_180_181 : n ≤ 2898
                · have hlen : n - 2883 < OEIS_A089348_H1.kC_180.length := by
                    change n - 2883 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2883 _ OEIS_A089348_H1.checkC_180 (n - 2883) hlen
                  rw [show 2883 + (n - 2883) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2899 < OEIS_A089348_H1.kC_181.length := by
                    change n - 2899 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2899 _ OEIS_A089348_H1.checkC_181 (n - 2899) hlen
                  rw [show 2899 + (n - 2899) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2915 < OEIS_A089348_H1.kC_182.length := by
                  change n - 2915 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2915 _ OEIS_A089348_H1.checkC_182 (n - 2915) hlen
                rw [show 2915 + (n - 2915) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
          · by_cases h_183_187 : n ≤ 2978
            · by_cases h_183_185 : n ≤ 2962
              · by_cases h_183_184 : n ≤ 2946
                · have hlen : n - 2931 < OEIS_A089348_H1.kC_183.length := by
                    change n - 2931 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2931 _ OEIS_A089348_H1.checkC_183 (n - 2931) hlen
                  rw [show 2931 + (n - 2931) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
                · have hlen : n - 2947 < OEIS_A089348_H1.kC_184.length := by
                    change n - 2947 < 16; omega
                  have hchk := OEIS_A089348_H1.checkBlk_sound 2947 _ OEIS_A089348_H1.checkC_184 (n - 2947) hlen
                  rw [show 2947 + (n - 2947) = n by omega] at hchk
                  exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2963 < OEIS_A089348_H1.kC_185.length := by
                  change n - 2963 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2963 _ OEIS_A089348_H1.checkC_185 (n - 2963) hlen
                rw [show 2963 + (n - 2963) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
            · by_cases h_186_187 : n ≤ 2994
              · have hlen : n - 2979 < OEIS_A089348_H1.kC_186.length := by
                  change n - 2979 < 16; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2979 _ OEIS_A089348_H1.checkC_186 (n - 2979) hlen
                rw [show 2979 + (n - 2979) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
              · have hlen : n - 2995 < OEIS_A089348_H1.kC_187.length := by
                  change n - 2995 < 6; omega
                have hchk := OEIS_A089348_H1.checkBlk_sound 2995 _ OEIS_A089348_H1.checkC_187 (n - 2995) hlen
                rw [show 2995 + (n - 2995) = n by omega] at hchk
                exact OEIS_A089348_H1.checkWit_sound hchk
