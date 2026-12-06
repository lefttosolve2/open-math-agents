import OMAReductions.R_oeis_a375580_R1_H2_R1
import Mathlib

/-!
# Proof of oeis-a375580.R1.H2.R1.H1

Verifies for all `176 < p ≤ 3000` with `p % 24 = 11` an explicit partition
`p = x + y + (p - x - y)` with `x * y * (p - x - y) = k^3` (`by rfl`, zero `native_decide`).
-/

namespace OEIS_A375580_H1

private def checkWit (idx : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let p := 179 + 24 * idx
  let x := w.1; let y := w.2.1; let k := w.2.2
  decide (1 ≤ x) && decide (x ≤ p / 3) && decide (x ≤ y) && decide (y ≤ (p - x) / 2) &&
    decide (k ≤ p) && decide (x * y * (p - x - y) = k ^ 3)

private def checkBlk (start : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: ws => checkWit start w && checkBlk (start + 1) ws

private theorem checkBlk_sound (start : ℕ) (ws : List (ℕ × ℕ × ℕ)) (h : checkBlk start ws = true) :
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

private theorem checkWit_sound {idx : ℕ} {w : ℕ × ℕ × ℕ} (h : checkWit idx w = true) :
    0 < OMA.S_oeis_a375580.a (179 + 24 * idx) := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hx1, hx3⟩, hxy⟩, hy2⟩, hkp⟩, heq⟩
  unfold OMA.S_oeis_a375580.a
  have hinner : 0 < ((Finset.Icc w.1 ((179 + 24 * idx - w.1) / 2)).filter fun y =>
      ∃ k ≤ 179 + 24 * idx, w.1 * y * (179 + 24 * idx - w.1 - y) = k ^ 3).card :=
    Finset.card_pos.mpr ⟨w.2.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxy, hy2⟩, ⟨w.2.2, hkp, heq⟩⟩⟩
  exact lt_of_lt_of_le hinner
    (Finset.single_le_sum (f := fun x => ((Finset.Icc x ((179 + 24 * idx - x) / 2)).filter fun y =>
      ∃ k ≤ 179 + 24 * idx, x * y * (179 + 24 * idx - x - y) = k ^ 3).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hx1, hx3⟩))

private def wC_0 : List (ℕ × ℕ × ℕ) := [(3, 32, 24), (7, 7, 21), (26, 32, 52), (1, 125, 25), (2, 49, 28), (4, 25, 30), (1, 98, 28), (2, 45, 30), (1, 27, 21), (10, 140, 70), (1, 121, 33), (5, 150, 60), (5, 12, 30), (21, 225, 105), (6, 9, 30), (4, 135, 60)]
private theorem checkC_0 : checkBlk 0 wC_0 = true := by rfl
private def wC_1 : List (ℕ × ℕ × ℕ) := [(3, 200, 60), (2, 169, 52), (9, 14, 42), (5, 5, 25), (8, 147, 84), (20, 325, 130), (2, 225, 60), (1, 1, 9), (1, 338, 52), (2, 9, 24), (5, 98, 70), (26, 125, 130), (6, 45, 60), (1, 361, 57), (3, 392, 84), (13, 260, 130)]
private theorem checkC_1 : checkBlk 16 wC_1 = true := by rfl
private def wC_2 : List (ℕ × ℕ × ℕ) := [(2, 245, 70), (2, 361, 76), (5, 180, 90), (9, 324, 126), (11, 64, 88), (2, 36, 42), (3, 512, 96), (1, 250, 60), (2, 12, 30), (6, 32, 60), (1, 500, 70), (4, 289, 102), (5, 15, 45), (5, 225, 105), (40, 275, 220), (2, 25, 40)]
private theorem checkC_2 : checkBlk 32 wC_2 = true := by rfl
private def wC_3 : List (ℕ × ℕ × ℕ) := [(1, 7, 21), (30, 45, 120), (1, 676, 78), (8, 64, 88), (1, 54, 42), (2, 324, 90), (5, 30, 60), (2, 125, 70), (3, 720, 120), (17, 153, 153), (5, 725, 145), (2, 729, 108), (9, 23, 69), (5, 338, 130), (25, 270, 210), (32, 784, 280)]
private theorem checkC_3 : checkBlk 48 wC_3 = true := by rfl
private def wC_4 : List (ℕ × ℕ × ℕ) := [(1, 256, 72), (74, 740, 370), (3, 792, 132), (2, 21, 42), (9, 68, 102), (64, 448, 336), (14, 81, 126), (23, 529, 253), (32, 750, 300), (24, 576, 264), (2, 961, 124), (4, 625, 150), (2, 972, 126), (25, 242, 220), (1, 2, 16), (1, 918, 102)]
private theorem checkC_4 : checkBlk 64 wC_4 = true := by rfl
private def wC_5 : List (ℕ × ℕ × ℕ) := [(8, 867, 204), (3, 320, 120), (2, 117, 78), (1, 945, 105), (3, 144, 96), (5, 864, 180), (26, 169, 208), (8, 72, 108), (2, 588, 126), (5, 105, 105), (8, 1000, 220), (18, 245, 210), (2, 81, 72), (4, 841, 174), (3, 128, 96), (3, 512, 144)]
private theorem checkC_5 : checkBlk 80 wC_5 = true := by rfl
private def wC_6 : List (ℕ × ℕ × ℕ) := [(5, 28, 70), (27, 432, 288), (16, 800, 280), (2, 1184, 148), (3, 1008, 168), (2, 9, 36), (2, 1125, 150), (11, 165, 165), (1, 28, 42), (2, 500, 130), (17, 972, 306), (134, 201, 402), (1, 108, 66), (29, 243, 261), (3, 72, 84), (5, 363, 165)]
private theorem checkC_6 : checkBlk 96 wC_6 = true := by rfl
private def wC_7 : List (ℕ × ℕ × ℕ) := [(32, 189, 252), (5, 486, 180), (1, 992, 124), (2, 121, 88), (5, 900, 210), (5, 882, 210)]
private theorem checkC_7 : checkBlk 112 wC_7 = true := by rfl

end OEIS_A375580_H1

theorem OMA.solution : OMA.R_oeis_a375580_R1_H2_R1.H1 := by
  intro p hp _ h176 h24 _ _
  have hp_eq : 179 + 24 * ((p - 179) / 24) = p := by omega
  have hle : (p - 179) / 24 ≤ 117 := by omega
  rw [← hp_eq]
  set idx := (p - 179) / 24
  by_cases h_0_7 : idx ≤ 63
  · by_cases h_0_3 : idx ≤ 31
    · by_cases h_0_1 : idx ≤ 15
      · have hlen : idx - 0 < OEIS_A375580_H1.wC_0.length := by
          change idx - 0 < 16; omega
        have hchk := OEIS_A375580_H1.checkBlk_sound 0 _ OEIS_A375580_H1.checkC_0 (idx - 0) hlen
        rw [show 0 + (idx - 0) = idx by omega] at hchk
        exact OEIS_A375580_H1.checkWit_sound hchk
      · have hlen : idx - 16 < OEIS_A375580_H1.wC_1.length := by
          change idx - 16 < 16; omega
        have hchk := OEIS_A375580_H1.checkBlk_sound 16 _ OEIS_A375580_H1.checkC_1 (idx - 16) hlen
        rw [show 16 + (idx - 16) = idx by omega] at hchk
        exact OEIS_A375580_H1.checkWit_sound hchk
    · by_cases h_2_3 : idx ≤ 47
      · have hlen : idx - 32 < OEIS_A375580_H1.wC_2.length := by
          change idx - 32 < 16; omega
        have hchk := OEIS_A375580_H1.checkBlk_sound 32 _ OEIS_A375580_H1.checkC_2 (idx - 32) hlen
        rw [show 32 + (idx - 32) = idx by omega] at hchk
        exact OEIS_A375580_H1.checkWit_sound hchk
      · have hlen : idx - 48 < OEIS_A375580_H1.wC_3.length := by
          change idx - 48 < 16; omega
        have hchk := OEIS_A375580_H1.checkBlk_sound 48 _ OEIS_A375580_H1.checkC_3 (idx - 48) hlen
        rw [show 48 + (idx - 48) = idx by omega] at hchk
        exact OEIS_A375580_H1.checkWit_sound hchk
  · by_cases h_4_7 : idx ≤ 95
    · by_cases h_4_5 : idx ≤ 79
      · have hlen : idx - 64 < OEIS_A375580_H1.wC_4.length := by
          change idx - 64 < 16; omega
        have hchk := OEIS_A375580_H1.checkBlk_sound 64 _ OEIS_A375580_H1.checkC_4 (idx - 64) hlen
        rw [show 64 + (idx - 64) = idx by omega] at hchk
        exact OEIS_A375580_H1.checkWit_sound hchk
      · have hlen : idx - 80 < OEIS_A375580_H1.wC_5.length := by
          change idx - 80 < 16; omega
        have hchk := OEIS_A375580_H1.checkBlk_sound 80 _ OEIS_A375580_H1.checkC_5 (idx - 80) hlen
        rw [show 80 + (idx - 80) = idx by omega] at hchk
        exact OEIS_A375580_H1.checkWit_sound hchk
    · by_cases h_6_7 : idx ≤ 111
      · have hlen : idx - 96 < OEIS_A375580_H1.wC_6.length := by
          change idx - 96 < 16; omega
        have hchk := OEIS_A375580_H1.checkBlk_sound 96 _ OEIS_A375580_H1.checkC_6 (idx - 96) hlen
        rw [show 96 + (idx - 96) = idx by omega] at hchk
        exact OEIS_A375580_H1.checkWit_sound hchk
      · have hlen : idx - 112 < OEIS_A375580_H1.wC_7.length := by
          change idx - 112 < 6; omega
        have hchk := OEIS_A375580_H1.checkBlk_sound 112 _ OEIS_A375580_H1.checkC_7 (idx - 112) hlen
        rw [show 112 + (idx - 112) = idx by omega] at hchk
        exact OEIS_A375580_H1.checkWit_sound hchk
