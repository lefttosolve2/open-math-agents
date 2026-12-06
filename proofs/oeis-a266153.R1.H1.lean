import OMAReductions.R_oeis_a266153_R1
import Mathlib

/-!
# Proof of oeis-a266153.R1.H1

Verifies for every `0 < n ≤ 1000` an explicit positive triple `(x, y, z)` satisfying
`y ^ 3 = x ^ 4 + z ^ 2 + n` (`by rfl`, zero `native_decide`).
-/

namespace OEIS_A266153_H1

private def checkWit (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < w.1) && decide (0 < w.2.1) && decide (0 < w.2.2) &&
    decide (w.2.1 ^ 3 = w.1 ^ 4 + w.2.2 ^ 2 + n)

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

private theorem checkWit_sound {n : ℕ} {w : ℕ × ℕ × ℕ} (h : checkWit n w = true) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ y ^ 3 = x ^ 4 + z ^ 2 + n := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨w.1, w.2.1, w.2.2, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private def wC_0 : List (ℕ × ℕ × ℕ) := [(1, 3, 5), (2, 3, 3), (1, 2, 2), (2, 6, 14), (4, 13, 44), (1, 2, 1), (2, 3, 2), (3, 5, 6), (2, 5, 10), (1, 3, 4), (5, 28, 146), (2, 4, 6), (7, 15, 31), (1, 4, 7), (4, 10, 27), (10, 33, 161)]
private theorem checkC_0 : checkBlk 1 wC_0 = true := by rfl
private def wC_1 : List (ℕ × ℕ × ℕ) := [(1, 3, 3), (1, 7, 18), (3, 5, 5), (32, 238, 3526), (11, 31, 123), (1, 3, 2), (2, 4, 5), (1, 5, 10), (1, 3, 1), (6, 11, 3), (1, 4, 6), (2, 5, 9), (2, 21, 96), (5, 11, 26), (2, 6, 13), (2, 4, 4)]
private theorem checkC_1 : checkBlk 17 wC_1 = true := by rfl
private def wC_2 : List (ℕ × ℕ × ℕ) := [(4, 17, 68), (1, 11, 36), (3, 5, 3), (4, 98, 970), (3, 7, 15), (1, 4, 5), (2, 4, 3), (3, 5, 2), (39, 147, 929), (4, 19, 81), (1, 5, 9), (2, 4, 2), (2, 5, 8), (1, 6, 13), (1, 4, 4), (5, 29, 154)]
private theorem checkC_2 : checkBlk 33 wC_2 = true := by rfl
private def wC_3 : List (ℕ × ℕ × ℕ) := [(5, 75, 649), (78, 1011, 31565), (4, 7, 6), (1, 9, 26), (1, 7, 17), (1, 4, 3), (2, 8, 21), (2, 6, 12), (17, 59, 349), (3, 47, 322), (1, 4, 2), (1, 5, 8), (19, 71, 477), (1, 4, 1), (5, 17, 65), (13, 45, 250)]
private theorem checkC_3 : checkBlk 49 wC_3 = true := by rfl
private def wC_4 : List (ℕ × ℕ × ℕ) := [(2, 13, 46), (3, 7, 14), (7, 18, 58), (5, 9, 6), (3, 175, 2315), (1, 8, 21), (1, 6, 12), (3, 9, 24), (2, 5, 6), (7, 15, 30), (1, 5, 7), (22, 93, 755), (5, 103, 1045), (4, 7, 3), (2, 6, 11), (1, 13, 46)]
private theorem checkC_4 : checkBlk 65 wC_4 = true := by rfl
private def wC_5 : List (ℕ × ℕ × ℕ) := [(5, 11, 25), (1, 27, 140), (4, 7, 2), (2, 5, 5), (77, 375, 4193), (3, 6, 7), (4, 8, 13), (1, 5, 6), (3, 59, 453), (2, 11, 35), (3, 13, 45), (4, 13, 43), (2, 5, 4), (1, 6, 11), (5, 9, 3), (2, 8, 20)]
private theorem checkC_5 : checkBlk 81 wC_5 = true := by rfl
private def wC_6 : List (ℕ × ℕ × ℕ) := [(80, 413, 5430), (52, 379, 6865), (1, 5, 5), (2, 5, 3), (5, 55, 407), (2, 7, 15), (1, 9, 25), (6, 30, 160), (2, 5, 2), (4, 27, 139), (3, 8, 18), (1, 5, 4), (36, 145, 1170), (3, 6, 5), (1, 8, 20), (4, 8, 12)]
private theorem checkC_6 : checkBlk 97 wC_6 = true := by rfl
private def wC_7 : List (ℕ × ℕ × ℕ) := [(41, 187, 1927), (4, 11, 31), (1, 5, 3), (5, 25, 122), (1, 7, 15), (3, 7, 12), (2, 6, 9), (1, 5, 2), (7, 27, 131), (24, 99, 799), (1, 5, 1), (8, 21, 71), (1, 15, 57), (3, 6, 3), (1, 12, 40), (5, 13, 38)]
private theorem checkC_7 : checkBlk 113 wC_7 = true := by rfl
private def wC_8 : List (ℕ × ℕ × ℕ) := [(9, 19, 13), (5, 11, 24), (3, 6, 2), (2, 197, 2765), (7, 15, 29), (1, 6, 9), (2, 8, 19), (2, 6, 8), (2, 9, 24), (1, 47, 322), (9, 29, 133), (14, 36, 90), (3, 7, 11), (3, 8, 17), (2, 10, 29), (11, 29, 98)]
private theorem checkC_8 : checkBlk 129 wC_8 = true := by rfl
private def wC_9 : List (ℕ × ℕ × ℕ) := [(1, 195, 2723), (1, 7, 14), (7, 14, 14), (14, 50, 294), (4, 9, 18), (1, 8, 19), (1, 6, 8), (1, 9, 24), (13, 35, 119), (9, 19, 12), (3, 21, 95), (4, 8, 10), (8, 33, 178), (2, 7, 13), (2, 11, 34), (22, 81, 545)]
private theorem checkC_9 : checkBlk 145 wC_9 = true := by rfl
private def wC_10 : List (ℕ × ℕ × ℕ) := [(3, 11, 33), (3, 7, 10), (3, 14, 50), (2, 6, 6), (7, 31, 165), (1, 6, 7), (8, 28, 133), (4, 10, 24), (4, 21, 94), (3, 83, 756), (1, 13, 45), (2, 8, 18), (1, 7, 13), (1, 11, 34), (2, 6, 5), (4, 12, 36)]
private theorem checkC_10 : checkBlk 161 wC_10 = true := by rfl
private def wC_11 : List (ℕ × ℕ × ℕ) := [(5, 11, 23), (57, 347, 5588), (1, 6, 6), (3, 13, 44), (3, 7, 9), (7, 18, 57), (2, 7, 12), (2, 6, 4), (13, 75, 627), (13, 47, 274), (1, 8, 18), (13, 37, 148), (3, 39, 243), (1, 6, 5), (2, 6, 3), (4, 8, 8)]
private theorem checkC_11 : checkBlk 177 wC_11 = true := by rfl
private def wC_12 : List (ℕ × ℕ × ℕ) := [(114, 557, 1978), (133, 679, 382), (9, 58, 434), (2, 6, 2), (12, 77, 660), (1, 7, 12), (1, 6, 4), (2, 10, 28), (10, 101, 1010), (191, 1299, 29344), (3, 12, 38), (6, 40, 250), (3, 23, 109), (1, 6, 3), (2, 8, 17), (3, 17, 68)]
private theorem checkC_12 : checkBlk 193 wC_12 = true := by rfl
private def wC_13 : List (ℕ × ℕ × ℕ) := [(14, 61, 434), (66, 283, 1921), (1, 6, 2), (14, 34, 26), (3, 7, 7), (1, 6, 1), (1, 10, 28), (6, 58, 440), (4, 9, 16), (52, 195, 321), (12, 31, 94), (4, 8, 6), (1, 7, 11), (1, 8, 17), (6, 14, 35), (10, 24, 60)]
private theorem checkC_13 : checkBlk 209 wC_13 = true := by rfl
private def wC_14 : List (ℕ × ℕ × ℕ) := [(6, 13, 26), (3, 7, 6), (2, 7, 10), (2, 14, 50), (2, 9, 22), (6, 15, 43), (4, 8, 5), (38, 174, 1784), (7, 19, 65), (4, 11, 29), (3, 8, 14), (6, 12, 14), (3, 7, 5), (1, 15, 56), (4, 34, 197), (2, 8, 16)]
private theorem checkC_14 : checkBlk 225 wC_14 = true := by rfl
private def wC_15 : List (ℕ × ℕ × ℕ) := [(1, 11, 33), (1, 7, 10), (3, 10, 26), (1, 9, 22), (2, 13, 44), (2, 7, 9), (4, 8, 3), (3, 9, 20), (9, 19, 7), (5, 15, 50), (1, 16, 62), (4, 8, 2), (3, 7, 3), (5, 10, 11), (1, 8, 16), (13, 77, 654)]
private theorem checkC_15 : checkBlk 241 wC_15 = true := by rfl
private def wC_16 : List (ℕ × ℕ × ℕ) := [(5, 51, 363), (3, 7, 2), (11, 30, 110), (4, 10, 22), (1, 7, 9), (3, 8, 13), (2, 7, 8), (34, 250, 3780), (5, 11, 21), (5, 31, 170), (3, 13, 43), (2, 12, 38), (3, 15, 55), (1, 10, 27), (2, 8, 15), (2, 9, 21)]
private theorem checkC_16 : checkBlk 257 wC_16 = true := by rfl
private def wC_17 : List (ℕ × ℕ × ℕ) := [(2, 17, 68), (10, 27, 97), (5, 10, 10), (5, 13, 36), (4, 9, 14), (1, 7, 8), (4, 14, 47), (12, 38, 184), (3, 27, 139), (2, 19, 81), (1, 12, 38), (13, 49, 298), (1, 23, 109), (1, 8, 15), (3, 8, 12), (6, 12, 12)]
private theorem checkC_17 : checkBlk 273 wC_17 = true := by rfl
private def wC_18 : List (ℕ × ℕ × ℕ) := [(3, 11, 31), (4, 43, 281), (2, 7, 6), (6, 14, 34), (1, 7, 7), (3, 10, 25), (7, 18, 56), (10, 25, 73), (1, 19, 81), (7, 15, 26), (7, 21, 81), (2, 8, 14), (4, 17, 66), (2, 7, 5), (4, 10, 21), (4, 9, 13)]
private theorem checkC_18 : checkBlk 289 wC_18 = true := by rfl
private def wC_19 : List (ℕ × ℕ × ℕ) := [(5, 19, 77), (1, 7, 6), (7, 14, 6), (2, 10, 26), (8, 41, 254), (3, 8, 11), (2, 7, 4), (14, 34, 24), (2, 9, 20), (19, 79, 602), (1, 8, 14), (4, 12, 34), (1, 7, 5), (2, 7, 3), (5, 12, 28), (13, 33, 84)]
private theorem checkC_19 : checkBlk 305 wC_19 = true := by rfl
private def wC_20 : List (ℕ × ℕ × ℕ) := [(13, 43, 225), (18, 83, 683), (2, 7, 2), (3, 9, 18), (6, 13, 24), (1, 7, 4), (2, 8, 13), (1, 9, 20), (4, 9, 12), (13, 31, 30), (3, 8, 10), (6, 12, 10), (1, 7, 3), (7, 14, 3), (5, 16, 56), (94, 761, 19043)]
private theorem checkC_20 : checkBlk 321 wC_20 = true := by rfl
private def wC_21 : List (ℕ × ℕ × ℕ) := [(4, 33, 188), (1, 7, 2), (5, 10, 6), (2, 18, 74), (1, 7, 1), (1, 8, 13), (3, 10, 24), (4, 10, 20), (5, 11, 19), (4, 11, 27), (1, 13, 43), (4, 20, 86), (1, 15, 55), (3, 8, 9), (3, 12, 36), (2, 8, 12)]
private theorem checkC_21 : checkBlk 337 wC_21 = true := by rfl
private def wC_22 : List (ℕ × ℕ × ℕ) := [(9, 27, 113), (2, 11, 31), (5, 14, 42), (4, 21, 93), (7, 23, 97), (1, 12, 37), (3, 9, 17), (13, 41, 200), (1, 27, 139), (4, 19, 79), (1, 29, 155), (30, 125, 1069), (14, 193, 2674), (5, 10, 3), (1, 8, 12), (6, 12, 8)]
private theorem checkC_22 : checkBlk 353 wC_22 = true := by rfl
private def wC_23 : List (ℕ × ℕ × ℕ) := [(1, 11, 31), (6, 35, 203), (5, 10, 2), (6, 13, 23), (4, 9, 10), (1, 10, 25), (2, 8, 11), (8, 17, 21), (7, 43, 277), (3, 15, 54), (6, 19, 72), (4, 28, 146), (8, 53, 380), (3, 8, 7), (4, 10, 19), (140, 1145, 33421)]
private theorem checkC_23 : checkBlk 369 wC_23 = true := by rfl
private def wC_24 : List (ℕ × ℕ × ℕ) := [(61, 243, 709), (23, 91, 688), (39, 133, 197), (24, 85, 531), (2, 9, 18), (1, 8, 11), (4, 42, 271), (3, 9, 16), (14, 197, 2758), (19, 51, 44), (3, 8, 6), (2, 8, 10), (16, 53, 288), (6, 15, 41), (4, 11, 26), (50, 185, 285)]
private theorem checkC_24 : checkBlk 385 wC_24 = true := by rfl
private def wC_25 : List (ℕ × ℕ × ℕ) := [(16, 397, 7906), (9, 103, 1042), (10, 23, 42), (1, 9, 18), (6, 25, 118), (3, 8, 5), (6, 12, 5), (2, 10, 24), (4, 9, 8), (131, 675, 3612), (1, 8, 10), (8, 29, 141), (15, 39, 91), (1, 26, 131), (2, 8, 9), (2, 12, 36)]
private theorem checkC_25 : checkBlk 401 wC_25 = true := by rfl
private def wC_26 : List (ℕ × ℕ × ℕ) := [(5, 11, 17), (11, 27, 68), (5, 22, 98), (4, 10, 18), (17, 47, 141), (3, 8, 3), (3, 9, 15), (2, 9, 17), (21, 195, 2687), (28, 107, 781), (3, 8, 2), (6, 12, 2), (9, 31, 151), (1, 8, 9), (1, 12, 36), (2, 8, 8)]
private theorem checkC_26 : checkBlk 417 wC_26 = true := by rfl
private def wC_27 : List (ℕ × ℕ × ℕ) := [(7, 155, 1929), (10, 115, 1229), (3, 10, 22), (12, 62, 466), (4, 9, 6), (5, 14, 41), (1, 9, 17), (6, 18, 64), (10, 25, 72), (21, 79, 546), (2, 15, 54), (5, 17, 62), (7, 15, 23), (5, 15, 48), (1, 8, 8), (4, 9, 5)]
private theorem checkC_27 : checkBlk 433 wC_27 = true := by rfl
private def wC_28 : List (ℕ × ℕ × ℕ) := [(39, 171, 1639), (4, 11, 25), (20, 123, 1304), (3, 9, 14), (70, 329, 3406), (3, 14, 47), (2, 10, 23), (8, 17, 19), (2, 9, 16), (1, 15, 54), (8, 19, 48), (2, 8, 6), (2, 37, 224), (1, 8, 7), (4, 14, 45), (4, 9, 3)]
private theorem checkC_28 : checkBlk 449 wC_28 = true := by rfl
private def wC_29 : List (ℕ × ℕ × ℕ) := [(10, 29, 118), (3, 11, 28), (6, 23, 102), (8, 22, 78), (4, 9, 2), (1, 10, 23), (2, 8, 5), (1, 9, 16), (23, 67, 143), (2, 11, 29), (1, 8, 6), (4, 16, 58), (41, 143, 313), (3, 10, 21), (3, 9, 13), (2, 8, 4)]
private theorem checkC_29 : checkBlk 465 wC_29 = true := by rfl
private def wC_30 : List (ℕ × ℕ × ℕ) := [(5, 11, 15), (13, 39, 174), (5, 13, 33), (8, 26, 114), (3, 15, 53), (1, 8, 5), (2, 8, 3), (2, 9, 15), (1, 11, 29), (7, 15, 22), (3, 12, 34), (2, 8, 2), (8, 17, 18), (7, 31, 164), (1, 8, 4), (6, 16, 48)]
private theorem checkC_30 : checkBlk 481 wC_30 = true := by rfl
private def wC_31 : List (ℕ × ℕ × ℕ) := [(4, 13, 38), (34, 115, 429), (4, 11, 24), (2, 10, 22), (6, 13, 20), (1, 8, 3), (1, 9, 15), (3, 9, 12), (3, 115, 1233), (15, 63, 446), (1, 8, 2), (2, 45, 301), (11, 31, 121), (1, 8, 1), (4, 12, 31), (8, 24, 96)]
private theorem checkC_31 : checkBlk 497 wC_31 = true := by rfl
private def wC_32 : List (ℕ × ℕ × ℕ) := [(19, 115, 1179), (9, 91, 864), (1, 10, 22), (3, 13, 40), (2, 9, 14), (4, 15, 51), (3, 10, 20), (10, 26, 84), (3, 11, 27), (6, 19, 71), (3, 20, 86), (18, 84, 698), (20, 949, 29232), (15, 38, 61), (3, 9, 11), (8, 17, 17)]
private theorem checkC_32 : checkBlk 513 wC_32 = true := by rfl
private def wC_33 : List (ℕ × ℕ × ℕ) := [(19, 59, 273), (12, 35, 147), (2, 11, 28), (1, 9, 14), (7, 15, 21), (1, 14, 47), (4, 18, 71), (5, 21, 90), (5, 11, 13), (39, 287, 4618), (7, 16, 34), (6, 13, 19), (5, 15, 47), (13, 34, 101), (2, 10, 21), (2, 9, 13)]
private theorem checkC_33 : checkBlk 529 wC_33 = true := by rfl
private def wC_34 : List (ℕ × ℕ × ℕ) := [(1, 43, 281), (1, 11, 28), (3, 14, 46), (3, 9, 10), (1, 31, 171), (2, 15, 53), (16, 51, 258), (4, 14, 44), (11, 27, 67), (8, 19, 47), (5, 16, 54), (2, 12, 34), (15, 143, 1695), (1, 10, 21), (1, 9, 13), (11, 33, 144)]
private theorem checkC_34 : checkBlk 545 wC_34 = true := by rfl
private def wC_35 : List (ℕ × ℕ × ℕ) := [(4, 17, 64), (5, 11, 12), (5, 42, 270), (14, 34, 18), (1, 15, 53), (3, 42, 271), (3, 9, 9), (24, 82, 468), (2, 9, 12), (19, 83, 664), (1, 12, 34), (4, 12, 30), (14, 37, 108), (3, 11, 26), (4, 10, 13), (7, 17, 44)]
private theorem checkC_35 : checkBlk 561 wC_35 = true := by rfl
private def wC_36 : List (ℕ × ℕ × ℕ) := [(6, 13, 18), (9, 27, 112), (8, 59, 448), (8, 18, 34), (2, 13, 40), (1, 38, 233), (5, 18, 68), (1, 9, 12), (5, 11, 11), (2, 11, 27), (11, 28, 82), (2, 20, 86), (25, 87, 517), (3, 15, 52), (4, 11, 22), (2, 9, 11)]
private theorem checkC_36 : checkBlk 577 wC_36 = true := by rfl
private def wC_37 : List (ℕ × ℕ × ℕ) := [(6, 29, 150), (4, 35, 205), (3, 10, 18), (1, 13, 40), (24, 73, 238), (5, 14, 39), (3, 9, 7), (4, 10, 12), (1, 11, 27), (2, 19, 79), (1, 20, 86), (4, 36, 214), (5, 31, 169), (5, 11, 10), (1, 9, 11), (11, 49, 320)]
private theorem checkC_37 : checkBlk 593 wC_37 = true := by rfl
private def wC_38 : List (ℕ × ℕ × ℕ) := [(5, 19, 75), (4, 1155, 39253), (5, 13, 31), (3, 9, 6), (2, 9, 10), (1, 16, 59), (14, 35, 62), (10, 30, 128), (1, 19, 79), (31, 175, 2106), (5, 12, 22), (6, 20, 78), (8, 17, 14), (7, 18, 53), (3, 9, 5), (24, 160, 1940)]
private theorem checkC_38 : checkBlk 609 wC_38 = true := by rfl
private def wC_39 : List (ℕ × ℕ × ℕ) := [(3, 11, 25), (4, 51, 363), (1, 14, 46), (1, 9, 10), (28, 361, 6814), (3, 10, 17), (4, 12, 29), (2, 9, 9), (24, 169, 2120), (4, 11, 21), (6, 15, 38), (2, 53, 385), (3, 23, 107), (1, 10, 19), (3, 9, 3), (6, 25, 117)]
private theorem checkC_39 : checkBlk 625 wC_39 = true := by rfl
private def wC_40 : List (ℕ × ℕ × ℕ) := [(7, 27, 129), (5, 11, 8), (36, 119, 70), (3, 9, 2), (4, 13, 36), (10, 23, 39), (1, 9, 9), (8, 17, 13), (2, 9, 8), (7, 15, 18), (3, 16, 58), (13, 33, 82), (10, 37, 200), (1, 11, 26), (2, 15, 52), (10, 33, 159)]
private theorem checkC_40 : checkBlk 641 wC_40 = true := by rfl
private def wC_41 : List (ℕ × ℕ × ℕ) := [(5, 11, 7), (4, 27, 137), (23, 70, 250), (2, 10, 18), (12, 41, 218), (5, 12, 21), (3, 10, 16), (1, 9, 8), (46, 373, 6886), (1, 223, 3330), (9, 29, 131), (4, 37, 223), (2, 49, 342), (5, 11, 6), (7, 16, 32), (3, 13, 38)]
private theorem checkC_41 : checkBlk 657 wC_41 = true := by rfl
private def wC_42 : List (ℕ × ℕ × ℕ) := [(8, 17, 12), (3, 11, 24), (1, 10, 18), (6, 13, 15), (2, 9, 6), (7, 22, 87), (1, 9, 7), (4, 10, 8), (5, 11, 5), (6, 59, 451), (19, 52, 98), (6, 16, 46), (7, 15, 17), (3, 12, 31), (1, 17, 65), (2, 9, 5)]
private theorem checkC_42 : checkBlk 673 wC_42 = true := by rfl
private def wC_43 : List (ℕ × ℕ × ℕ) := [(4, 141, 1674), (2, 11, 25), (26, 107, 876), (1, 9, 6), (3, 15, 51), (3, 10, 15), (2, 10, 17), (8, 17, 11), (2, 9, 4), (6, 27, 133), (7, 20, 70), (10, 29, 117), (6, 17, 54), (5, 11, 2), (1, 9, 5), (2, 9, 3)]
private theorem checkC_43 : checkBlk 689 wC_43 = true := by rfl
private def wC_44 : List (ℕ × ℕ × ℕ) := [(1, 11, 25), (9, 23, 70), (23, 69, 219), (4, 10, 6), (2, 9, 2), (1, 10, 17), (8, 26, 113), (1, 9, 4), (8, 25, 104), (4, 11, 19), (5, 21, 89), (4, 13, 35), (8, 17, 10), (1, 14, 45), (1, 9, 3), (10, 49, 327)]
private theorem checkC_44 : checkBlk 705 wC_44 = true := by rfl
private def wC_45 : List (ℕ × ℕ × ℕ) := [(3, 11, 23), (57, 1083, 35492), (3, 10, 14), (1, 9, 2), (5, 15, 45), (5, 23, 104), (1, 9, 1), (2, 10, 16), (19, 91, 789), (9, 31, 150), (5, 13, 29), (6, 13, 13), (13, 47, 273), (7, 16, 31), (4, 10, 3), (3, 17, 64)]
private theorem checkC_45 : checkBlk 721 wC_45 = true := by rfl
private def wC_46 : List (ℕ × ℕ × ℕ) := [(2, 13, 38), (8, 19, 45), (2, 11, 24), (4, 10, 2), (7, 23, 95), (5, 12, 19), (1, 10, 16), (14, 34, 12), (27, 83, 199), (13, 31, 22), (3, 12, 30), (7, 17, 42), (7, 15, 15), (3, 10, 13), (4, 11, 18), (1, 13, 38)]
private theorem checkC_46 : checkBlk 737 wC_46 = true := by rfl
private def wC_47 : List (ℕ × ℕ × ℕ) := [(8, 17, 8), (1, 11, 24), (1, 30, 162), (10, 50, 338), (6, 13, 12), (2, 15, 51), (2, 10, 15), (20, 66, 356), (8, 37, 214), (22, 107, 995), (9, 20, 26), (9, 21, 44), (9, 223, 3329), (3, 11, 22), (5, 16, 52), (8, 17, 7)]
private theorem checkC_47 : checkBlk 753 wC_47 = true := by rfl
private def wC_48 : List (ℕ × ℕ × ℕ) := [(3, 35, 205), (13, 43, 224), (31, 98, 130), (6, 14, 26), (1, 15, 51), (1, 10, 15), (3, 10, 12), (7, 21, 78), (81, 979, 29921), (7, 15, 14), (5, 12, 18), (6, 13, 11), (8, 17, 6), (7, 28, 137), (6, 15, 36), (2, 41, 261)]
private theorem checkC_48 : checkBlk 769 wC_48 = true := by rfl
private def wC_49 : List (ℕ × ℕ × ℕ) := [(4, 13, 34), (2, 11, 23), (9, 38, 218), (2, 10, 14), (13, 31, 21), (1, 18, 71), (10, 60, 453), (2, 14, 44), (9, 59, 445), (3, 15, 50), (7, 16, 30), (4, 12, 26), (135, 1527, 56819), (3, 10, 11), (4, 24, 113), (18, 60, 332)]
private theorem checkC_49 : checkBlk 785 wC_49 = true := by rfl
private def wC_50 : List (ℕ × ℕ × ℕ) := [(1, 11, 23), (6, 19, 69), (1, 10, 14), (20, 109, 1065), (7, 15, 13), (3, 12, 29), (1, 14, 44), (6, 17, 53), (3, 11, 21), (3, 31, 170), (3, 56, 418), (2, 12, 30), (4, 17, 62), (5, 12, 17), (2, 10, 13), (1, 17, 64)]
private theorem checkC_50 : checkBlk 801 wC_50 = true := by rfl
private def wC_51 : List (ℕ × ℕ × ℕ) := [(11, 27, 65), (21, 75, 476), (3, 10, 10), (3, 13, 36), (7, 31, 163), (5, 26, 127), (5, 14, 36), (14, 34, 8), (542, 6041, 366280), (27, 431, 8918), (1, 12, 30), (4, 32, 178), (13, 39, 173), (1, 10, 13), (2, 11, 22), (5, 81, 728)]
private theorem checkC_51 : checkBlk 817 wC_51 = true := by rfl
private def wC_52 : List (ℕ × ℕ × ℕ) := [(3, 27, 137), (2, 35, 205), (19, 78, 586), (8, 18, 30), (6, 13, 8), (3, 10, 9), (5, 25, 119), (2, 10, 12), (4, 521, 11892), (19, 319, 5686), (5, 13, 27), (12, 29, 53), (9, 23, 69), (1, 11, 22), (4, 12, 25), (105, 513, 3668)]
private theorem checkC_52 : checkBlk 833 wC_52 = true := by rfl
private def wC_53 : List (ℕ × ℕ × ℕ) := [(3, 19, 77), (3, 11, 20), (3, 18, 70), (4, 13, 33), (7, 15, 11), (6, 15, 35), (1, 10, 12), (9, 41, 248), (11, 43, 253), (7, 19, 60), (2, 15, 50), (36, 120, 218), (17, 71, 523), (25, 111, 988), (2, 10, 11), (6, 16, 44)]
private theorem checkC_53 : checkBlk 849 wC_53 = true := by rfl
private def wC_54 : List (ℕ × ℕ × ℕ) := [(6, 13, 6), (2, 51, 363), (19, 53, 133), (16, 90, 814), (13, 31, 19), (3, 10, 7), (2, 12, 29), (6, 14, 24), (6, 25, 116), (2, 11, 21), (2, 31, 170), (6, 13, 5), (17, 63, 407), (1, 10, 11), (4, 11, 14), (17, 45, 82)]
private theorem checkC_54 : checkBlk 865 wC_54 = true := by rfl
private def wC_55 : List (ℕ × ℕ × ℕ) := [(1, 51, 363), (8, 43, 273), (3, 10, 6), (2, 10, 10), (2, 13, 36), (1, 12, 29), (3, 33, 187), (4, 14, 40), (1, 11, 21), (1, 31, 170), (3, 13, 35), (6, 13, 3), (3, 15, 49), (3, 10, 5), (8, 18, 29), (4, 12, 24)]
private theorem checkC_55 : checkBlk 881 wC_55 = true := by rfl
private def wC_56 : List (ℕ × ℕ × ℕ) := [(6, 13, 2), (2, 27, 137), (1, 10, 10), (1, 13, 36), (5, 15, 43), (6, 39, 239), (2, 10, 9), (6, 26, 124), (5, 19, 73), (4, 11, 13), (5, 12, 14), (10, 24, 54), (6, 21, 84), (3, 10, 3), (7, 16, 28), (7, 17, 40)]
private theorem checkC_56 : checkBlk 897 wC_56 = true := by rfl
private def wC_57 : List (ℕ × ℕ × ℕ) := [(6, 17, 52), (2, 19, 77), (3, 10, 2), (2, 18, 70), (4, 13, 32), (1, 10, 9), (6, 14, 23), (2, 10, 8), (14, 41, 172), (19, 99, 916), (6, 15, 34), (4, 16, 54), (7, 15, 7), (3, 11, 18), (8, 22, 75), (2, 12, 28)]
private theorem checkC_57 : checkBlk 913 wC_57 = true := by rfl
private def wC_58 : List (ℕ × ℕ × ℕ) := [(1, 19, 77), (1, 11, 20), (4, 11, 12), (4, 42, 270), (5, 23, 103), (5, 12, 13), (1, 10, 8), (4, 17, 61), (27, 179, 2281), (7, 15, 6), (6, 19, 68), (8, 21, 65), (13, 31, 17), (10, 23, 35), (1, 12, 28), (2, 16, 56)]
private theorem checkC_58 : checkBlk 929 wC_58 = true := by rfl
private def wC_59 : List (ℕ × ℕ × ℕ) := [(24, 145, 1648), (8, 27, 121), (5, 13, 25), (2, 10, 6), (7, 15, 5), (1, 10, 7), (6, 16, 43), (4, 18, 68), (1, 187, 2557), (2, 11, 19), (9, 20, 22), (2, 13, 35), (6, 37, 220), (2, 15, 49), (2, 10, 5), (3, 13, 34)]
private theorem checkC_59 : checkBlk 945 wC_59 = true := by rfl
private def wC_60 : List (ℕ × ℕ × ℕ) := [(3, 11, 17), (58, 259, 2461), (1, 10, 6), (2, 14, 42), (7, 15, 3), (7, 16, 27), (4, 14, 39), (2, 10, 4), (1, 11, 19), (7, 15, 2), (3, 12, 26), (8, 29, 139), (1, 15, 49), (1, 10, 5), (2, 10, 3), (13, 33, 80)]
private theorem checkC_60 : checkBlk 961 wC_60 = true := by rfl
private def wC_61 : List (ℕ × ℕ × ℕ) := [(7, 19, 59), (4, 19, 75), (1, 14, 42), (2, 10, 2), (17, 47, 139), (5, 12, 11), (1, 10, 4), (7, 41, 256), (44, 165, 862), (5, 15, 42), (7, 44, 286), (4, 12, 22), (11, 31, 119), (1, 10, 3), (2, 11, 18), (18, 48, 68)]
private theorem checkC_61 : checkBlk 977 wC_61 = true := by rfl
private def wC_62 : List (ℕ × ℕ × ℕ) := [(15, 43, 167), (3, 11, 16), (1, 10, 2), (5, 13, 24), (11, 39, 209), (1, 10, 1), (8, 19, 42), (8, 30, 148)]
private theorem checkC_62 : checkBlk 993 wC_62 = true := by rfl

end OEIS_A266153_H1

theorem OMA.solution : OMA.R_oeis_a266153_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_62 : n ≤ 512
  · by_cases h_0_31 : n ≤ 256
    · by_cases h_0_15 : n ≤ 128
      · by_cases h_0_7 : n ≤ 64
        · by_cases h_0_3 : n ≤ 32
          · by_cases h_0_1 : n ≤ 16
            · have hlen : n - 1 < OEIS_A266153_H1.wC_0.length := by
                change n - 1 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 1 _ OEIS_A266153_H1.checkC_0 (n - 1) hlen
              rw [show 1 + (n - 1) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 17 < OEIS_A266153_H1.wC_1.length := by
                change n - 17 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 17 _ OEIS_A266153_H1.checkC_1 (n - 17) hlen
              rw [show 17 + (n - 17) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_2_3 : n ≤ 48
            · have hlen : n - 33 < OEIS_A266153_H1.wC_2.length := by
                change n - 33 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 33 _ OEIS_A266153_H1.checkC_2 (n - 33) hlen
              rw [show 33 + (n - 33) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 49 < OEIS_A266153_H1.wC_3.length := by
                change n - 49 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 49 _ OEIS_A266153_H1.checkC_3 (n - 49) hlen
              rw [show 49 + (n - 49) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
        · by_cases h_4_7 : n ≤ 96
          · by_cases h_4_5 : n ≤ 80
            · have hlen : n - 65 < OEIS_A266153_H1.wC_4.length := by
                change n - 65 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 65 _ OEIS_A266153_H1.checkC_4 (n - 65) hlen
              rw [show 65 + (n - 65) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 81 < OEIS_A266153_H1.wC_5.length := by
                change n - 81 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 81 _ OEIS_A266153_H1.checkC_5 (n - 81) hlen
              rw [show 81 + (n - 81) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_6_7 : n ≤ 112
            · have hlen : n - 97 < OEIS_A266153_H1.wC_6.length := by
                change n - 97 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 97 _ OEIS_A266153_H1.checkC_6 (n - 97) hlen
              rw [show 97 + (n - 97) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 113 < OEIS_A266153_H1.wC_7.length := by
                change n - 113 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 113 _ OEIS_A266153_H1.checkC_7 (n - 113) hlen
              rw [show 113 + (n - 113) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
      · by_cases h_8_15 : n ≤ 192
        · by_cases h_8_11 : n ≤ 160
          · by_cases h_8_9 : n ≤ 144
            · have hlen : n - 129 < OEIS_A266153_H1.wC_8.length := by
                change n - 129 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 129 _ OEIS_A266153_H1.checkC_8 (n - 129) hlen
              rw [show 129 + (n - 129) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 145 < OEIS_A266153_H1.wC_9.length := by
                change n - 145 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 145 _ OEIS_A266153_H1.checkC_9 (n - 145) hlen
              rw [show 145 + (n - 145) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_10_11 : n ≤ 176
            · have hlen : n - 161 < OEIS_A266153_H1.wC_10.length := by
                change n - 161 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 161 _ OEIS_A266153_H1.checkC_10 (n - 161) hlen
              rw [show 161 + (n - 161) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 177 < OEIS_A266153_H1.wC_11.length := by
                change n - 177 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 177 _ OEIS_A266153_H1.checkC_11 (n - 177) hlen
              rw [show 177 + (n - 177) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
        · by_cases h_12_15 : n ≤ 224
          · by_cases h_12_13 : n ≤ 208
            · have hlen : n - 193 < OEIS_A266153_H1.wC_12.length := by
                change n - 193 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 193 _ OEIS_A266153_H1.checkC_12 (n - 193) hlen
              rw [show 193 + (n - 193) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 209 < OEIS_A266153_H1.wC_13.length := by
                change n - 209 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 209 _ OEIS_A266153_H1.checkC_13 (n - 209) hlen
              rw [show 209 + (n - 209) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_14_15 : n ≤ 240
            · have hlen : n - 225 < OEIS_A266153_H1.wC_14.length := by
                change n - 225 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 225 _ OEIS_A266153_H1.checkC_14 (n - 225) hlen
              rw [show 225 + (n - 225) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 241 < OEIS_A266153_H1.wC_15.length := by
                change n - 241 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 241 _ OEIS_A266153_H1.checkC_15 (n - 241) hlen
              rw [show 241 + (n - 241) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
    · by_cases h_16_31 : n ≤ 384
      · by_cases h_16_23 : n ≤ 320
        · by_cases h_16_19 : n ≤ 288
          · by_cases h_16_17 : n ≤ 272
            · have hlen : n - 257 < OEIS_A266153_H1.wC_16.length := by
                change n - 257 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 257 _ OEIS_A266153_H1.checkC_16 (n - 257) hlen
              rw [show 257 + (n - 257) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 273 < OEIS_A266153_H1.wC_17.length := by
                change n - 273 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 273 _ OEIS_A266153_H1.checkC_17 (n - 273) hlen
              rw [show 273 + (n - 273) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_18_19 : n ≤ 304
            · have hlen : n - 289 < OEIS_A266153_H1.wC_18.length := by
                change n - 289 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 289 _ OEIS_A266153_H1.checkC_18 (n - 289) hlen
              rw [show 289 + (n - 289) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 305 < OEIS_A266153_H1.wC_19.length := by
                change n - 305 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 305 _ OEIS_A266153_H1.checkC_19 (n - 305) hlen
              rw [show 305 + (n - 305) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
        · by_cases h_20_23 : n ≤ 352
          · by_cases h_20_21 : n ≤ 336
            · have hlen : n - 321 < OEIS_A266153_H1.wC_20.length := by
                change n - 321 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 321 _ OEIS_A266153_H1.checkC_20 (n - 321) hlen
              rw [show 321 + (n - 321) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 337 < OEIS_A266153_H1.wC_21.length := by
                change n - 337 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 337 _ OEIS_A266153_H1.checkC_21 (n - 337) hlen
              rw [show 337 + (n - 337) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_22_23 : n ≤ 368
            · have hlen : n - 353 < OEIS_A266153_H1.wC_22.length := by
                change n - 353 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 353 _ OEIS_A266153_H1.checkC_22 (n - 353) hlen
              rw [show 353 + (n - 353) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 369 < OEIS_A266153_H1.wC_23.length := by
                change n - 369 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 369 _ OEIS_A266153_H1.checkC_23 (n - 369) hlen
              rw [show 369 + (n - 369) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
      · by_cases h_24_31 : n ≤ 448
        · by_cases h_24_27 : n ≤ 416
          · by_cases h_24_25 : n ≤ 400
            · have hlen : n - 385 < OEIS_A266153_H1.wC_24.length := by
                change n - 385 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 385 _ OEIS_A266153_H1.checkC_24 (n - 385) hlen
              rw [show 385 + (n - 385) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 401 < OEIS_A266153_H1.wC_25.length := by
                change n - 401 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 401 _ OEIS_A266153_H1.checkC_25 (n - 401) hlen
              rw [show 401 + (n - 401) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_26_27 : n ≤ 432
            · have hlen : n - 417 < OEIS_A266153_H1.wC_26.length := by
                change n - 417 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 417 _ OEIS_A266153_H1.checkC_26 (n - 417) hlen
              rw [show 417 + (n - 417) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 433 < OEIS_A266153_H1.wC_27.length := by
                change n - 433 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 433 _ OEIS_A266153_H1.checkC_27 (n - 433) hlen
              rw [show 433 + (n - 433) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
        · by_cases h_28_31 : n ≤ 480
          · by_cases h_28_29 : n ≤ 464
            · have hlen : n - 449 < OEIS_A266153_H1.wC_28.length := by
                change n - 449 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 449 _ OEIS_A266153_H1.checkC_28 (n - 449) hlen
              rw [show 449 + (n - 449) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 465 < OEIS_A266153_H1.wC_29.length := by
                change n - 465 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 465 _ OEIS_A266153_H1.checkC_29 (n - 465) hlen
              rw [show 465 + (n - 465) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_30_31 : n ≤ 496
            · have hlen : n - 481 < OEIS_A266153_H1.wC_30.length := by
                change n - 481 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 481 _ OEIS_A266153_H1.checkC_30 (n - 481) hlen
              rw [show 481 + (n - 481) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 497 < OEIS_A266153_H1.wC_31.length := by
                change n - 497 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 497 _ OEIS_A266153_H1.checkC_31 (n - 497) hlen
              rw [show 497 + (n - 497) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
  · by_cases h_32_62 : n ≤ 768
    · by_cases h_32_47 : n ≤ 640
      · by_cases h_32_39 : n ≤ 576
        · by_cases h_32_35 : n ≤ 544
          · by_cases h_32_33 : n ≤ 528
            · have hlen : n - 513 < OEIS_A266153_H1.wC_32.length := by
                change n - 513 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 513 _ OEIS_A266153_H1.checkC_32 (n - 513) hlen
              rw [show 513 + (n - 513) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 529 < OEIS_A266153_H1.wC_33.length := by
                change n - 529 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 529 _ OEIS_A266153_H1.checkC_33 (n - 529) hlen
              rw [show 529 + (n - 529) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_34_35 : n ≤ 560
            · have hlen : n - 545 < OEIS_A266153_H1.wC_34.length := by
                change n - 545 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 545 _ OEIS_A266153_H1.checkC_34 (n - 545) hlen
              rw [show 545 + (n - 545) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 561 < OEIS_A266153_H1.wC_35.length := by
                change n - 561 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 561 _ OEIS_A266153_H1.checkC_35 (n - 561) hlen
              rw [show 561 + (n - 561) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
        · by_cases h_36_39 : n ≤ 608
          · by_cases h_36_37 : n ≤ 592
            · have hlen : n - 577 < OEIS_A266153_H1.wC_36.length := by
                change n - 577 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 577 _ OEIS_A266153_H1.checkC_36 (n - 577) hlen
              rw [show 577 + (n - 577) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 593 < OEIS_A266153_H1.wC_37.length := by
                change n - 593 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 593 _ OEIS_A266153_H1.checkC_37 (n - 593) hlen
              rw [show 593 + (n - 593) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_38_39 : n ≤ 624
            · have hlen : n - 609 < OEIS_A266153_H1.wC_38.length := by
                change n - 609 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 609 _ OEIS_A266153_H1.checkC_38 (n - 609) hlen
              rw [show 609 + (n - 609) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 625 < OEIS_A266153_H1.wC_39.length := by
                change n - 625 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 625 _ OEIS_A266153_H1.checkC_39 (n - 625) hlen
              rw [show 625 + (n - 625) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
      · by_cases h_40_47 : n ≤ 704
        · by_cases h_40_43 : n ≤ 672
          · by_cases h_40_41 : n ≤ 656
            · have hlen : n - 641 < OEIS_A266153_H1.wC_40.length := by
                change n - 641 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 641 _ OEIS_A266153_H1.checkC_40 (n - 641) hlen
              rw [show 641 + (n - 641) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 657 < OEIS_A266153_H1.wC_41.length := by
                change n - 657 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 657 _ OEIS_A266153_H1.checkC_41 (n - 657) hlen
              rw [show 657 + (n - 657) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_42_43 : n ≤ 688
            · have hlen : n - 673 < OEIS_A266153_H1.wC_42.length := by
                change n - 673 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 673 _ OEIS_A266153_H1.checkC_42 (n - 673) hlen
              rw [show 673 + (n - 673) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 689 < OEIS_A266153_H1.wC_43.length := by
                change n - 689 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 689 _ OEIS_A266153_H1.checkC_43 (n - 689) hlen
              rw [show 689 + (n - 689) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
        · by_cases h_44_47 : n ≤ 736
          · by_cases h_44_45 : n ≤ 720
            · have hlen : n - 705 < OEIS_A266153_H1.wC_44.length := by
                change n - 705 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 705 _ OEIS_A266153_H1.checkC_44 (n - 705) hlen
              rw [show 705 + (n - 705) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 721 < OEIS_A266153_H1.wC_45.length := by
                change n - 721 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 721 _ OEIS_A266153_H1.checkC_45 (n - 721) hlen
              rw [show 721 + (n - 721) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_46_47 : n ≤ 752
            · have hlen : n - 737 < OEIS_A266153_H1.wC_46.length := by
                change n - 737 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 737 _ OEIS_A266153_H1.checkC_46 (n - 737) hlen
              rw [show 737 + (n - 737) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 753 < OEIS_A266153_H1.wC_47.length := by
                change n - 753 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 753 _ OEIS_A266153_H1.checkC_47 (n - 753) hlen
              rw [show 753 + (n - 753) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
    · by_cases h_48_62 : n ≤ 896
      · by_cases h_48_55 : n ≤ 832
        · by_cases h_48_51 : n ≤ 800
          · by_cases h_48_49 : n ≤ 784
            · have hlen : n - 769 < OEIS_A266153_H1.wC_48.length := by
                change n - 769 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 769 _ OEIS_A266153_H1.checkC_48 (n - 769) hlen
              rw [show 769 + (n - 769) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 785 < OEIS_A266153_H1.wC_49.length := by
                change n - 785 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 785 _ OEIS_A266153_H1.checkC_49 (n - 785) hlen
              rw [show 785 + (n - 785) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_50_51 : n ≤ 816
            · have hlen : n - 801 < OEIS_A266153_H1.wC_50.length := by
                change n - 801 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 801 _ OEIS_A266153_H1.checkC_50 (n - 801) hlen
              rw [show 801 + (n - 801) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 817 < OEIS_A266153_H1.wC_51.length := by
                change n - 817 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 817 _ OEIS_A266153_H1.checkC_51 (n - 817) hlen
              rw [show 817 + (n - 817) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
        · by_cases h_52_55 : n ≤ 864
          · by_cases h_52_53 : n ≤ 848
            · have hlen : n - 833 < OEIS_A266153_H1.wC_52.length := by
                change n - 833 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 833 _ OEIS_A266153_H1.checkC_52 (n - 833) hlen
              rw [show 833 + (n - 833) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 849 < OEIS_A266153_H1.wC_53.length := by
                change n - 849 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 849 _ OEIS_A266153_H1.checkC_53 (n - 849) hlen
              rw [show 849 + (n - 849) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_54_55 : n ≤ 880
            · have hlen : n - 865 < OEIS_A266153_H1.wC_54.length := by
                change n - 865 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 865 _ OEIS_A266153_H1.checkC_54 (n - 865) hlen
              rw [show 865 + (n - 865) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 881 < OEIS_A266153_H1.wC_55.length := by
                change n - 881 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 881 _ OEIS_A266153_H1.checkC_55 (n - 881) hlen
              rw [show 881 + (n - 881) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
      · by_cases h_56_62 : n ≤ 960
        · by_cases h_56_59 : n ≤ 928
          · by_cases h_56_57 : n ≤ 912
            · have hlen : n - 897 < OEIS_A266153_H1.wC_56.length := by
                change n - 897 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 897 _ OEIS_A266153_H1.checkC_56 (n - 897) hlen
              rw [show 897 + (n - 897) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 913 < OEIS_A266153_H1.wC_57.length := by
                change n - 913 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 913 _ OEIS_A266153_H1.checkC_57 (n - 913) hlen
              rw [show 913 + (n - 913) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · by_cases h_58_59 : n ≤ 944
            · have hlen : n - 929 < OEIS_A266153_H1.wC_58.length := by
                change n - 929 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 929 _ OEIS_A266153_H1.checkC_58 (n - 929) hlen
              rw [show 929 + (n - 929) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 945 < OEIS_A266153_H1.wC_59.length := by
                change n - 945 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 945 _ OEIS_A266153_H1.checkC_59 (n - 945) hlen
              rw [show 945 + (n - 945) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
        · by_cases h_60_62 : n ≤ 992
          · by_cases h_60_61 : n ≤ 976
            · have hlen : n - 961 < OEIS_A266153_H1.wC_60.length := by
                change n - 961 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 961 _ OEIS_A266153_H1.checkC_60 (n - 961) hlen
              rw [show 961 + (n - 961) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
            · have hlen : n - 977 < OEIS_A266153_H1.wC_61.length := by
                change n - 977 < 16; omega
              have hchk := OEIS_A266153_H1.checkBlk_sound 977 _ OEIS_A266153_H1.checkC_61 (n - 977) hlen
              rw [show 977 + (n - 977) = n by omega] at hchk
              exact OEIS_A266153_H1.checkWit_sound hchk
          · have hlen : n - 993 < OEIS_A266153_H1.wC_62.length := by
              change n - 993 < 8; omega
            have hchk := OEIS_A266153_H1.checkBlk_sound 993 _ OEIS_A266153_H1.checkC_62 (n - 993) hlen
            rw [show 993 + (n - 993) = n by omega] at hchk
            exact OEIS_A266153_H1.checkWit_sound hchk
