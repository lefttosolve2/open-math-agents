import OMAReductions.R_oeis_a375580_R1_H2_R1

-- Step oeis-a375580.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a375580.R1.H2.R1
-- Credit: @58trgrgy2s-oss
-- Witness table (x, y, k) with x*y*(n-x-y) = k^3 for every n in (176, 3000] with n % 24 = 11 (primality and residue hypotheses unused); checked by decide +kernel.

namespace OMA.P_oeis_a375580_R1_H2_R1_H1

def ok (n x y k : ℕ) : Bool :=
  decide (1 ≤ x) && decide (x ≤ n / 3) && decide (x ≤ y) && decide (y ≤ (n - x) / 2) &&
    decide (k ≤ n) && (x * y * (n - x - y) == k ^ 3)

theorem ok_sound (n x y k : ℕ) (h : ok n x y k = true) : 0 < OMA.S_oeis_a375580.a n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold OMA.S_oeis_a375580.a
  have hx : x ∈ Finset.Icc 1 (n / 3) := Finset.mem_Icc.2 ⟨h1, h2⟩
  have hy : y ∈ (Finset.Icc x ((n - x) / 2)).filter
      (fun y => ∃ k ≤ n, x * y * (n - x - y) = k ^ 3) :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h3, h4⟩, k, h5, h6⟩
  exact Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨x, hx, Finset.card_pos.2 ⟨y, hy⟩⟩

def tbl : List (ℕ × ℕ × ℕ × ℕ) :=
  [(179, 3, 32, 24),
    (203, 7, 7, 21),
    (227, 26, 32, 52),
    (251, 1, 125, 25),
    (275, 2, 49, 28),
    (299, 4, 25, 30),
    (323, 1, 98, 28),
    (347, 2, 45, 30),
    (371, 1, 27, 21),
    (395, 10, 140, 70),
    (419, 1, 121, 33),
    (443, 5, 150, 60),
    (467, 5, 12, 30),
    (491, 21, 225, 105),
    (515, 6, 9, 30),
    (539, 4, 135, 60),
    (563, 3, 200, 60),
    (587, 2, 169, 52),
    (611, 9, 14, 42),
    (635, 5, 5, 25),
    (659, 8, 147, 84),
    (683, 20, 325, 130),
    (707, 2, 225, 60),
    (731, 1, 1, 9),
    (755, 1, 338, 52),
    (779, 2, 9, 24),
    (803, 5, 98, 70),
    (827, 26, 125, 130),
    (851, 6, 45, 60),
    (875, 1, 361, 57),
    (899, 3, 392, 84),
    (923, 13, 260, 130),
    (947, 2, 245, 70),
    (971, 2, 361, 76),
    (995, 5, 180, 90),
    (1019, 9, 324, 126),
    (1043, 11, 64, 88),
    (1067, 2, 36, 42),
    (1091, 3, 512, 96),
    (1115, 1, 250, 60),
    (1139, 2, 12, 30),
    (1163, 6, 32, 60),
    (1187, 1, 500, 70),
    (1211, 4, 289, 102),
    (1235, 5, 15, 45),
    (1259, 5, 225, 105),
    (1283, 40, 275, 220),
    (1307, 2, 25, 40),
    (1331, 1, 7, 21),
    (1355, 30, 45, 120),
    (1379, 1, 676, 78),
    (1403, 8, 64, 88),
    (1427, 1, 54, 42),
    (1451, 2, 324, 90),
    (1475, 5, 30, 60),
    (1499, 2, 125, 70),
    (1523, 3, 720, 120),
    (1547, 17, 153, 153),
    (1571, 5, 725, 145),
    (1595, 2, 729, 108),
    (1619, 9, 23, 69),
    (1643, 5, 338, 130),
    (1667, 25, 270, 210),
    (1691, 32, 784, 280),
    (1715, 1, 256, 72),
    (1739, 74, 740, 370),
    (1763, 3, 792, 132),
    (1787, 2, 21, 42),
    (1811, 9, 68, 102),
    (1835, 64, 448, 336),
    (1859, 14, 81, 126),
    (1883, 23, 529, 253),
    (1907, 32, 750, 300),
    (1931, 24, 576, 264),
    (1955, 2, 961, 124),
    (1979, 4, 625, 150),
    (2003, 2, 972, 126),
    (2027, 25, 242, 220),
    (2051, 1, 2, 16),
    (2075, 1, 918, 102),
    (2099, 8, 867, 204),
    (2123, 3, 320, 120),
    (2147, 2, 117, 78),
    (2171, 1, 945, 105),
    (2195, 3, 144, 96),
    (2219, 5, 864, 180),
    (2243, 26, 169, 208),
    (2267, 8, 72, 108),
    (2291, 2, 588, 126),
    (2315, 5, 105, 105),
    (2339, 8, 1000, 220),
    (2363, 18, 245, 210),
    (2387, 2, 81, 72),
    (2411, 4, 841, 174),
    (2435, 3, 128, 96),
    (2459, 3, 512, 144),
    (2483, 5, 28, 70),
    (2507, 27, 432, 288),
    (2531, 16, 800, 280),
    (2555, 2, 1184, 148),
    (2579, 3, 1008, 168),
    (2603, 2, 9, 36),
    (2627, 2, 1125, 150),
    (2651, 11, 165, 165),
    (2675, 1, 28, 42),
    (2699, 2, 500, 130),
    (2723, 17, 972, 306),
    (2747, 134, 201, 402),
    (2771, 1, 108, 66),
    (2795, 29, 243, 261),
    (2819, 3, 72, 84),
    (2843, 5, 363, 165),
    (2867, 32, 189, 252),
    (2891, 5, 486, 180),
    (2915, 1, 992, 124),
    (2939, 2, 121, 88),
    (2963, 5, 900, 210),
    (2987, 5, 882, 210)]

def good (n : ℕ) : Bool :=
  tbl.any fun t => t.1 == n && ok n t.2.1 t.2.2.1 t.2.2.2

theorem good_sound (n : ℕ) (h : good n = true) : 0 < OMA.S_oeis_a375580.a n := by
  simp only [good, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨t, _, rfl, h⟩ := h
  exact ok_sound _ _ _ _ h

/-- `allB f c n` checks `f (n + i)` for all `i < c`. -/
def allB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => f n && allB f c (n + 1)

theorem allB_spec (f : ℕ → Bool) : ∀ (c n : ℕ), allB f c n = true → ∀ i < c, f (n + i) = true := by
  intro c
  induction c with
  | zero => intro n _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [allB, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n + 1) h.2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

def good' (n : ℕ) : Bool := n % 24 != 11 || good n

theorem check_run : allB good' 2824 177 = true := by decide +kernel

theorem check (n : ℕ) (h1 : n ≤ 3000) (h2 : 176 < n) (h3 : n % 24 = 11) : good n = true := by
  have := allB_spec good' 2824 177 check_run (n - 177) (by omega)
  rw [show 177 + (n - 177) = n by omega] at this
  simpa [good', h3] using this

theorem main : OMA.R_oeis_a375580_R1_H2_R1.H1 := by
  intro p h1 _ h2 h3 _ _
  exact good_sound p (check p h1 h2 h3)

end OMA.P_oeis_a375580_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a375580_R1_H2_R1.H1 := OMA.P_oeis_a375580_R1_H2_R1_H1.main
