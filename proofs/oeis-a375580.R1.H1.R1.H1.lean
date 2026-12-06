import OMAReductions.R_oeis_a375580_R1_H1_R1

-- Step oeis-a375580.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a375580.R1.H1.R1
-- Credit: @58trgrgy2s-oss
-- Witness table (x, y, k) with x*y*(n-x-y) = k^3 for every n in (176, 3000] with n % 24 = 5 (primality and residue hypotheses unused); checked by decide +kernel.

namespace OMA.P_oeis_a375580_R1_H1_R1_H1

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
  [(197, 8, 64, 40),
    (221, 13, 104, 52),
    (245, 5, 80, 40),
    (269, 5, 64, 40),
    (293, 2, 3, 12),
    (317, 12, 80, 60),
    (341, 2, 96, 36),
    (365, 5, 40, 40),
    (389, 9, 80, 60),
    (413, 2, 36, 30),
    (437, 1, 4, 12),
    (461, 9, 128, 72),
    (485, 5, 120, 60),
    (509, 9, 125, 75),
    (533, 22, 27, 66),
    (557, 9, 48, 60),
    (581, 16, 25, 60),
    (605, 5, 225, 75),
    (629, 1, 128, 40),
    (653, 2, 63, 42),
    (677, 5, 72, 60),
    (701, 36, 98, 126),
    (725, 3, 36, 42),
    (749, 1, 289, 51),
    (773, 11, 36, 66),
    (797, 16, 297, 132),
    (821, 5, 16, 40),
    (845, 2, 343, 70),
    (869, 22, 308, 154),
    (893, 2, 27, 36),
    (917, 2, 15, 30),
    (941, 1, 400, 60),
    (965, 15, 450, 150),
    (989, 3, 486, 90),
    (1013, 2, 243, 72),
    (1037, 7, 50, 70),
    (1061, 32, 343, 196),
    (1085, 4, 23, 46),
    (1109, 3, 224, 84),
    (1133, 1, 108, 48),
    (1157, 2, 175, 70),
    (1181, 5, 576, 120),
    (1205, 5, 75, 75),
    (1229, 9, 20, 60),
    (1253, 3, 125, 75),
    (1277, 12, 50, 90),
    (1301, 1, 625, 75),
    (1325, 5, 360, 120),
    (1349, 2, 375, 90),
    (1373, 6, 36, 66),
    (1397, 11, 11, 55),
    (1421, 9, 81, 99),
    (1445, 14, 108, 126),
    (1469, 100, 640, 360),
    (1493, 3, 50, 60),
    (1517, 2, 75, 60),
    (1541, 1, 756, 84),
    (1565, 45, 240, 240),
    (1589, 2, 256, 88),
    (1613, 5, 8, 40),
    (1637, 6, 63, 84),
    (1661, 3, 686, 126),
    (1685, 5, 240, 120),
    (1709, 11, 726, 198),
    (1733, 3, 450, 120),
    (1757, 4, 729, 144),
    (1781, 3, 14, 42),
    (1805, 1, 432, 84),
    (1829, 5, 24, 60),
    (1853, 23, 243, 207),
    (1877, 13, 512, 208),
    (1901, 11, 196, 154),
    (1925, 5, 45, 75),
    (1949, 11, 486, 198),
    (1973, 16, 513, 228),
    (1997, 5, 192, 120),
    (2021, 4, 686, 154),
    (2045, 20, 25, 100),
    (2069, 3, 18, 48),
    (2093, 13, 325, 195),
    (2117, 3, 98, 84),
    (2141, 2, 23, 46),
    (2165, 2, 147, 84),
    (2189, 4, 25, 60),
    (2213, 8, 8, 52),
    (2237, 4, 297, 132),
    (2261, 1, 100, 60),
    (2285, 3, 32, 60),
    (2309, 2, 3, 24),
    (2333, 2, 567, 126),
    (2357, 11, 289, 187),
    (2381, 47, 125, 235),
    (2405, 7, 242, 154),
    (2429, 14, 315, 210),
    (2453, 5, 400, 160),
    (2477, 2, 288, 108),
    (2501, 1, 500, 100),
    (2525, 30, 1215, 360),
    (2549, 5, 144, 120),
    (2573, 45, 128, 240),
    (2597, 7, 189, 147),
    (2621, 3, 17, 51),
    (2645, 6, 875, 210),
    (2669, 8, 1125, 240),
    (2693, 4, 27, 66),
    (2717, 8, 512, 208),
    (2741, 21, 1152, 336),
    (2765, 5, 115, 115),
    (2789, 1, 1107, 123),
    (2813, 8, 605, 220),
    (2837, 2, 135, 90),
    (2861, 56, 600, 420),
    (2885, 5, 320, 160),
    (2909, 7, 256, 168),
    (2933, 1, 16, 36),
    (2957, 11, 768, 264),
    (2981, 8, 1029, 252)]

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

def good' (n : ℕ) : Bool := n % 24 != 5 || good n

theorem check_run : allB good' 2824 177 = true := by decide +kernel

theorem check (n : ℕ) (h1 : n ≤ 3000) (h2 : 176 < n) (h3 : n % 24 = 5) : good n = true := by
  have := allB_spec good' 2824 177 check_run (n - 177) (by omega)
  rw [show 177 + (n - 177) = n by omega] at this
  simpa [good', h3] using this

theorem main : OMA.R_oeis_a375580_R1_H1_R1.H1 := by
  intro p h1 _ h2 h3 _
  exact good_sound p (check p h1 h2 h3)

end OMA.P_oeis_a375580_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a375580_R1_H1_R1.H1 := OMA.P_oeis_a375580_R1_H1_R1_H1.main
