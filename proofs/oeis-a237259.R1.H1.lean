import OMAReductions.R_oeis_a237259_R1
import Mathlib

/-! Finite certificate, independently generated.
Reduction from main: @goldjoshua81-dev. Apache-2.0.
-/

namespace Proof237259
open OMA.S_oeis_a237259

private def wheel : ℕ := 0x9367721e7e81e3765dfb05a46992888aabe53c6b98abee23b49c04de82e17a17816dcdcbbc634a8c579d6ad19f27a674801bfb3384ee8c59014e1cdc0dcff33c29dc90446b53ba7659d5e4075c9e805886fcf08a0ae9d9789d33a01a2981bdc5931e6b2c8e1e62124f59150d4816cf80875cfc4a906544f729646b64b20d8441148189ec19a5cb120e7855420fca8ec176167acbfb9648c34bd49b927c02c0c4309e667500c0e4d14ad40239cebd63c4d81161afa4ac5118d7ca11210a0d61d4a147aa54dfa6b13f0f1ea59eacf55171b33f8fe2cd17dd500ef24ed0b25e414d151a4a7ee762e6777f5a23530fa13b21331ba3b1fe0724729d904f7c61a8e8ad79af69ba87e0eefe006a56854d41b8cc3b5cf6d3530a498245e8350fa6ef104d74e850149ed7e00ae5c9018ced89768537d322d203a5dd7fa4b85f96b29370549d5af7e922b8dfe6ba47874eb3a4c8e934d484bb2184f528e785c177fda4f24d317e52b12c99cd6b9fc69006ba74aea856712bcfdb58781b71352de9a75844b459983edb1601dcce885a4fe954d78eab21f5a5c98c7f59a172960ab788a5fe2c4bb723c285f5b2da109fea8cd7693caff11664b923298c13d1516be3ad33655b3399b3bba8aed81a8154bf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 10000 in
private theorem wheel_eq : wheel = Nat.factorial 550 := by decide +kernel

private abbrev fp (n : ℕ) : Prop :=
  2 ≤ n ∧ n.Coprime (if n ≤ 550 then (n - 1).factorial else wheel)

private theorem fp_iff (n : ℕ) (hn : n ≤ 302500) : fp n ↔ n.Prime := by
  have he : (if n ≤ 550 then (n - 1).factorial else wheel) =
      (min 550 (n - 1)).factorial := by
    by_cases h : n ≤ 550
    · rw [if_pos h, min_eq_right (by omega : n - 1 ≤ 550)]
    · rw [if_neg h, wheel_eq, min_eq_left (by omega : 550 ≤ n - 1)]
  unfold fp
  rw [he]
  constructor
  · rintro ⟨h2, hc⟩
    by_contra hnp
    have hl := (Nat.not_prime_iff_minFac_lt h2).mp hnp
    have hs : n.minFac * n.minFac ≤ n := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hb : n.minFac ≤ 550 := by
      by_contra! h
      have h' : 551 ≤ n.minFac := by omega
      have hm := Nat.mul_le_mul h' h'
      omega
    have hmin := le_min hb (show n.minFac ≤ n - 1 by omega)
    have hc' := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    omega
  · intro hp
    have h2 := hp.two_le
    exact ⟨h2, hp.coprime_factorial_of_lt
      (lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n))⟩

-- Count an interval directly so that the kernel never constructs a long range list.
private def countFrom (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => countFrom lo d + if fp (lo + d) then 1 else 0

private theorem countFrom_spec (lo d : ℕ) (h : lo + d ≤ 302500) :
    Nat.count Nat.Prime (lo + d) = Nat.count Nat.Prime lo + countFrom lo d := by
  induction d with
  | zero => simp [countFrom]
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), countFrom, Nat.add_assoc]
    by_cases hp : fp (lo + d)
    · simp [hp, (fp_iff _ (by omega)).mp hp]
    · have hnp : ¬(lo + d).Prime := fun hprime ↦ hp ((fp_iff _ (by omega)).mpr hprime)
      simp [hp, hnp]

-- Each row records a one-based prime index and its value. A block checks the
-- differences of consecutive ranks and the coordinates of its right endpoint.
private abbrev rowOK (lo c : ℕ) (x : ℕ × ℕ) : Prop :=
  lo ≤ x.2 ∧ x.2 + 2 ≤ 302500 ∧ fp x.2 ∧ c + countFrom lo (x.2 - lo) = x.1 - 1

private def blockOK (stop total : ℕ) (lo c : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (lo = stop ∧ c = total)
  | x :: xs => decide (rowOK lo c x) && blockOK stop total x.2 (x.1 - 1) xs

private abbrev Correct (x : ℕ × ℕ) : Prop :=
  x.2 + 2 ≤ 302500 ∧ prime x.1 = x.2

private theorem blockSound {stop total : ℕ} (xs : List (ℕ × ℕ)) {lo c : ℕ}
    (hc : Nat.count Nat.Prime lo = c) (h : blockOK stop total lo c xs = true) :
    Nat.count Nat.Prime stop = total ∧ ∀ x ∈ xs, Correct x := by
  induction xs generalizing lo c with
  | nil =>
    obtain ⟨rfl, rfl⟩ : lo = stop ∧ c = total := of_decide_eq_true h
    exact ⟨hc, by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hlo, hu, hp, hcnt⟩ : rowOK lo c x := of_decide_eq_true hx
    have he : lo + (x.2 - lo) = x.2 := by omega
    have hcount := countFrom_spec lo (x.2 - lo) (by omega)
    rw [he, hc, hcnt] at hcount
    obtain ⟨hend, hrest⟩ := ih hcount ht
    refine ⟨hend, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨hu, ?_⟩
      unfold prime
      rw [← hcount]
      exact Nat.nth_count ((fp_iff _ (by omega)).mp hp)
    · exact hrest y hy

private def rows0 : List (ℕ × ℕ) := [
  (1, 2), (2, 3), (3, 5), (5, 11), (6, 13), (7, 17),
  (10, 29), (13, 41), (17, 59), (20, 71), (23, 83), (26, 101),
  (28, 107), (29, 109), (33, 137), (35, 149), (41, 179), (43, 191),
  (45, 197), (49, 227), (52, 239), (57, 269), (59, 277), (60, 281),
  (64, 311), (69, 347), (71, 353), (74, 373)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows0_sound :
    Nat.count Nat.Prime 373 = 73 ∧ ∀ x ∈ rows0, Correct x :=
  blockSound rows0 (lo := 0) (c := 0) (Nat.count_zero _) (by decide +kernel)

private def rows1 : List (ℕ × ℕ) := [
  (81, 419), (83, 431), (89, 461), (90, 463), (98, 521), (103, 563),
  (104, 569), (106, 577), (109, 599), (112, 613), (113, 617), (116, 641),
  (117, 643), (120, 659), (122, 673), (128, 719), (132, 743), (140, 809),
  (142, 821), (144, 827), (148, 857), (152, 881), (171, 1019), (173, 1031),
  (176, 1049), (178, 1061), (182, 1091), (187, 1117)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows1_sound :
    Nat.count Nat.Prime 1117 = 186 ∧ ∀ x ∈ rows1, Correct x :=
  blockSound rows1 (lo := 373) (c := 73) rows0_sound.1 (by decide +kernel)

private def rows2 : List (ℕ × ℕ) := [
  (188, 1123), (190, 1151), (201, 1229), (206, 1277), (207, 1279), (209, 1289),
  (212, 1301), (215, 1319), (225, 1427), (230, 1451), (234, 1481), (236, 1487),
  (248, 1571), (253, 1607), (256, 1619), (258, 1627), (262, 1667), (265, 1697),
  (267, 1709), (268, 1721), (271, 1741), (277, 1787), (281, 1823), (288, 1877),
  (294, 1931), (296, 1949), (299, 1979), (302, 1997)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows2_sound :
    Nat.count Nat.Prime 1997 = 301 ∧ ∀ x ∈ rows2, Correct x :=
  blockSound rows2 (lo := 1117) (c := 186) rows1_sound.1 (by decide +kernel)

private def rows3 : List (ℕ × ℕ) := [
  (303, 1999), (304, 2003), (307, 2027), (313, 2081), (315, 2087), (317, 2099),
  (318, 2111), (320, 2129), (323, 2141), (336, 2267), (343, 2309), (344, 2311),
  (346, 2339), (353, 2381), (354, 2383), (360, 2423), (373, 2549), (377, 2591),
  (384, 2657), (390, 2687), (395, 2711), (398, 2729), (402, 2753), (405, 2789),
  (408, 2801), (428, 2969), (430, 2999), (444, 3119)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows3_sound :
    Nat.count Nat.Prime 3119 = 443 ∧ ∀ x ∈ rows3, Correct x :=
  blockSound rows3 (lo := 1997) (c := 301) rows2_sound.1 (by decide +kernel)

private def rows4 : List (ℕ × ℕ) := [
  (448, 3167), (458, 3251), (460, 3257), (463, 3299), (473, 3359), (475, 3371),
  (477, 3389), (484, 3461), (486, 3467), (492, 3527), (495, 3539), (498, 3557),
  (501, 3581), (512, 3671), (513, 3673), (524, 3767), (526, 3779), (530, 3821),
  (542, 3917), (551, 4001), (555, 4019), (558, 4049), (562, 4079), (563, 4091),
  (567, 4127), (569, 4133), (572, 4157), (577, 4217)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows4_sound :
    Nat.count Nat.Prime 4217 = 576 ∧ ∀ x ∈ rows4, Correct x :=
  blockSound rows4 (lo := 3119) (c := 443) rows3_sound.1 (by decide +kernel)

private def rows5 : List (ℕ × ℕ) := [
  (579, 4229), (581, 4241), (584, 4259), (586, 4271), (601, 4421), (608, 4481),
  (613, 4517), (616, 4547), (625, 4637), (636, 4721), (643, 4787), (646, 4799),
  (658, 4931), (664, 4967), (671, 5009), (673, 5021), (675, 5039), (681, 5099),
  (682, 5101), (695, 5231), (700, 5279), (715, 5417), (719, 5441), (723, 5477),
  (729, 5519), (740, 5639), (743, 5651), (755, 5741)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows5_sound :
    Nat.count Nat.Prime 5741 = 754 ∧ ∀ x ∈ rows5, Correct x :=
  blockSound rows5 (lo := 4217) (c := 576) rows4_sound.1 (by decide +kernel)

private def rows6 : List (ℕ × ℕ) := [
  (768, 5849), (772, 5867), (774, 5879), (784, 6007), (791, 6067), (794, 6089),
  (797, 6113), (805, 6197), (811, 6229), (812, 6247), (815, 6269), (819, 6299),
  (837, 6449), (846, 6551), (849, 6569), (857, 6653), (858, 6659), (862, 6689),
  (864, 6701), (870, 6761), (872, 6779), (874, 6791), (878, 6827), (879, 6829),
  (884, 6869), (891, 6947), (913, 7127), (921, 7211)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows6_sound :
    Nat.count Nat.Prime 7211 = 920 ∧ ∀ x ∈ rows6, Correct x :=
  blockSound rows6 (lo := 5741) (c := 754) rows5_sound.1 (by decide +kernel)

private def rows7 : List (ℕ × ℕ) := [
  (931, 7307), (934, 7331), (936, 7349), (945, 7459), (948, 7487), (957, 7547),
  (959, 7559), (987, 7793), (1011, 8039), (1022, 8123), (1031, 8221), (1060, 8501),
  (1071, 8599), (1117, 8999), (1123, 9041), (1129, 9103), (1155, 9337), (1165, 9419),
  (1258, 10259), (1279, 10457), (1310, 10739), (1311, 10753), (1358, 11239), (1378, 11423),
  (1384, 11483), (1450, 12109), (1472, 12323), (1505, 12601)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows7_sound :
    Nat.count Nat.Prime 12601 = 1504 ∧ ∀ x ∈ rows7, Correct x :=
  blockSound rows7 (lo := 7211) (c := 920) rows6_sound.1 (by decide +kernel)

private def rows8 : List (ℕ × ℕ) := [
  (1546, 12979), (1571, 13217), (1613, 13649), (1627, 13757), (1709, 14591), (1735, 14813),
  (1736, 14821), (1741, 14867), (1823, 15641), (1825, 15647), (1844, 15803), (1860, 15971),
  (1912, 16493), (1935, 16741), (1949, 16901), (1969, 17077), (1979, 17189), (1989, 17299),
  (1999, 17387), (2003, 17417), (2040, 17783), (2069, 18049), (2074, 18097), (2082, 18169),
  (2099, 18311), (2115, 18457), (2155, 18947), (2286, 20219)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows8_sound :
    Nat.count Nat.Prime 20219 = 2285 ∧ ∀ x ∈ rows8, Correct x :=
  blockSound rows8 (lo := 12601) (c := 1504) rows7_sound.1 (by decide +kernel)

private def rows9 : List (ℕ × ℕ) := [
  (2297, 20341), (2304, 20393), (2308, 20431), (2311, 20477), (2383, 21191), (2412, 21499),
  (2423, 21587), (2657, 23887), (2753, 24917), (2793, 25321), (2801, 25409)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows9_sound :
    Nat.count Nat.Prime 25409 = 2800 ∧ ∀ x ∈ rows9, Correct x :=
  blockSound rows9 (lo := 20219) (c := 2285) rows8_sound.1 (by decide +kernel)

private def rows10 : List (ℕ × ℕ) := [
  (3147, 28909), (3477, 32401)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows10_sound :
    Nat.count Nat.Prime 32401 = 3476 ∧ ∀ x ∈ rows10, Correct x :=
  blockSound rows10 (lo := 25409) (c := 2800) rows9_sound.1 (by decide +kernel)

private def rows11 : List (ℕ × ℕ) := [
  (3673, 34367), (3779, 35507), (3917, 36929), (4079, 38711), (4133, 39239), (4217, 40151)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows11_sound :
    Nat.count Nat.Prime 40151 = 4216 ∧ ∀ x ∈ rows11, Correct x :=
  blockSound rows11 (lo := 32401) (c := 3476) rows10_sound.1 (by decide +kernel)

private def rows12 : List (ℕ × ℕ) := [
  (4549, 43651), (4866, 47149)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows12_sound :
    Nat.count Nat.Prime 47149 = 4865 ∧ ∀ x ∈ rows12, Correct x :=
  blockSound rows12 (lo := 40151) (c := 4216) rows11_sound.1 (by decide +kernel)

private def rows13 : List (ℕ × ℕ) := [
  (5039, 49031), (5101, 49667), (5231, 51131), (5561, 54631)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows13_sound :
    Nat.count Nat.Prime 54631 = 5560 ∧ ∀ x ∈ rows13, Correct x :=
  blockSound rows13 (lo := 47149) (c := 4865) rows12_sound.1 (by decide +kernel)

private def rows14 : List (ℕ × ℕ) := [
  (5886, 58129), (6007, 59417), (6067, 60101), (6113, 60647), (6229, 61979), (6247, 62141)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows14_sound :
    Nat.count Nat.Prime 62141 = 6246 ∧ ∀ x ∈ rows14, Correct x :=
  blockSound rows14 (lo := 54631) (c := 5560) rows13_sound.1 (by decide +kernel)

private def rows15 : List (ℕ × ℕ) := [
  (6556, 65633), (6653, 66749), (6829, 68711)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows15_sound :
    Nat.count Nat.Prime 68711 = 6828 ∧ ∀ x ∈ rows15, Correct x :=
  blockSound rows15 (lo := 62141) (c := 6246) rows14_sound.1 (by decide +kernel)

private def rows16 : List (ℕ × ℕ) := [
  (7146, 72211), (7459, 75707)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows16_sound :
    Nat.count Nat.Prime 75707 = 7458 ∧ ∀ x ∈ rows16, Correct x :=
  blockSound rows16 (lo := 68711) (c := 6828) rows15_sound.1 (by decide +kernel)

private def rows17 : List (ℕ × ℕ) := [
  (7793, 79559), (8039, 82217), (8123, 83219)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows17_sound :
    Nat.count Nat.Prime 83219 = 8122 ∧ ∀ x ∈ rows17, Correct x :=
  blockSound rows17 (lo := 75707) (c := 7458) rows16_sound.1 (by decide +kernel)

private def rows18 : List (ℕ × ℕ) := [
  (8221, 84347), (8501, 87557), (8599, 88799)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows18_sound :
    Nat.count Nat.Prime 88799 = 8598 ∧ ∀ x ∈ rows18, Correct x :=
  blockSound rows18 (lo := 83219) (c := 8122) rows17_sound.1 (by decide +kernel)

private def rows19 : List (ℕ × ℕ) := [
  (8913, 92297), (9103, 94397)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows19_sound :
    Nat.count Nat.Prime 94397 = 9102 ∧ ∀ x ∈ rows19, Correct x :=
  blockSound rows19 (lo := 88799) (c := 8598) rows18_sound.1 (by decide +kernel)

private def rows20 : List (ℕ × ℕ) := [
  (9337, 97001), (9419, 98009), (9721, 101503)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows20_sound :
    Nat.count Nat.Prime 101503 = 9720 ∧ ∀ x ∈ rows20, Correct x :=
  blockSound rows20 (lo := 94397) (c := 9102) rows19_sound.1 (by decide +kernel)

private def rows21 : List (ℕ × ℕ) := [
  (10024, 104999), (10259, 107837)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows21_sound :
    Nat.count Nat.Prime 107837 = 10258 ∧ ∀ x ∈ rows21, Correct x :=
  blockSound rows21 (lo := 101503) (c := 9720) rows20_sound.1 (by decide +kernel)

private def rows22 : List (ℕ × ℕ) := [
  (10563, 111337), (10739, 113357), (10753, 113537)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows22_sound :
    Nat.count Nat.Prime 113537 = 10752 ∧ ∀ x ∈ rows22, Correct x :=
  blockSound rows22 (lo := 107837) (c := 10258) rows21_sound.1 (by decide +kernel)

private def rows23 : List (ℕ × ℕ) := [
  (11048, 117037), (11239, 119291), (11423, 121367)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows23_sound :
    Nat.count Nat.Prime 121367 = 11422 ∧ ∀ x ∈ rows23, Correct x :=
  blockSound rows23 (lo := 113537) (c := 10752) rows22_sound.1 (by decide +kernel)

private def rows24 : List (ℕ × ℕ) := [
  (11483, 122051), (11781, 125551)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows24_sound :
    Nat.count Nat.Prime 125551 = 11780 ∧ ∀ x ∈ rows24, Correct x :=
  blockSound rows24 (lo := 121367) (c := 11422) rows23_sound.1 (by decide +kernel)

private def rows25 : List (ℕ × ℕ) := [
  (12109, 129401), (12323, 131939)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows25_sound :
    Nat.count Nat.Prime 131939 = 12322 ∧ ∀ x ∈ rows25, Correct x :=
  blockSound rows25 (lo := 125551) (c := 11780) rows24_sound.1 (by decide +kernel)

private def rows26 : List (ℕ × ℕ) := [
  (12601, 135281), (12908, 138763), (12979, 139661)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows26_sound :
    Nat.count Nat.Prime 139661 = 12978 ∧ ∀ x ∈ rows26, Correct x :=
  blockSound rows26 (lo := 131939) (c := 12322) rows25_sound.1 (by decide +kernel)

private def rows27 : List (ℕ × ℕ) := [
  (13275, 143159), (13562, 146647)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows27_sound :
    Nat.count Nat.Prime 146647 = 13561 ∧ ∀ x ∈ rows27, Correct x :=
  blockSound rows27 (lo := 139661) (c := 12978) rows26_sound.1 (by decide +kernel)

private def rows28 : List (ℕ × ℕ) := [
  (13649, 147671), (13948, 151171)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows28_sound :
    Nat.count Nat.Prime 151171 = 13947 ∧ ∀ x ∈ rows28, Correct x :=
  blockSound rows28 (lo := 146647) (c := 13561) rows27_sound.1 (by decide +kernel)

private def rows29 : List (ℕ × ℕ) := [
  (14245, 154669), (14533, 158161)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows29_sound :
    Nat.count Nat.Prime 158161 = 14532 ∧ ∀ x ∈ rows29, Correct x :=
  blockSound rows29 (lo := 151171) (c := 13947) rows28_sound.1 (by decide +kernel)

private def rows30 : List (ℕ × ℕ) := [
  (14813, 161561), (14821, 161639), (15104, 165133)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows30_sound :
    Nat.count Nat.Prime 165133 = 15103 ∧ ∀ x ∈ rows30, Correct x :=
  blockSound rows30 (lo := 158161) (c := 14532) rows29_sound.1 (by decide +kernel)

private def rows31 : List (ℕ × ℕ) := [
  (15385, 168631), (15647, 171761)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows31_sound :
    Nat.count Nat.Prime 171761 = 15646 ∧ ∀ x ∈ rows31, Correct x :=
  blockSound rows31 (lo := 165133) (c := 15103) rows30_sound.1 (by decide +kernel)

private def rows32 : List (ℕ × ℕ) := [
  (15803, 173669), (15971, 175781), (16272, 179281)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows32_sound :
    Nat.count Nat.Prime 179281 = 16271 ∧ ∀ x ∈ rows32, Correct x :=
  blockSound rows32 (lo := 171761) (c := 15646) rows31_sound.1 (by decide +kernel)

private def rows33 : List (ℕ × ℕ) := [
  (16493, 182009), (16741, 184967), (16901, 186761)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows33_sound :
    Nat.count Nat.Prime 186761 = 16900 ∧ ∀ x ∈ rows33, Correct x :=
  blockSound rows33 (lo := 179281) (c := 16271) rows32_sound.1 (by decide +kernel)

private def rows34 : List (ℕ × ℕ) := [
  (17077, 188939), (17299, 191669)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows34_sound :
    Nat.count Nat.Prime 191669 = 17298 ∧ ∀ x ∈ rows34, Correct x :=
  blockSound rows34 (lo := 186761) (c := 16900) rows33_sound.1 (by decide +kernel)

private def rows35 : List (ℕ × ℕ) := [
  (17590, 195163), (17783, 197567)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows35_sound :
    Nat.count Nat.Prime 197567 = 17782 ∧ ∀ x ∈ rows35, Correct x :=
  blockSound rows35 (lo := 191669) (c := 17298) rows34_sound.1 (by decide +kernel)

private def rows36 : List (ℕ × ℕ) := [
  (18049, 200867), (18097, 201491), (18169, 202289)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows36_sound :
    Nat.count Nat.Prime 202289 = 18168 ∧ ∀ x ∈ rows36, Correct x :=
  blockSound rows36 (lo := 197567) (c := 17782) rows35_sound.1 (by decide +kernel)

private def rows37 : List (ℕ × ℕ) := [
  (18457, 205949), (18758, 209449)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows37_sound :
    Nat.count Nat.Prime 209449 = 18757 ∧ ∀ x ∈ rows37, Correct x :=
  blockSound rows37 (lo := 202289) (c := 18168) rows36_sound.1 (by decide +kernel)

private def rows38 : List (ℕ × ℕ) := [
  (18947, 211661), (19222, 215161)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows38_sound :
    Nat.count Nat.Prime 215161 = 19221 ∧ ∀ x ∈ rows38, Correct x :=
  blockSound rows38 (lo := 209449) (c := 18757) rows37_sound.1 (by decide +kernel)

private def rows39 : List (ℕ × ℕ) := [
  (19498, 218657), (19792, 222151)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows39_sound :
    Nat.count Nat.Prime 222151 = 19791 ∧ ∀ x ∈ rows39, Correct x :=
  blockSound rows39 (lo := 215161) (c := 19221) rows38_sound.1 (by decide +kernel)

private def rows40 : List (ℕ × ℕ) := [
  (20076, 225637), (20219, 227471), (20341, 228911), (20393, 229547), (20431, 229937)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows40_sound :
    Nat.count Nat.Prime 229937 = 20430 ∧ ∀ x ∈ rows40, Correct x :=
  blockSound rows40 (lo := 222151) (c := 19791) rows39_sound.1 (by decide +kernel)

private def rows41 : List (ℕ × ℕ) := [
  (20709, 233437), (20978, 236917)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows41_sound :
    Nat.count Nat.Prime 236917 = 20977 ∧ ∀ x ∈ rows41, Correct x :=
  blockSound rows41 (lo := 229937) (c := 20430) rows40_sound.1 (by decide +kernel)

private def rows42 : List (ℕ × ℕ) := [
  (21255, 240379), (21499, 243431)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows42_sound :
    Nat.count Nat.Prime 243431 = 21498 ∧ ∀ x ∈ rows42, Correct x :=
  blockSound rows42 (lo := 236917) (c := 20977) rows41_sound.1 (by decide +kernel)

private def rows43 : List (ℕ × ℕ) := [
  (21792, 246931), (22072, 250423)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows43_sound :
    Nat.count Nat.Prime 250423 = 22071 ∧ ∀ x ∈ rows43, Correct x :=
  blockSound rows43 (lo := 243431) (c := 21498) rows42_sound.1 (by decide +kernel)

private def rows44 : List (ℕ × ℕ) := [
  (22355, 253919), (22631, 257407)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows44_sound :
    Nat.count Nat.Prime 257407 = 22630 ∧ ∀ x ∈ rows44, Correct x :=
  blockSound rows44 (lo := 250423) (c := 22071) rows43_sound.1 (by decide +kernel)

private def rows45 : List (ℕ × ℕ) := [
  (22906, 260893), (23183, 264391)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows45_sound :
    Nat.count Nat.Prime 264391 = 23182 ∧ ∀ x ∈ rows45, Correct x :=
  blockSound rows45 (lo := 257407) (c := 22630) rows44_sound.1 (by decide +kernel)

private def rows46 : List (ℕ × ℕ) := [
  (23480, 267887), (23757, 271367)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows46_sound :
    Nat.count Nat.Prime 271367 = 23756 ∧ ∀ x ∈ rows46, Correct x :=
  blockSound rows46 (lo := 264391) (c := 23182) rows45_sound.1 (by decide +kernel)

private def rows47 : List (ℕ × ℕ) := [
  (23887, 272999), (24164, 276499)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows47_sound :
    Nat.count Nat.Prime 276499 = 24163 ∧ ∀ x ∈ rows47, Correct x :=
  blockSound rows47 (lo := 271367) (c := 23756) rows46_sound.1 (by decide +kernel)

private def rows48 : List (ℕ × ℕ) := [
  (24432, 279991), (24714, 283489)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows48_sound :
    Nat.count Nat.Prime 283489 = 24713 ∧ ∀ x ∈ rows48, Correct x :=
  blockSound rows48 (lo := 276499) (c := 24163) rows47_sound.1 (by decide +kernel)

private def rows49 : List (ℕ × ℕ) := [
  (24990, 286987), (25264, 290473), (25321, 291167)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows49_sound :
    Nat.count Nat.Prime 291167 = 25320 ∧ ∀ x ∈ rows49, Correct x :=
  blockSound rows49 (lo := 283489) (c := 24713) rows48_sound.1 (by decide +kernel)

private def groups : List (List (ℕ × ℕ)) := [
  rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9,
  rows10, rows11, rows12, rows13, rows14, rows15, rows16, rows17, rows18, rows19,
  rows20, rows21, rows22, rows23, rows24, rows25, rows26, rows27, rows28, rows29,
  rows30, rows31, rows32, rows33, rows34, rows35, rows36, rows37, rows38, rows39,
  rows40, rows41, rows42, rows43, rows44, rows45, rows46, rows47, rows48, rows49]

private def pairs := groups.flatten

private theorem pairSound (x : ℕ × ℕ) (hx : x ∈ pairs) : Correct x := by
  obtain ⟨xs, hxs, hx⟩ := List.mem_flatten.mp hx
  suffices hg : ∀ ys ∈ groups, ∀ y ∈ ys, Correct y from hg xs hxs x hx
  unfold groups
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨rows0_sound.2, rows1_sound.2, rows2_sound.2, rows3_sound.2, rows4_sound.2,
    rows5_sound.2, rows6_sound.2, rows7_sound.2, rows8_sound.2, rows9_sound.2,
    rows10_sound.2, rows11_sound.2, rows12_sound.2, rows13_sound.2, rows14_sound.2,
    rows15_sound.2, rows16_sound.2, rows17_sound.2, rows18_sound.2, rows19_sound.2,
    rows20_sound.2, rows21_sound.2, rows22_sound.2, rows23_sound.2, rows24_sound.2,
    rows25_sound.2, rows26_sound.2, rows27_sound.2, rows28_sound.2, rows29_sound.2,
    rows30_sound.2, rows31_sound.2, rows32_sound.2, rows33_sound.2, rows34_sound.2,
    rows35_sound.2, rows36_sound.2, rows37_sound.2, rows38_sound.2, rows39_sound.2,
    rows40_sound.2, rows41_sound.2, rows42_sound.2, rows43_sound.2, rows44_sound.2,
    rows45_sound.2, rows46_sound.2, rows47_sound.2, rows48_sound.2, rows49_sound.2⟩

private def ks : List ℕ := [
  2, 3, 5, 7, 10, 13, 17, 20, 26, 28, 33, 35, 41, 43, 45, 49,
  52, 57, 60, 64, 69, 81, 83, 89, 98, 104, 109, 113, 116, 120, 140, 142,
  144, 148, 152, 171, 173, 176, 178, 182, 190, 201, 206, 209, 212, 215, 225, 230,
  234, 236, 253, 256, 262, 265, 268, 277, 288, 294, 296, 302, 307, 313, 315, 318,
  320, 323, 336, 343, 346, 353, 373, 377, 384, 390, 395, 398, 405, 408, 428, 430,
  444, 448, 458, 460, 463, 473, 475, 477, 484, 486, 492, 495, 498, 501, 512, 524,
  530, 542, 551, 555, 558, 563, 567, 572, 579, 581, 584, 586, 601, 608, 613, 616,
  625, 636, 643, 646, 658, 664, 671, 673, 681, 695, 700, 715, 719, 723, 729, 740,
  743, 755, 768, 772, 774, 794, 805, 815, 819, 837, 846, 849, 858, 862, 864, 870,
  872, 874, 878, 884, 891, 913, 921, 931, 934, 936, 948, 957, 959]

private def ms : List ℕ := [
  1, 2, 3, 6, 7, 23, 29, 59, 71, 74, 90, 103, 106, 112, 117, 122,
  128, 132, 187, 188, 207, 248, 258, 267, 271, 281, 299, 303, 304, 317, 344, 354,
  360, 402, 408, 513, 526, 542, 562, 569, 577, 675, 682, 695, 784, 791, 797, 811,
  812, 857, 879, 945, 987, 1011, 1022, 1031, 1060, 1071, 1129, 1155, 1165, 1258, 1310, 1311,
  1358, 1378, 1384, 1450, 1472, 1505, 1546, 1613, 1735, 1736, 1825, 1844, 1860, 1912, 1935, 1949,
  1969, 1989, 2040, 2069, 2074, 2082, 2115, 2155, 2286, 2297, 2304, 2308, 2412, 2657, 2793]

private def umask : ℕ := 0x20000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000100000000000000000000000001102004000000000000000000000000000000008000000000800000004042000000100000000000020000200002000800001000000000000100010000200000000000000000000018000000000000000000000000000002000000000000000040000000002000000010000040000000000000001040000400000000000c0000000000004000000000000000000000020080000020000000000000080100000008040080000080000000002000000000000000080000200000000001800208100000000000000000000008004080000000000000000000000020204000040004002000000000000000000000000010400000000010401000000200188000200880401000000000080001800000000000011042104800400048008000000208000ce

private abbrev twinCheck (k : ℕ) : Prop :=
  pairs.any (fun x => decide (x.1 = k ∧ fp (x.2 + 2))) = true

private abbrev superCheck (m : ℕ) : Prop :=
  pairs.any (fun x => decide (x.1 = m ∧ twinCheck x.2)) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem ks_checked : ks.all (fun k => decide (twinCheck k)) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem ms_checked : ms.all (fun m => decide (superCheck m)) = true := by decide +kernel

private theorem twinSound (k : ℕ) (h : twinCheck k) : (prime k + 2).Prime := by
  obtain ⟨x, hx, hdata⟩ := List.any_eq_true.mp h
  have hd : x.1 = k ∧ fp (x.2 + 2) := of_decide_eq_true hdata
  obtain ⟨hr, hh⟩ := pairSound x hx
  have he : prime k = x.2 := hd.1 ▸ hh
  rw [he]
  exact (fp_iff (x.2 + 2) hr).mp hd.2

private theorem superSound (m : ℕ) (h : superCheck m) :
    (prime (prime m) + 2).Prime := by
  obtain ⟨x, hx, hdata⟩ := List.any_eq_true.mp h
  have hd : x.1 = m ∧ twinCheck x.2 := of_decide_eq_true hdata
  obtain ⟨_, hh⟩ := pairSound x hx
  have he : prime m = x.2 := hd.1 ▸ hh
  rw [he]
  exact twinSound x.2 hd.2

private def b (n : ℕ) : ℕ := (3 * n).log2

private theorem b_pow (n : ℕ) (hn : 0 < n) : 2 ^ b n ≤ 3 * n :=
  Nat.log2_self_le (by omega)

private abbrev smallEnough (n k : ℕ) : Prop :=
  1225 * k * k < 2304 * b n * b n * n

private abbrev cover (n : ℕ) : Prop :=
  2 < n → n ≤ 3000 →
    ks.any (fun k => decide (0 < k ∧ k < n ∧ smallEnough n k ∧
      umask.testBit (n - k) = true ∧
      ms.any (fun m => decide (m = n - k)) = true)) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem coverBlocks (j : Fin 31) :
    (List.range 100).all (fun i => decide (cover (100 * j.val + i))) = true := by
  fin_cases j <;> decide +kernel

private theorem coverSound (n : ℕ) (hn : 2 < n) (hu : n ≤ 3000) :
    cover n := by
  let j : Fin 31 := ⟨n / 100, by omega⟩
  have h0 := (List.all_eq_true.mp (coverBlocks j)) (n % 100)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h1 : cover (100 * j.val + n % 100) := of_decide_eq_true h0
  have he : 100 * j.val + n % 100 = n := by dsimp [j]; omega
  rw [he] at h1
  exact h1

private theorem log2lower : (24 / 35 : ℝ) ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private theorem realBound (n k : ℕ) (hn : 0 < n) (hi : smallEnough n k) :
    (k : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) := by
  have hs : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  change 1225 * k * k < 2304 * b n * b n * n at hi
  have hcast : (1225 : ℝ) * (k : ℝ) * (k : ℝ) <
      2304 * (b n : ℝ) * (b n : ℝ) * (n : ℝ) := by
    exact_mod_cast hi
  have hsq : (35 * (k : ℝ)) ^ 2 < (48 * (b n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
    calc
      _ = (1225 : ℝ) * (k : ℝ) * (k : ℝ) := by ring
      _ < 2304 * (b n : ℝ) * (b n : ℝ) * (n : ℝ) := hcast
      _ = 2304 * (b n : ℝ) * (b n : ℝ) * (Real.sqrt (n : ℝ)) ^ 2 := by rw [hs]
      _ = _ := by ring
  have hk : (k : ℝ) < (48 / 35 : ℝ) * (b n : ℝ) * Real.sqrt (n : ℝ) := by
    by_contra! h
    have hh : 48 * (b n : ℝ) * Real.sqrt (n : ℝ) ≤ 35 * (k : ℝ) := by nlinarith only [h]
    have hnon : 0 ≤ 48 * (b n : ℝ) * Real.sqrt (n : ℝ) := by positivity
    have hnon' : 0 ≤ 35 * (k : ℝ) := by positivity
    have hle := mul_le_mul hh hh hnon hnon'
    nlinarith only [hsq, hle]
  have hp : (2 : ℝ) ^ b n ≤ 3 * (n : ℝ) := by exact_mod_cast b_pow n hn
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ b n) hp
  rw [Real.log_pow] at hl
  have hlog : (24 / 35 : ℝ) * (b n : ℝ) ≤ Real.log (3 * (n : ℝ)) := by
    calc
      _ = (b n : ℝ) * (24 / 35 : ℝ) := by ring
      _ ≤ (b n : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left log2lower (by positivity)
      _ ≤ _ := hl
  calc
    (k : ℝ) < (48 / 35 : ℝ) * (b n : ℝ) * Real.sqrt (n : ℝ) := hk
    _ = 2 * Real.sqrt (n : ℝ) * ((24 / 35 : ℝ) * (b n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

private theorem a_lt (n : ℕ) (hn : 0 < n) : a n < n := by
  by_cases h : a n = 0
  · omega
  · have hp : 0 < a n := Nat.pos_of_ne_zero h
    exact (Nat.sInf_mem (Nat.nonempty_of_pos_sInf hp)).2.1

private theorem a_le_witness (n k : ℕ) (h0 : 0 < k) (hkn : k < n)
    (h1 : (prime k + 2).Prime) (h2 : (prime (prime (n - k)) + 2).Prime) : a n ≤ k :=
  Nat.sInf_le (show k ∈ {i : ℕ | 0 < i ∧ i < n ∧ (prime i + 2).Prime ∧
    (prime (prime (n - i)) + 2).Prime} from ⟨h0, hkn, h1, h2⟩)

theorem solve : OMA.R_oeis_a237259_R1.H1 := by
  intro n hn hu
  by_cases hsmall : n ≤ 2
  · have ha : a n ≤ n - 1 := by have := a_lt n hn; omega
    have hi : smallEnough n (n - 1) := by interval_cases n <;> decide
    have hcast : (a n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast ha
    exact lt_of_le_of_lt hcast (realBound n (n - 1) hn hi)
  · have hn' : 2 < n := by omega
    obtain ⟨k, hk, hdata⟩ := List.any_eq_true.mp (coverSound n hn' hu hn' hu)
    have hd : 0 < k ∧ k < n ∧ smallEnough n k ∧
        umask.testBit (n - k) = true ∧
        ms.any (fun m => decide (m = n - k)) = true := of_decide_eq_true hdata
    rcases hd with ⟨hk0, hkn, hi, _, hm⟩
    obtain ⟨m, hmem, heq⟩ := List.any_eq_true.mp hm
    have he : m = n - k := of_decide_eq_true heq
    subst m
    have ht : twinCheck k := of_decide_eq_true ((List.all_eq_true.mp ks_checked) k hk)
    have hs : superCheck (n - k) := of_decide_eq_true ((List.all_eq_true.mp ms_checked) (n - k) hmem)
    have ha := a_le_witness n k hk0 hkn (twinSound k ht) (superSound (n - k) hs)
    have hcast : (a n : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha
    exact lt_of_le_of_lt hcast (realBound n k hn hi)

end Proof237259

theorem OMA.solution : OMA.R_oeis_a237259_R1.H1 := by
  exact Proof237259.solve
