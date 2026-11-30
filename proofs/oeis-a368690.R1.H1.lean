import OMAReductions.R_oeis_a368690_R1

namespace A8A368690

open OMA.S_oeis_a368690

def noDiv (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => decide (x < d * d) || (x % d != 0 && noDiv x f (d + 1))

def P (x : ℕ) : Bool := decide (2 ≤ x) && noDiv x x 2

lemma noDiv_sound (x : ℕ) : ∀ f d, noDiv x f d = true → ∀ j, d ≤ j → j < d + f →
    j * j ≤ x → x % j ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ j h1 h2; omega
  | succ f ih =>
    intro d h j hj1 hj2 hsq
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h
    rcases h with h | h
    · exfalso
      have : d * d ≤ j * j := Nat.mul_le_mul hj1 hj1
      omega
    · rcases Nat.eq_or_lt_of_le hj1 with h1 | h1
      · subst h1
        exact h.1
      · exact ih (d + 1) h.2 j h1 (by omega) hsq

lemma noDiv_complete (x : ℕ) (hx : x.Prime) : ∀ f d, 2 ≤ d → noDiv x f d = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    by_cases hlt : x < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨?_, ih (d + 1) (by omega)⟩
      intro hmod
      have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hmod
      rcases hx.eq_one_or_self_of_dvd d hdvd with h1 | h1
      · omega
      · subst h1
        have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
        omega

lemma hP (x : ℕ) : x.Prime ↔ P x = true := by
  constructor
  · intro hx
    simp only [P, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hx.two_le, noDiv_complete x hx x 2 le_rfl⟩
  · intro h
    simp only [P, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, hnd⟩ := h
    by_contra hn
    have hm := Nat.minFac_sq_le_self (by omega) hn
    have hmp := Nat.minFac_prime (show x ≠ 1 by omega)
    have hdvd := Nat.minFac_dvd x
    have hm2 := hmp.two_le
    have hle : x.minFac ≤ x := Nat.minFac_le (by omega)
    exact noDiv_sound x x 2 hnd x.minFac hm2 (by omega) (by rw [← pow_two]; exact hm)
      (Nat.mod_eq_zero_of_dvd hdvd)

lemma count_eq (n : ℕ) : Nat.count Nat.Prime n = Nat.count (fun k => P k = true) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih]
    by_cases h : P n = true
    · rw [if_pos ((hP n).mpr h), if_pos h]
    · rw [if_neg (fun hn => h ((hP n).mp hn)), if_neg h]

lemma fg_eq (n : ℕ) :
    Nat.findGreatest Nat.Prime n = Nat.findGreatest (fun k => P k = true) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ih]
    by_cases h : P (n + 1) = true
    · rw [if_pos ((hP (n + 1)).mpr h), if_pos h]
    · rw [if_neg (fun hn => h ((hP (n + 1)).mp hn)), if_neg h]

lemma g_comp (x : ℕ) (h2 : x ≠ 2) (hp : P x = false) :
    g x = x + Nat.count (fun k => P k = true) (x + 1) := by
  have hnp : ¬ x.Prime := fun h => by rw [(hP x).mp h] at hp; exact Bool.noConfusion hp
  unfold g
  rw [if_neg h2, if_neg hnp]
  simp only [Nat.primeCounting, Nat.primeCounting']
  rw [count_eq]

lemma g_prime (x : ℕ) (h2 : x ≠ 2) (hp : P x = true) :
    g x = x - Nat.findGreatest (fun k => P k = true) (x - 1) := by
  unfold g
  rw [if_neg h2, if_pos ((hP x).mpr hp), prevPrime, fg_eq]

def inc (b : Bool) : ℕ := if b then 1 else 0

def scan : ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool
  | _, _, [], _ => true
  | _, _, _ :: _, 0 => false
  | i, cnt, (x, y) :: rest, fuel + 1 =>
    if i = x then
      (decide (x ≠ 2) && !P x && y == x + (cnt + inc (P i))) &&
        scan (i + 1) (y - x) rest fuel
    else scan (i + 1) (cnt + inc (P i)) ((x, y) :: rest) fuel

lemma count_step (i cnt : ℕ) (hc : cnt = Nat.count (fun k => P k = true) i) :
    Nat.count (fun k => P k = true) (i + 1) = cnt + inc (P i) := by
  rw [Nat.count_succ, ← hc]
  cases h : P i <;> simp [inc, h]

lemma scan_spec : ∀ fuel i cnt Q, cnt = Nat.count (fun k => P k = true) i →
    scan i cnt Q fuel = true → ∀ e ∈ Q, g e.1 = e.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i cnt Q _ h
    rcases Q with _ | ⟨⟨x, y⟩, rest⟩
    · simp
    · simp [scan] at h
  | succ fuel ih =>
    intro i cnt Q hc h
    rcases Q with _ | ⟨⟨x, y⟩, rest⟩
    · simp
    · have hcs := count_step i cnt hc
      unfold scan at h
      by_cases hix : i = x
      · rw [if_pos hix] at h
        subst hix
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
        obtain ⟨⟨⟨h2, hp⟩, hy⟩, hr⟩ := h
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · show g i = y
          rw [g_comp i h2 hp, hcs, ← hy]
        · exact ih (i + 1) (y - i) rest (by rw [hcs]; omega) hr e he
      · rw [if_neg hix] at h
        exact ih (i + 1) _ _ hcs.symm h

def edgeOK (Q : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  if P x then decide (x ≠ 2) && y == x - Nat.findGreatest (fun k => P k = true) (x - 1)
  else Q.contains (x, y)

lemma edgeOK_spec (Q : List (ℕ × ℕ)) (hQ : ∀ e ∈ Q, g e.1 = e.2) (x y : ℕ)
    (h : edgeOK Q x y = true) : g x = y := by
  unfold edgeOK at h
  split_ifs at h with hp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [g_prime x h.1 hp, h.2]
  · exact hQ (x, y) (by simpa using h)

def walk (Q : List (ℕ × ℕ)) : List ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | done, [], targets => targets.all (fun t => done.contains t)
  | done, (x, y) :: rest, targets =>
    (done.contains y && edgeOK Q x y) && walk Q (x :: done) rest targets

def Reach (x : ℕ) : Prop := ∃ k, g^[k] x = 2

lemma walk_spec (Q : List (ℕ × ℕ)) (hQ : ∀ e ∈ Q, g e.1 = e.2) :
    ∀ E done targets, walk Q done E targets = true →
      (∀ z ∈ done, Reach z) → ∀ t ∈ targets, Reach t := by
  intro E
  induction E with
  | nil =>
    intro done targets h hd t ht
    simp only [walk, List.all_eq_true] at h
    exact hd t (by simpa using h t ht)
  | cons e rest ih =>
    intro done targets h hd
    obtain ⟨x, y⟩ := e
    simp only [walk, Bool.and_eq_true] at h
    obtain ⟨⟨hy, he⟩, hr⟩ := h
    apply ih (x :: done) targets hr
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · obtain ⟨k, hk⟩ := hd y (by simpa using hy)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, edgeOK_spec Q hQ z y he]
      exact hk
    · exact hd z hz

def Qt : List (ℕ × ℕ) :=
  [(4, 6), (6, 9), (8, 12), (9, 13), (10, 14), (12, 17), (14, 20), (15, 21), (16, 22), (18, 25),
   (20, 28), (21, 29), (22, 30), (24, 33), (25, 34), (26, 35), (27, 36), (28, 37), (30, 40),
   (32, 43), (33, 44), (34, 45), (35, 46), (36, 47), (38, 50), (39, 51), (40, 52), (42, 55),
   (44, 58), (45, 59), (46, 60), (48, 63), (49, 64), (50, 65), (51, 66), (52, 67), (54, 70),
   (55, 71), (56, 72), (57, 73), (58, 74), (60, 77), (62, 80), (63, 81), (64, 82), (65, 83),
   (66, 84), (68, 87), (69, 88), (70, 89), (72, 92), (74, 95), (75, 96), (76, 97), (77, 98),
   (78, 99), (80, 102), (81, 103), (82, 104), (84, 107), (85, 108), (86, 109), (87, 110),
   (88, 111), (90, 114), (91, 115), (92, 116), (93, 117), (94, 118), (95, 119), (96, 120),
   (98, 123), (99, 124), (100, 125), (102, 128), (104, 131), (108, 136), (110, 139), (111, 140),
   (114, 144), (115, 145), (116, 146), (117, 147), (118, 148), (119, 149), (120, 150),
   (123, 153), (124, 154), (125, 155), (128, 159), (136, 168), (140, 174), (144, 178),
   (145, 179), (146, 180), (147, 181), (148, 182), (150, 185), (153, 189), (154, 190),
   (155, 191), (159, 196), (168, 207), (174, 214), (178, 218), (180, 221), (182, 224),
   (185, 227), (189, 231), (190, 232), (196, 240), (207, 253), (214, 261), (218, 265),
   (221, 268), (224, 272), (231, 281), (232, 282), (240, 292), (253, 307), (261, 316),
   (265, 321), (268, 324), (272, 330), (282, 342), (292, 353), (316, 381), (321, 387),
   (324, 390), (330, 396), (342, 410), (381, 456), (387, 463), (390, 467), (396, 473),
   (410, 490), (456, 543), (473, 564), (490, 583), (543, 643), (564, 667), (583, 689),
   (667, 788), (689, 813), (788, 926), (813, 954), (926, 1083), (954, 1116), (1083, 1263),
   (1116, 1302), (1263, 1468), (1302, 1514), (1468, 1700), (1514, 1754), (1700, 1966),
   (1754, 2027), (1966, 2263), (2263, 2598), (2598, 2976), (2976, 3405), (3405, 3883),
   (3883, 4421)]

def Et : List (ℕ × ℕ) :=
  [(13, 2), (9, 13), (6, 9), (4, 6), (5, 2), (7, 2), (17, 4), (12, 17), (8, 12), (37, 6),
   (28, 37), (20, 28), (14, 20), (10, 14), (11, 4), (29, 6), (21, 29), (15, 21), (67, 6),
   (52, 67), (40, 52), (30, 40), (22, 30), (16, 22), (59, 6), (45, 59), (34, 45), (25, 34),
   (18, 25), (19, 2), (23, 4), (149, 10), (119, 149), (95, 119), (74, 95), (58, 74), (44, 58),
   (33, 44), (24, 33), (281, 4), (231, 281), (189, 231), (153, 189), (123, 153), (98, 123),
   (77, 98), (60, 77), (46, 60), (35, 46), (26, 35), (47, 4), (36, 47), (27, 36), (31, 2),
   (43, 2), (32, 43), (83, 4), (65, 83), (50, 65), (38, 50), (107, 4), (84, 107), (66, 84),
   (51, 66), (39, 51), (41, 4), (71, 4), (55, 71), (42, 55), (103, 2), (81, 103), (63, 81),
   (48, 63), (131, 4), (104, 131), (82, 104), (64, 82), (49, 64), (53, 6), (89, 6), (70, 89),
   (54, 70), (467, 4), (390, 467), (324, 390), (268, 324), (221, 268), (180, 221), (146, 180),
   (116, 146), (92, 116), (72, 92), (56, 72), (73, 2), (57, 73), (61, 2), (353, 4), (292, 353),
   (240, 292), (196, 240), (159, 196), (128, 159), (102, 128), (80, 102), (62, 80), (139, 2),
   (110, 139), (87, 110), (68, 87), (643, 2), (543, 643), (456, 543), (381, 456), (316, 381),
   (261, 316), (214, 261), (174, 214), (140, 174), (111, 140), (88, 111), (69, 88), (227, 4),
   (185, 227), (150, 185), (120, 150), (96, 120), (75, 96), (97, 8), (76, 97), (2027, 10),
   (1754, 2027), (1514, 1754), (1302, 1514), (1116, 1302), (954, 1116), (813, 954), (689, 813),
   (583, 689), (490, 583), (410, 490), (342, 410), (282, 342), (232, 282), (190, 232),
   (154, 190), (124, 154), (99, 124), (78, 99), (79, 6), (307, 14), (253, 307), (207, 253),
   (168, 207), (136, 168), (108, 136), (85, 108), (109, 2), (86, 109), (463, 2), (387, 463),
   (321, 387), (265, 321), (218, 265), (178, 218), (144, 178), (114, 144), (90, 114), (179, 6),
   (145, 179), (115, 145), (91, 115), (181, 2), (147, 181), (117, 147), (93, 117), (4421, 12),
   (3883, 4421), (3405, 3883), (2976, 3405), (2598, 2976), (2263, 2598), (1966, 2263),
   (1700, 1966), (1468, 1700), (1263, 1468), (1083, 1263), (926, 1083), (788, 926), (667, 788),
   (564, 667), (473, 564), (396, 473), (330, 396), (272, 330), (224, 272), (182, 224),
   (148, 182), (118, 148), (94, 118), (191, 10), (155, 191), (125, 155), (100, 125)]

set_option maxRecDepth 100000 in
lemma scan_ok : scan 0 0 Qt 4000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma walk_ok : walk Qt [2] Et (List.range' 4 97) = true := by decide +kernel

end A8A368690

theorem OMA.solution : OMA.R_oeis_a368690_R1.H1 := by
  intro n h1 h2
  have hQ := A8A368690.scan_spec 4000 0 0 A8A368690.Qt (by simp) A8A368690.scan_ok
  exact A8A368690.walk_spec _ hQ _ [2] _ A8A368690.walk_ok
    (by
      intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      exact ⟨0, rfl⟩)
    n (List.mem_range'_1.mpr ⟨h2, by omega⟩)
