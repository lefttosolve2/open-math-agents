import OMAReductions.R_oeis_a323016_R1
import Mathlib

/-!
# Step `oeis-a323016.R1.H1`: the finite range 4 ≤ n ≤ 200

For each such `n` an explicit representation `24 n + 4 = p^2 + q^2 + r^2 + s^2` by primes
at least `5` is listed and checked by the kernel, with a trial-division primality test proved
equal to `Nat.Prime`.
-/

namespace A323016H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def wit : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (4, 5, 5, 5, 5),
  (5, 5, 5, 5, 7),
  (6, 5, 5, 7, 7),
  (7, 5, 7, 7, 7),
  (8, 5, 5, 5, 11),
  (9, 5, 5, 7, 11),
  (10, 5, 5, 5, 13),
  (11, 5, 5, 7, 13),
  (12, 5, 5, 11, 11),
  (13, 5, 7, 11, 11),
  (14, 5, 5, 11, 13),
  (15, 5, 5, 5, 17),
  (16, 5, 5, 7, 17),
  (17, 5, 7, 7, 17),
  (18, 5, 5, 5, 19),
  (19, 5, 5, 7, 19),
  (20, 5, 7, 7, 19),
  (21, 5, 5, 13, 17),
  (22, 5, 5, 11, 19),
  (23, 5, 7, 11, 19),
  (24, 5, 5, 13, 19),
  (25, 5, 5, 5, 23),
  (26, 5, 5, 7, 23),
  (27, 5, 7, 7, 23),
  (28, 5, 11, 13, 19),
  (29, 5, 5, 11, 23),
  (30, 5, 7, 11, 23),
  (31, 5, 5, 13, 23),
  (32, 5, 5, 19, 19),
  (33, 5, 7, 19, 19),
  (34, 7, 7, 19, 19),
  (35, 5, 11, 13, 23),
  (36, 5, 5, 17, 23),
  (37, 5, 7, 17, 23),
  (38, 5, 5, 5, 29),
  (39, 5, 5, 7, 29),
  (40, 5, 7, 7, 29),
  (41, 7, 7, 7, 29),
  (42, 5, 5, 11, 29),
  (43, 5, 5, 5, 31),
  (44, 5, 5, 7, 31),
  (45, 5, 7, 7, 31),
  (46, 5, 5, 23, 23),
  (47, 5, 5, 11, 31),
  (48, 5, 7, 11, 31),
  (49, 5, 5, 13, 31),
  (50, 5, 7, 13, 31),
  (51, 5, 11, 11, 31),
  (52, 5, 5, 19, 29),
  (53, 5, 7, 19, 29),
  (54, 5, 5, 17, 31),
  (55, 5, 7, 17, 31),
  (56, 5, 11, 19, 29),
  (57, 5, 5, 19, 31),
  (58, 5, 7, 19, 31),
  (59, 5, 5, 23, 29),
  (60, 5, 5, 5, 37),
  (61, 5, 5, 7, 37),
  (62, 5, 7, 7, 37),
  (63, 5, 11, 23, 29),
  (64, 5, 5, 11, 37),
  (65, 5, 7, 11, 37),
  (66, 5, 5, 13, 37),
  (67, 5, 7, 13, 37),
  (68, 5, 11, 11, 37),
  (69, 7, 11, 11, 37),
  (70, 5, 11, 13, 37),
  (71, 5, 5, 17, 37),
  (72, 5, 5, 29, 29),
  (73, 5, 5, 5, 41),
  (74, 5, 5, 7, 41),
  (75, 5, 7, 7, 41),
  (76, 5, 11, 29, 29),
  (77, 5, 5, 11, 41),
  (78, 5, 7, 11, 41),
  (79, 5, 5, 13, 41),
  (80, 5, 5, 5, 43),
  (81, 5, 5, 7, 43),
  (82, 5, 5, 31, 31),
  (83, 5, 7, 31, 31),
  (84, 5, 5, 11, 43),
  (85, 5, 7, 11, 43),
  (86, 5, 5, 13, 43),
  (87, 5, 5, 19, 41),
  (88, 5, 7, 19, 41),
  (89, 7, 7, 19, 41),
  (90, 5, 11, 13, 43),
  (91, 5, 5, 17, 43),
  (92, 5, 7, 17, 43),
  (93, 5, 13, 19, 41),
  (94, 5, 5, 19, 43),
  (95, 5, 5, 5, 47),
  (96, 5, 5, 7, 47),
  (97, 5, 7, 7, 47),
  (98, 5, 11, 19, 43),
  (99, 5, 5, 11, 47),
  (100, 5, 7, 11, 47),
  (101, 5, 5, 13, 47),
  (102, 5, 7, 13, 47),
  (103, 5, 11, 11, 47),
  (104, 7, 11, 11, 47),
  (105, 5, 11, 13, 47),
  (106, 5, 5, 17, 47),
  (107, 5, 5, 29, 41),
  (108, 5, 7, 29, 41),
  (109, 5, 5, 19, 47),
  (110, 5, 7, 19, 47),
  (111, 5, 11, 29, 41),
  (112, 5, 5, 31, 41),
  (113, 5, 7, 31, 41),
  (114, 5, 5, 29, 43),
  (115, 5, 7, 29, 43),
  (116, 5, 5, 23, 47),
  (117, 5, 7, 23, 47),
  (118, 5, 11, 29, 43),
  (119, 5, 5, 31, 43),
  (120, 5, 5, 5, 53),
  (121, 5, 5, 7, 53),
  (122, 5, 7, 7, 53),
  (123, 5, 11, 31, 43),
  (124, 5, 5, 11, 53),
  (125, 5, 7, 11, 53),
  (126, 5, 5, 13, 53),
  (127, 5, 7, 13, 53),
  (128, 5, 11, 11, 53),
  (129, 5, 5, 29, 47),
  (130, 5, 7, 29, 47),
  (131, 5, 5, 17, 53),
  (132, 5, 7, 17, 53),
  (133, 5, 11, 29, 47),
  (134, 5, 5, 19, 53),
  (135, 5, 7, 19, 53),
  (136, 5, 5, 37, 43),
  (137, 5, 7, 37, 43),
  (138, 5, 11, 19, 53),
  (139, 7, 11, 19, 53),
  (140, 5, 11, 37, 43),
  (141, 5, 5, 23, 53),
  (142, 5, 5, 41, 41),
  (143, 5, 7, 41, 41),
  (144, 7, 7, 41, 41),
  (145, 5, 11, 23, 53),
  (146, 5, 11, 41, 41),
  (147, 5, 13, 23, 53),
  (148, 5, 5, 5, 59),
  (149, 5, 5, 7, 59),
  (150, 5, 7, 7, 59),
  (151, 5, 5, 37, 47),
  (152, 5, 5, 11, 59),
  (153, 5, 7, 11, 59),
  (154, 5, 5, 13, 59),
  (155, 5, 7, 13, 59),
  (156, 5, 5, 43, 43),
  (157, 5, 7, 43, 43),
  (158, 5, 5, 5, 61),
  (159, 5, 5, 7, 61),
  (160, 5, 7, 7, 61),
  (161, 7, 7, 7, 61),
  (162, 5, 5, 11, 61),
  (163, 5, 7, 11, 61),
  (164, 5, 5, 13, 61),
  (165, 5, 7, 13, 61),
  (166, 5, 11, 11, 61),
  (167, 5, 17, 43, 43),
  (168, 5, 11, 13, 61),
  (169, 5, 5, 17, 61),
  (170, 5, 7, 17, 61),
  (171, 5, 5, 43, 47),
  (172, 5, 5, 19, 61),
  (173, 5, 7, 19, 61),
  (174, 7, 7, 19, 61),
  (175, 5, 11, 43, 47),
  (176, 5, 5, 37, 53),
  (177, 5, 7, 37, 53),
  (178, 5, 13, 19, 61),
  (179, 5, 5, 23, 61),
  (180, 5, 7, 23, 61),
  (181, 5, 31, 41, 41),
  (182, 5, 5, 29, 59),
  (183, 5, 7, 29, 59),
  (184, 7, 7, 29, 59),
  (185, 5, 13, 23, 61),
  (186, 5, 5, 47, 47),
  (187, 5, 5, 31, 59),
  (188, 5, 7, 31, 59),
  (189, 5, 5, 41, 53),
  (190, 5, 5, 5, 67),
  (191, 5, 5, 7, 67),
  (192, 5, 5, 29, 61),
  (193, 5, 7, 29, 61),
  (194, 5, 5, 11, 67),
  (195, 5, 7, 11, 67),
  (196, 5, 5, 13, 67),
  (197, 5, 5, 31, 61),
  (198, 5, 7, 31, 61),
  (199, 7, 7, 31, 61),
  (200, 5, 11, 13, 67)]

def good (p : ℕ) : Bool := ptest p && decide (5 ≤ p)

def ok (n : ℕ) : Bool :=
  wit.any fun w => w.1 == n && good w.2.1 && good w.2.2.1 && good w.2.2.2.1 && good w.2.2.2.2 &&
    24 * n + 4 == w.2.1 ^ 2 + w.2.2.1 ^ 2 + w.2.2.2.1 ^ 2 + w.2.2.2.2 ^ 2

def allok : Bool := (List.range 201).all fun n => decide (n < 4) || ok n

set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

lemma good_sound (p : ℕ) (h : good p = true) : p.Prime ∧ 5 ≤ p := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(ptest_iff _).mp h.1, h.2⟩

lemma ok_sound (n : ℕ) (h : ok n = true) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧
      24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  simp only [ok, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨w, -, ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩ := h
  obtain ⟨a1, b1⟩ := good_sound _ h1
  obtain ⟨a2, b2⟩ := good_sound _ h2
  obtain ⟨a3, b3⟩ := good_sound _ h3
  obtain ⟨a4, b4⟩ := good_sound _ h4
  exact ⟨_, _, _, _, a1, a2, a3, a4, b1, b2, b3, b4, h5⟩

end A323016H1

theorem OMA.solution : OMA.R_oeis_a323016_R1.H1 := by
  intro n hn h1
  have h := A323016H1.allok_true
  simp only [A323016H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h n (by omega) with h2 | h2
  · omega
  · exact A323016H1.ok_sound n h2
