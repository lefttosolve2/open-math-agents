import OMAReductions.R_oeis_a092950_R1
import Mathlib

-- Step oeis-a092950.R1.H1: for 2 <= n <= 300, an explicit index j <= 2(n - 1) with seqVal n j prime.

namespace A092o8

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


def tab : List (ℕ × ℕ) := [(2, 0), (3, 0), (4, 5), (5, 0), (6, 1), (7, 0), (8, 1), (9, 1), (10, 5), (11, 0), (12, 13), (13, 0), (14, 1), (15, 1), (16, 5), (17, 0), (18, 1), (19, 0), (20, 1), (21, 1), (22, 5), (23, 0), (24, 9), (25, 4), (26, 1), (27, 2), (28, 17), (29, 0), (30, 1), (31, 0), (32, 5), (33, 1), (34, 17), (35, 1), (36, 1), (37, 0), (38, 9), (39, 1), (40, 5), (41, 0), (42, 9), (43, 0), (44, 1), (45, 2), (46, 5), (47, 0), (48, 1), (49, 5), (50, 1), (51, 1), (52, 5), (53, 0), (54, 1), (55, 4), (56, 1), (57, 2), (58, 17), (59, 0), (60, 21), (61, 0), (62, 9), (63, 1), (64, 5), (65, 1), (66, 9), (67, 0), (68, 1), (69, 1), (70, 5), (71, 0), (72, 13), (73, 0), (74, 1), (75, 1), (76, 17), (77, 2), (78, 1), (79, 0), (80, 17), (81, 1), (82, 5), (83, 0), (84, 9), (85, 5), (86, 1), (87, 2), (88, 17), (89, 0), (90, 1), (91, 4), (92, 5), (93, 8), (94, 5), (95, 1), (96, 1), (97, 0), (98, 1), (99, 1), (100, 17), (101, 0), (102, 9), (103, 0), (104, 9), (105, 1), (106, 17), (107, 0), (108, 9), (109, 0), (110, 5), (111, 1), (112, 5), (113, 0), (114, 1), (115, 5), (116, 1), (117, 8), (118, 17), (119, 1), (120, 1), (121, 4), (122, 9), (123, 9), (124, 5), (125, 1), (126, 9), (127, 0), (128, 1), (129, 2), (130, 5), (131, 0), (132, 13), (133, 4), (134, 1), (135, 1), (136, 5), (137, 0), (138, 1), (139, 0), (140, 1), (141, 1), (142, 5), (143, 4), (144, 9), (145, 4), (146, 1), (147, 2), (148, 29), (149, 0), (150, 13), (151, 0), (152, 5), (153, 1), (154, 5), (155, 1), (156, 1), (157, 0), (158, 1), (159, 8), (160, 17), (161, 2), (162, 9), (163, 0), (164, 5), (165, 1), (166, 29), (167, 0), (168, 1), (169, 5), (170, 5), (171, 2), (172, 5), (173, 0), (174, 1), (175, 4), (176, 1), (177, 2), (178, 41), (179, 0), (180, 13), (181, 0), (182, 5), (183, 1), (184, 17), (185, 4), (186, 1), (187, 4), (188, 9), (189, 1), (190, 5), (191, 0), (192, 9), (193, 0), (194, 1), (195, 2), (196, 5), (197, 0), (198, 1), (199, 0), (200, 1), (201, 14), (202, 65), (203, 8), (204, 1), (205, 4), (206, 5), (207, 8), (208, 29), (209, 1), (210, 1), (211, 0), (212, 5), (213, 8), (214, 17), (215, 1), (216, 1), (217, 4), (218, 9), (219, 1), (220, 5), (221, 1), (222, 25), (223, 0), (224, 1), (225, 2), (226, 5), (227, 0), (228, 1), (229, 0), (230, 1), (231, 1), (232, 53), (233, 0), (234, 33), (235, 4), (236, 13), (237, 2), (238, 17), (239, 0), (240, 21), (241, 0), (242, 9), (243, 1), (244, 17), (245, 1), (246, 13), (247, 5), (248, 9), (249, 1), (250, 5), (251, 0), (252, 25), (253, 10), (254, 1), (255, 2), (256, 5), (257, 0), (258, 9), (259, 6), (260, 1), (261, 1), (262, 65), (263, 0), (264, 13), (265, 4), (266, 5), (267, 2), (268, 17), (269, 0), (270, 1), (271, 0), (272, 9), (273, 1), (274, 5), (275, 2), (276, 9), (277, 0), (278, 1), (279, 2), (280, 5), (281, 0), (282, 13), (283, 0), (284, 1), (285, 1), (286, 17), (287, 4), (288, 1), (289, 5), (290, 17), (291, 2), (292, 5), (293, 0), (294, 9), (295, 5), (296, 1), (297, 8), (298, 17), (299, 1), (300, 1)]

set_option maxRecDepth 100000 in
lemma cover : ∀ n < 301, 2 ≤ n → tab.any (fun e => e.1 == n && decide (e.2 ≤ 2 * (e.1 - 1)) &&
    ptest (OMA.S_oeis_a092950.seqVal e.1 e.2)) = true := by
  decide +kernel

end A092o8

theorem OMA.solution : OMA.R_oeis_a092950_R1.H1 := by
  intro n hn h2
  have hc := A092o8.cover n (by omega) h2
  rw [List.any_eq_true] at hc
  obtain ⟨e, -, he⟩ := hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨rfl, hj⟩, hp⟩ := he
  exact ⟨e.2, hj, (A092o8.ptest_iff _).1 hp⟩
