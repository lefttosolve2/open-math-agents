import OMAReductions.R_oeis_a350034_R1

open OMA.S_oeis_a350034

private def wits350034 : List (ℕ × ℕ) :=
  [(1, 0), (2, 1), (3, 1), (4, 2), (5, 11), (6, 1), (7, 3), (8, 3), (9, 2), (10, 12), (11, 7), (12, 2), (13, 9), (14, 4), (15, 12), (16, 4), (17, 6), (18, 2), (19, 6), (20, 13), (21, 4), (22, 8), (23, 16), (24, 3), (25, 6), (26, 10), (27, 3), (28, 5), (29, 13), (30, 12), (31, 12), (32, 5), (33, 8), (34, 7), (35, 12), (36, 2), (37, 14), (38, 7), (39, 10), (40, 14), (41, 9), (42, 4), (43, 4), (44, 9), (45, 13), (46, 17), (47, 21), (48, 4), (49, 11), (50, 7), (51, 7), (52, 11), (53, 19), (54, 3), (55, 19), (56, 6), (57, 7), (58, 14), (59, 18), (60, 13), (61, 9), (62, 13), (63, 5), (64, 6), (65, 13), (66, 8), (67, 8), (68, 8), (69, 17), (70, 13), (71, 20), (72, 3), (73, 11), (74, 15), (75, 7), (76, 8), (77, 15), (78, 10), (79, 10), (80, 15), (81, 4), (82, 10), (83, 15), (84, 5), (85, 22), (86, 5), (87, 14), (88, 10), (89, 17), (90, 13), (91, 10), (92, 18), (93, 13), (94, 22), (95, 45), (96, 5), (97, 6), (98, 12), (99, 9), (100, 8)]

private theorem wits_fst : wits350034.map Prod.fst = List.range' 1 100 := by
  set_option maxRecDepth 4096 in
  decide

private theorem wits_ok : wits350034.all (fun p => decide (a^[p.2] p.1 = 1)) = true := by
  set_option maxRecDepth 4096 in
  decide

theorem OMA.solution : OMA.R_oeis_a350034_R1.H1 := by
  intro n hn1 hn2
  have hm : n ∈ List.range' 1 100 := List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨n', k⟩, ht, hEq⟩ := hm
  dsimp at hEq
  subst hEq
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [decide_eq_true_eq] at hok
  exact ⟨k, hok⟩
