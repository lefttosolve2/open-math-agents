import OMAReductions.R_oeis_a154404_R1

open OMA.S_oeis_a154404

private def isPrime200 (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 14).all (fun d => d * d > p || p % d != 0)

private theorem isPrime200_sound {p : ℕ} (hp200 : p ≤ 200) (h : isPrime200 p = true) :
    p.Prime := by
  simp only [isPrime200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
  have hm_lt : p.minFac < 16 := by nlinarith
  have hm_mem : p.minFac ∈ List.range' 2 14 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod

private def fibVal : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 5
  | _ => 0

private def catVal : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 14
  | 5 => 42
  | 6 => 132
  | _ => 0

private theorem fibVal_eq {s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ 5) : fibVal s = Nat.fib s := by
  have hs : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl | rfl | rfl <;> decide

private theorem catVal_eq {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 6) : catVal t = catalan t := by
  have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [catVal, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose] <;>
    decide

private def wits154404 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5, 3, 2, 1), (6, 3, 2, 2), (7, 5, 2, 1), (8, 5, 2, 2), (9, 7, 2, 1), (10, 7, 2, 2), (11, 5, 2, 3), (12, 5, 3, 3), (13, 11, 2, 1), (14, 11, 2, 2), (15, 13, 2, 1), (16, 13, 2, 2), (17, 11, 2, 3), (18, 3, 2, 4), (19, 17, 2, 1), (20, 17, 2, 2), (21, 19, 2, 1), (22, 19, 2, 2), (23, 17, 2, 3), (24, 17, 3, 3), (25, 23, 2, 1), (26, 23, 2, 2), (27, 23, 3, 2), (28, 13, 2, 4), (29, 23, 2, 3), (30, 23, 3, 3), (31, 29, 2, 1), (32, 29, 2, 2), (33, 31, 2, 1), (34, 31, 2, 2), (35, 29, 2, 3), (36, 29, 3, 3), (37, 31, 2, 3), (38, 23, 2, 4), (39, 37, 2, 1), (40, 37, 2, 2), (41, 37, 3, 2), (42, 37, 4, 2), (43, 41, 2, 1), (44, 41, 2, 2), (45, 43, 2, 1), (46, 43, 2, 2), (47, 41, 2, 3), (48, 5, 2, 5), (49, 47, 2, 1), (50, 47, 2, 2), (51, 47, 3, 2), (52, 37, 2, 4), (53, 47, 2, 3), (54, 11, 2, 5), (55, 53, 2, 1), (56, 53, 2, 2), (57, 53, 3, 2), (58, 43, 2, 4), (59, 53, 2, 3), (60, 17, 2, 5), (61, 59, 2, 1), (62, 59, 2, 2), (63, 61, 2, 1), (64, 61, 2, 2), (65, 59, 2, 3), (66, 23, 2, 5), (67, 61, 2, 3), (68, 53, 2, 4), (69, 67, 2, 1), (70, 67, 2, 2), (71, 67, 3, 2), (72, 29, 2, 5), (73, 71, 2, 1), (74, 71, 2, 2), (75, 73, 2, 1), (76, 73, 2, 2), (77, 71, 2, 3), (78, 71, 3, 3), (79, 73, 2, 3), (80, 37, 2, 5), (81, 79, 2, 1), (82, 79, 2, 2), (83, 79, 3, 2), (84, 41, 2, 5), (85, 83, 2, 1), (86, 83, 2, 2), (87, 83, 3, 2), (88, 73, 2, 4), (89, 83, 2, 3), (90, 47, 2, 5), (91, 89, 2, 1), (92, 89, 2, 2), (93, 89, 3, 2), (94, 79, 2, 4), (95, 89, 2, 3), (96, 53, 2, 5), (97, 53, 3, 5), (98, 83, 2, 4), (99, 97, 2, 1), (100, 97, 2, 2), (101, 97, 3, 2), (102, 59, 2, 5), (103, 101, 2, 1), (104, 101, 2, 2), (105, 103, 2, 1), (106, 103, 2, 2), (107, 101, 2, 3), (108, 101, 3, 3), (109, 107, 2, 1), (110, 107, 2, 2), (111, 109, 2, 1), (112, 109, 2, 2), (113, 107, 2, 3), (114, 71, 2, 5), (115, 113, 2, 1), (116, 113, 2, 2), (117, 113, 3, 2), (118, 103, 2, 4), (119, 113, 2, 3), (120, 113, 3, 3), (121, 113, 4, 3), (122, 107, 2, 4), (123, 107, 3, 4), (124, 109, 2, 4), (125, 109, 3, 4), (126, 83, 2, 5), (127, 83, 3, 5), (128, 113, 2, 4), (129, 127, 2, 1), (130, 127, 2, 2), (131, 127, 3, 2), (132, 89, 2, 5), (133, 131, 2, 1), (134, 131, 2, 2), (135, 131, 3, 2), (136, 3, 2, 6), (137, 131, 2, 3), (138, 5, 2, 6), (139, 137, 2, 1), (140, 137, 2, 2), (141, 139, 2, 1), (142, 139, 2, 2), (143, 137, 2, 3), (144, 101, 2, 5), (145, 139, 2, 3), (146, 131, 2, 4), (147, 131, 3, 4), (148, 131, 4, 4), (149, 139, 5, 3), (150, 107, 2, 5), (151, 149, 2, 1), (152, 149, 2, 2), (153, 151, 2, 1), (154, 151, 2, 2), (155, 149, 2, 3), (156, 113, 2, 5), (157, 151, 2, 3), (158, 151, 3, 3), (159, 157, 2, 1), (160, 157, 2, 2), (161, 157, 3, 2), (162, 29, 2, 6), (163, 157, 2, 3), (164, 149, 2, 4), (165, 163, 2, 1), (166, 163, 2, 2), (167, 163, 3, 2), (168, 163, 4, 2), (169, 167, 2, 1), (170, 167, 2, 2), (171, 167, 3, 2), (172, 157, 2, 4), (173, 167, 2, 3), (174, 131, 2, 5), (175, 173, 2, 1), (176, 173, 2, 2), (177, 173, 3, 2), (178, 163, 2, 4), (179, 173, 2, 3), (180, 137, 2, 5), (181, 179, 2, 1), (182, 179, 2, 2), (183, 181, 2, 1), (184, 181, 2, 2), (185, 179, 2, 3), (186, 53, 2, 6), (187, 181, 2, 3), (188, 173, 2, 4), (189, 173, 3, 4), (190, 173, 4, 4), (191, 181, 5, 3), (192, 149, 2, 5), (193, 191, 2, 1), (194, 191, 2, 2), (195, 193, 2, 1), (196, 193, 2, 2), (197, 191, 2, 3), (198, 191, 3, 3), (199, 197, 2, 1), (200, 197, 2, 2)]

private def ok154404 (x : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, p, s, t) := x
  p ≤ n && 2 ≤ s && s ≤ 5 && 1 ≤ t && t ≤ 6 && t ≤ n && p % 2 == 1 &&
    p ≤ 200 && isPrime200 p && p + fibVal s + catVal t == n

private theorem wits_fst : wits154404.map Prod.fst = List.range' 5 196 := by
  set_option maxRecDepth 4096 in
  decide

private theorem wits_ok : wits154404.all ok154404 = true := by
  set_option maxRecDepth 4096 in
  decide

theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  intro n hn1 hn2
  have hm : n ∈ List.range' 5 196 := List.mem_range'.mpr ⟨n - 5, by omega, by omega⟩
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨n', p, s, t⟩, ht, hEq⟩ := hm
  dsimp at hEq
  rcases hEq with rfl
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [ok154404, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpn, hs2⟩, hs5⟩, ht1⟩, ht6⟩, htn⟩, hodd⟩, hp200⟩, hp_ok⟩, hsum⟩
  have hp_prime : p.Prime := isPrime200_sound hp200 hp_ok
  have hp_odd : Odd p := Nat.odd_iff.mpr hodd
  have hsum' : p + Nat.fib s + catalan t = n' := by
    rw [← fibVal_eq hs2 hs5, ← catVal_eq ht1 ht6]
    exact hsum
  refine Finset.card_pos.mpr ⟨(p, s, t), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  exact ⟨⟨by omega, ⟨by omega, by omega⟩, ⟨ht1, htn⟩⟩, hp_prime, hp_odd, hsum'⟩
