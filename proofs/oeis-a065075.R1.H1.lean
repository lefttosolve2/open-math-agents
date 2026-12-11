import OMAReductions.R_oeis_a065075_R1

namespace A065075CheckedCoverage

/-- The checker used in the imported reduction. The defining equality identifies it
through the exact hypothesis type, so the recurrence is inherited from upstream. -/
def originalCheck : Fin 2001 → Fin 223 → Fin 263 → Bool := by
  let check : Fin 2001 → Fin 223 → Fin 263 → Bool := ?_
  have exactType :
      (∀ m : Fin 2001, 100 < m.val → m.val % 3 ≠ 0 →
        ∃ h : Fin 223, ∃ fuel : Fin 263, check m h fuel = true) =
        OMA.R_oeis_a065075_R1.H1 := by
    rfl
  exact check

-- Decimal-block witnesses found by independent integer search. Every witness is
-- evaluated by the original checker in the Lean kernel.
set_option maxRecDepth 100000 in
def certificates : Array (ℕ × ℕ) := #[
  (10,11), (0,0), (10,11), (10,18), (0,0), (10,18), (10,29), (0,0), (11,14), (11,14), (0,0), (11,14),
  (11,15), (0,0), (11,20), (11,16), (0,0), (12,25), (12,17), (0,0), (12,15), (12,15), (0,0), (12,28),
  (12,23), (0,0), (12,23), (13,25), (0,0), (13,37), (13,27), (0,0), (13,49), (13,28), (0,0), (14,30),
  (14,24), (0,0), (14,19), (14,19), (0,0), (14,20), (14,20), (0,0), (14,21), (14,41), (0,0), (15,29),
  (15,43), (0,0), (15,26), (15,57), (0,0), (15,45), (15,39), (0,0), (16,66), (16,24), (0,0), (16,18),
  (16,72), (0,0), (16,44), (16,67), (0,0), (17,88), (17,30), (0,0), (17,36), (17,31), (0,0), (18,83),
  (18,58), (0,0), (18,28), (18,23), (0,0), (18,18), (18,19), (0,0), (18,24), (19,105), (0,0), (19,21),
  (19,18), (0,0), (19,22), (19,18), (0,0), (19,23), (19,23), (0,0), (20,21), (20,32), (0,0), (20,17),
  (20,71), (0,0), (21,20), (21,16), (0,0), (21,16), (21,30), (0,0), (21,23), (21,22), (0,0), (22,70),
  (22,23), (0,0), (22,15), (22,15), (0,0), (22,29), (22,35), (0,0), (23,50), (23,46), (0,0), (23,16),
  (23,16), (0,0), (23,16), (23,16), (0,0), (23,17), (24,51), (0,0), (24,59), (24,101), (0,0), (24,34),
  (24,28), (0,0), (24,34), (24,33), (0,0), (25,17), (25,11), (0,0), (25,14), (25,15), (0,0), (25,27),
  (26,57), (0,0), (26,42), (26,28), (0,0), (26,35), (26,32), (0,0), (27,54), (27,17), (0,0), (27,35),
  (27,13), (0,0), (27,17), (27,24), (0,0), (27,25), (28,48), (0,0), (28,39), (28,33), (0,0), (28,24),
  (28,24), (0,0), (28,28), (29,39), (0,0), (29,43), (29,16), (0,0), (29,16), (29,17), (0,0), (29,17),
  (30,35), (0,0), (30,21), (30,35), (0,0), (30,20), (30,25), (0,0), (30,29), (30,33), (0,0), (31,101),
  (30,30), (0,0), (31,45), (31,64), (0,0), (31,64), (32,42), (0,0), (32,37), (32,21), (0,0), (32,37),
  (32,37), (0,0), (32,32), (32,71), (0,0), (33,36), (33,36), (0,0), (33,39), (33,39), (0,0), (33,37),
  (34,66), (0,0), (34,72), (34,42), (0,0), (34,36), (34,21), (0,0), (34,36), (34,36), (0,0), (34,42),
  (34,43), (0,0), (35,48), (35,78), (0,0), (36,64), (35,54), (0,0), (36,29), (36,40), (0,0), (36,17),
  (36,17), (0,0), (36,24), (36,21), (0,0), (37,47), (37,23), (0,0), (37,24), (37,26), (0,0), (37,27),
  (38,86), (0,0), (38,29), (38,29), (0,0), (38,17), (38,17), (0,0), (38,23), (38,39), (0,0), (39,68),
  (39,22), (0,0), (39,19), (39,33), (0,0), (39,22), (40,53), (0,0), (40,21), (40,31), (0,0), (40,12),
  (40,35), (0,0), (40,20), (40,41), (0,0), (41,36), (41,80), (0,0), (41,37), (41,16), (0,0), (41,23),
  (41,19), (0,0), (42,92), (42,29), (0,0), (42,35), (42,35), (0,0), (42,31), (43,52), (0,0), (43,52),
  (43,34), (0,0), (43,20), (43,19), (0,0), (43,21), (44,34), (0,0), (44,34), (44,34), (0,0), (44,53),
  (44,30), (0,0), (44,30), (44,31), (0,0), (45,28), (45,28), (0,0), (45,15), (45,30), (0,0), (45,32),
  (45,42), (0,0), (46,32), (46,48), (0,0), (46,51), (46,41), (0,0), (46,30), (47,48), (0,0), (47,32),
  (47,23), (0,0), (47,23), (47,29), (0,0), (47,41), (47,33), (0,0), (47,30), (48,49), (0,0), (48,42),
  (48,42), (0,0), (48,40), (48,43), (0,0), (49,47), (49,28), (0,0), (49,32), (49,30), (0,0), (49,33),
  (49,33), (0,0), (50,47), (50,48), (0,0), (50,27), (50,32), (0,0), (50,31), (50,35), (0,0), (51,41),
  (51,46), (0,0), (51,28), (51,32), (0,0), (51,32), (51,32), (0,0), (52,70), (52,46), (0,0), (52,34),
  (52,32), (0,0), (52,26), (52,28), (0,0), (52,32), (52,34), (0,0), (52,53), (53,138), (0,0), (53,78),
  (54,79), (0,0), (54,61), (54,29), (0,0), (54,33), (54,38), (0,0), (54,52), (55,60), (0,0), (55,27),
  (55,29), (0,0), (55,31), (55,42), (0,0), (55,26), (55,33), (0,0), (56,27), (56,47), (0,0), (56,30),
  (56,31), (0,0), (56,18), (56,18), (0,0), (57,71), (57,26), (0,0), (57,30), (57,30), (0,0), (57,31),
  (57,32), (0,0), (58,41), (58,41), (0,0), (58,23), (58,13), (0,0), (58,23), (58,29), (0,0), (58,42),
  (59,78), (0,0), (59,48), (59,78), (0,0), (59,42), (59,66), (0,0), (60,29), (60,29), (0,0), (60,13),
  (60,39), (0,0), (60,27), (60,29), (0,0), (61,40), (61,70), (0,0), (61,29), (61,30), (0,0), (61,40),
  (61,32), (0,0), (62,55), (62,23), (0,0), (62,35), (62,29), (0,0), (62,35), (62,45), (0,0), (63,69),
  (63,51), (0,0), (63,26), (63,34), (0,0), (63,34), (63,31), (0,0), (63,44), (64,100), (0,0), (64,134),
  (64,62), (0,0), (64,35), (64,34), (0,0), (65,28), (65,28), (0,0), (65,22), (65,29), (0,0), (65,48),
  (65,39), (0,0), (66,37), (66,33), (0,0), (66,38), (66,38), (0,0), (66,38), (66,38), (0,0), (67,51),
  (67,36), (0,0), (67,34), (67,29), (0,0), (67,36), (67,42), (0,0), (68,51), (68,35), (0,0), (68,50),
  (68,26), (0,0), (68,36), (68,24), (0,0), (69,40), (69,33), (0,0), (69,24), (69,39), (0,0), (69,25),
  (69,33), (0,0), (69,25), (70,66), (0,0), (70,37), (70,54), (0,0), (70,36), (70,29), (0,0), (70,40),
  (70,59), (0,0), (71,39), (71,66), (0,0), (71,81), (71,34), (0,0), (71,36), (71,42), (0,0), (72,107),
  (72,57), (0,0), (72,57), (72,72), (0,0), (73,76), (73,77), (0,0), (73,41), (73,41), (0,0), (73,30),
  (73,34), (0,0), (74,146), (74,35), (0,0), (74,35), (74,26), (0,0), (74,27), (74,28), (0,0), (75,101),
  (75,88), (0,0), (75,58), (75,32), (0,0), (75,22), (75,44), (0,0), (76,32), (76,23), (0,0), (76,32),
  (76,32), (0,0), (76,28), (76,35), (0,0), (77,63), (77,39), (0,0), (77,32), (77,31), (0,0), (77,32),
  (77,35), (0,0), (78,168), (78,43), (0,0), (78,43), (78,20), (0,0), (78,26), (78,38), (0,0), (79,138),
  (79,33), (0,0), (79,37), (79,35), (0,0), (79,25), (79,24), (0,0), (80,36), (80,142), (0,0), (80,12),
  (80,24), (0,0), (80,25), (80,38), (0,0), (80,36), (80,37), (0,0), (81,38), (81,60), (0,0), (81,78),
  (81,39), (0,0), (82,53), (82,29), (0,0), (82,58), (82,38), (0,0), (82,55), (82,69), (0,0), (83,147),
  (83,69), (0,0), (83,57), (83,55), (0,0), (83,44), (83,33), (0,0), (84,142), (84,51), (0,0), (84,54),
  (84,31), (0,0), (84,30), (84,43), (0,0), (84,30), (84,33), (0,0), (85,32), (85,43), (0,0), (85,32),
  (85,38), (0,0), (86,125), (85,45), (0,0), (86,78), (86,42), (0,0), (86,29), (86,18), (0,0), (86,38),
  (87,23), (0,0), (87,24), (87,43), (0,0), (87,68), (87,55), (0,0), (88,125), (88,53), (0,0), (88,29),
  (88,30), (0,0), (88,42), (88,30), (0,0), (88,38), (89,90), (0,0), (89,42), (89,42), (0,0), (89,43),
  (89,102), (0,0), (89,66), (89,54), (0,0), (89,47), (90,137), (0,0), (90,108), (90,108), (0,0), (91,95),
  (90,102), (0,0), (91,29), (91,41), (0,0), (91,48), (91,29), (0,0), (92,94), (92,41), (0,0), (92,47),
  (92,41), (0,0), (92,29), (92,49), (0,0), (93,93), (93,52), (0,0), (93,46), (93,29), (0,0), (93,29),
  (93,46), (0,0), (93,41), (93,53), (0,0), (94,92), (94,34), (0,0), (94,52), (94,53), (0,0), (95,51),
  (95,140), (0,0), (95,34), (95,40), (0,0), (95,29), (95,35), (0,0), (96,130), (96,68), (0,0), (96,47),
  (96,39), (0,0), (96,31), (96,31), (0,0), (96,62), (97,47), (0,0), (97,35), (97,35), (0,0), (97,45),
  (97,76), (0,0), (97,40), (98,66), (0,0), (98,55), (98,44), (0,0), (98,50), (98,30), (0,0), (99,77),
  (99,77), (0,0), (99,66), (99,45), (0,0), (99,45), (99,27), (0,0), (99,38), (100,60), (0,0), (100,29),
  (100,36), (0,0), (100,38), (100,29), (0,0), (101,77), (101,77), (0,0), (101,28), (101,27), (0,0), (101,33),
  (101,28), (0,0), (102,44), (102,111), (0,0), (102,25), (102,24), (0,0), (102,26), (102,27), (0,0), (103,118),
  (103,121), (0,0), (103,37), (103,26), (0,0), (103,26), (103,32), (0,0), (103,36), (104,106), (0,0), (104,64),
  (104,34), (0,0), (104,34), (104,34), (0,0), (104,28), (105,117), (0,0), (105,28), (105,26), (0,0), (105,27),
  (105,35), (0,0), (105,30), (106,84), (0,0), (106,42), (106,32), (0,0), (106,36), (106,24), (0,0), (106,45),
  (106,28), (0,0), (107,42), (107,38), (0,0), (107,38), (107,32), (0,0), (107,36), (107,46), (0,0), (108,112),
  (108,131), (0,0), (108,198), (108,89), (0,0), (108,112), (109,48), (0,0), (109,46), (109,78), (0,0), (109,90),
  (109,58), (0,0), (110,51), (110,49), (0,0), (110,25), (110,33), (0,0), (110,28), (110,36), (0,0), (111,166),
  (111,137), (0,0), (111,52), (111,36), (0,0), (111,40), (111,28), (0,0), (112,33), (112,32), (0,0), (112,48),
  (112,27), (0,0), (112,31), (112,27), (0,0), (113,118), (113,40), (0,0), (113,46), (113,40), (0,0), (113,25),
  (113,27), (0,0), (114,173), (114,96), (0,0), (114,105), (114,53), (0,0), (114,81), (114,39), (0,0), (115,105),
  (115,104), (0,0), (115,32), (115,58), (0,0), (115,35), (115,47), (0,0), (116,117), (115,58), (0,0), (116,77),
  (116,48), (0,0), (116,25), (116,22), (0,0), (117,96), (117,65), (0,0), (117,44), (117,30), (0,0), (117,39),
  (117,38), (0,0), (117,39), (118,95), (0,0), (118,68), (118,45), (0,0), (118,38), (118,39), (0,0), (118,51),
  (119,75), (0,0), (119,120), (119,83), (0,0), (119,42), (119,30), (0,0), (119,33), (120,57), (0,0), (120,51),
  (120,65), (0,0), (120,40), (120,51), (0,0), (120,30), (120,59), (0,0), (121,32), (121,74), (0,0), (121,42),
  (121,39), (0,0), (122,116), (122,94), (0,0), (122,47), (122,40), (0,0), (122,46), (122,33), (0,0), (123,100),
  (123,101), (0,0), (123,41), (123,23), (0,0), (123,27), (123,29), (0,0), (123,36), (124,108), (0,0), (124,62),
  (124,41), (0,0), (124,55), (124,44), (0,0), (125,46), (125,97), (0,0), (125,35), (125,38), (0,0), (125,28),
  (125,39), (0,0), (125,34), (125,32), (0,0), (126,63), (126,63), (0,0), (126,39), (126,36), (0,0), (126,69),
  (126,38), (0,0), (127,95), (127,43), (0,0), (127,29), (127,59), (0,0), (127,38), (128,92), (0,0), (128,53),
  (128,53), (0,0), (128,41), (128,43), (0,0), (128,46), (129,94), (0,0), (129,71), (129,30), (0,0), (129,38),
  (129,39), (0,0), (129,39), (130,111), (0,0), (130,36), (130,36), (0,0), (130,38), (130,28), (0,0), (130,27),
  (130,32), (0,0), (131,203), (131,63), (0,0), (131,55), (131,49), (0,0), (132,76), (132,84), (0,0), (132,58),
  (132,29), (0,0), (132,38), (132,36), (0,0), (132,50), (132,51), (0,0), (133,95), (133,45), (0,0), (133,66),
  (133,43), (0,0), (134,117), (134,104), (0,0), (134,66), (134,44), (0,0), (134,28), (134,35), (0,0), (134,39),
  (135,92), (0,0), (135,91), (135,37), (0,0), (135,28), (135,36), (0,0), (135,51), (135,44), (0,0), (136,91),
  (136,83), (0,0), (136,22), (136,21), (0,0), (136,38), (137,48), (0,0), (137,29), (137,36), (0,0), (137,37),
  (137,38), (0,0), (137,42), (138,100), (0,0), (138,29), (138,29), (0,0), (138,27), (138,40), (0,0), (138,35),
  (139,82), (0,0), (139,110), (139,63), (0,0), (139,41), (139,33), (0,0), (139,33), (140,102), (0,0), (140,21),
  (140,26), (0,0), (140,27), (140,21), (0,0), (140,26), (140,27), (0,0), (141,27), (141,39), (0,0), (141,40),
  (141,35), (0,0), (141,37), (141,29), (0,0), (142,64), (142,64), (0,0), (142,56), (142,34), (0,0), (143,86),
  (143,100), (0,0), (143,34), (143,40), (0,0), (143,41), (143,41), (0,0), (143,44), (143,42), (0,0), (144,79),
  (144,49), (0,0), (144,63), (144,97), (0,0), (144,47), (144,53), (0,0), (145,87), (145,93), (0,0), (145,46),
  (145,40), (0,0), (145,55), (145,41), (0,0), (146,144), (146,96), (0,0), (146,51), (146,51), (0,0), (147,158),
  (147,78), (0,0), (147,30), (147,30), (0,0), (147,23), (147,35), (0,0), (147,35), (148,89), (0,0), (148,77),
  (148,53), (0,0), (148,61), (148,79), (0,0), (148,48), (149,146), (0,0), (149,45), (149,75), (0,0), (149,54),
  (149,46), (0,0), (149,44), (150,83), (0,0), (150,46), (150,46), (0,0), (150,40), (150,39), (0,0), (150,39),
  (150,47), (0,0), (151,73), (151,31), (0,0), (151,51), (151,32), (0,0), (151,34), (152,97), (0,0), (152,32),
  (152,44), (0,0), (152,45), (152,32), (0,0), (152,33), (152,32), (0,0), (152,33), (153,44), (0,0), (153,55),
  (153,55), (0,0), (153,63), (154,79), (0,0), (154,49), (154,26), (0,0), (154,32), (154,33), (0,0), (155,120),
  (155,149), (0,0), (155,32), (155,113), (0,0), (155,44), (155,50), (0,0), (155,45), (155,53), (0,0), (156,71),
  (156,43), (0,0), (156,26), (156,26), (0,0), (156,58), (156,33), (0,0), (157,74), (157,59), (0,0), (157,46),
  (157,46), (0,0), (157,46), (158,74), (0,0), (158,43), (158,30), (0,0), (158,37), (158,37), (0,0), (158,33),
  (159,105), (0,0), (159,72), (159,80), (0,0), (159,63), (159,53), (0,0), (159,46), (160,103), (0,0), (160,49),
  (160,31), (0,0), (160,31), (160,31), (0,0), (160,31), (160,32), (0,0), (161,91), (161,51), (0,0), (161,70),
  (161,45), (0,0), (161,39), (162,54), (0,0), (162,49), (162,54), (0,0), (162,32), (162,44), (0,0), (162,50),
  (162,62), (0,0), (162,64), (163,84), (0,0), (163,70), (163,69), (0,0), (163,62), (163,63), (0,0), (163,69),
  (164,228), (0,0), (164,126), (163,82), (0,0), (165,90), (165,90), (0,0), (165,48), (165,54), (0,0), (165,52),
  (165,45), (0,0), (165,53), (166,134), (0,0), (166,172), (166,126), (0,0), (166,62), (166,62), (0,0), (166,92),
  (167,72), (0,0), (167,66), (167,49), (0,0), (167,36), (167,55), (0,0), (167,50), (167,45), (0,0), (168,67),
  (168,72), (0,0), (168,54), (168,87), (0,0), (168,46), (169,113), (0,0), (169,72), (169,72), (0,0), (169,72),
  (169,25), (0,0), (169,31), (169,44), (0,0), (170,79), (170,67), (0,0), (170,56), (170,40), (0,0), (170,56),
  (170,47), (0,0), (171,72), (171,66), (0,0), (171,67), (171,42), (0,0), (171,37), (171,37), (0,0), (172,78),
  (172,79), (0,0), (172,67), (172,67), (0,0), (172,49), (172,43), (0,0), (173,71), (173,66), (0,0), (173,66),
  (173,67), (0,0), (173,73), (173,73), (0,0), (173,43), (174,72), (0,0), (174,72), (174,72), (0,0), (174,48),
  (174,54), (0,0), (174,43), (175,101), (0,0), (175,42), (175,66), (0,0), (175,36), (175,42), (0,0), (176,108),
  (176,90), (0,0), (176,37), (176,43), (0,0), (176,73), (177,78), (0,0), (177,72), (177,66), (0,0), (177,66),
  (177,36), (0,0), (177,79), (177,67), (0,0), (178,84), (178,84), (0,0), (178,72), (178,72), (0,0), (178,48),
  (178,49), (0,0), (179,186), (179,90), (0,0), (179,150), (179,66), (0,0), (179,66), (179,78), (0,0), (180,102),
  (180,150), (0,0), (180,54), (180,54), (0,0), (180,66), (180,72), (0,0), (181,250), (180,66), (0,0), (181,198),
  (181,66), (0,0), (181,90), (181,96), (0,0), (182,192), (182,137), (0,0), (182,186), (182,126), (0,0), (182,72),
  (182,68), (0,0), (182,72), (183,185), (0,0), (183,113), (183,113), (0,0), (183,95), (183,53), (0,0), (183,55),
  (184,70), (0,0), (184,65), (184,47), (0,0), (184,47), (184,47), (0,0), (185,130), (185,88), (0,0), (185,35),
  (185,41), (0,0), (185,35), (185,36), (0,0), (185,42), (186,106), (0,0), (186,65), (186,65), (0,0), (186,76),
  (187,82), (0,0), (187,41), (187,29), (0,0), (187,32), (187,36), (0,0), (187,37), (188,145), (0,0), (188,70),
  (188,64), (0,0), (188,41), (188,35), (0,0), (188,49), (189,87), (0,0), (189,81), (189,64), (0,0), (189,46),
  (189,28), (0,0), (189,30), (189,42), (0,0), (190,65), (190,64), (0,0), (190,54), (190,47), (0,0), (190,47),
  (190,51), (0,0), (191,65), (191,69), (0,0), (191,63), (191,64), (0,0), (191,30), (191,35), (0,0), (192,82),
  (192,63), (0,0), (192,68), (192,41), (0,0), (192,52), (192,65), (0,0), (193,62), (193,52), (0,0), (193,40),
  (193,30), (0,0), (193,32), (193,36), (0,0), (194,79), (194,51), (0,0), (194,39), (194,85), (0,0), (194,40),
  (194,41), (0,0), (195,57), (195,69), (0,0), (195,29), (195,40), (0,0), (195,35), (195,35), (0,0), (196,73),
  (196,68), (0,0), (196,30), (196,34), (0,0), (196,68), (196,35), (0,0), (197,70), (197,46), (0,0), (197,65),
  (197,65), (0,0), (197,53), (197,52), (0,0), (198,45), (198,67), (0,0), (198,70), (198,60), (0,0), (198,79),
  (199,149), (0,0), (199,148), (199,65), (0,0), (199,67), (199,59), (0,0), (199,72), (199,79), (0,0), (200,71),
  (200,71), (0,0), (200,65), (200,73), (0,0), (200,44), (200,61), (0,0), (200,67), (201,136), (0,0), (201,262),
  (201,71), (0,0), (201,82), (201,61), (0,0), (202,69), (202,69), (0,0), (202,34), (202,39), (0,0), (202,34),
  (202,36), (0,0), (203,76), (203,65), (0,0), (203,78), (203,66), (0,0), (203,78), (203,91), (0,0), (204,69),
  (204,28), (0,0), (204,28), (204,29), (0,0), (204,29), (204,29), (0,0), (205,108), (205,75), (0,0), (205,39),
  (205,43), (0,0), (205,46), (205,39), (0,0), (206,44), (206,39), (0,0), (206,23), (206,22), (0,0), (206,42),
  (206,28), (0,0), (207,70), (207,64), (0,0), (207,55), (207,43), (0,0), (207,34), (207,40), (0,0), (208,86),
  (208,58), (0,0), (208,69), (208,69), (0,0), (208,57), (209,39), (0,0), (209,28), (209,111), (0,0), (209,43),
  (209,29), (0,0), (209,33), (210,127), (0,0), (210,33), (210,37), (0,0), (210,58), (210,53), (0,0), (210,33),
  (210,35), (0,0), (211,76), (211,32), (0,0), (211,37), (211,28), (0,0), (211,30), (212,71), (0,0), (212,104),
  (212,62), (0,0), (212,29), (212,63), (0,0), (212,34), (212,75), (0,0), (213,67), (213,62), (0,0), (213,47),
  (213,43), (0,0), (213,37), (213,44), (0,0), (214,163), (214,58), (0,0), (214,52), (214,71), (0,0), (214,47),
  (214,41), (0,0), (215,67), (215,71), (0,0), (215,55), (215,55), (0,0), (215,62), (215,62), (0,0), (216,104),
  (216,55), (0,0), (216,59), (216,54), (0,0), (216,42), (216,37), (0,0), (217,88), (217,53), (0,0), (217,76),
  (217,58), (0,0), (217,42), (217,46), (0,0), (218,127), (218,65), (0,0), (218,66), (218,65), (0,0), (218,62),
  (218,58), (0,0), (218,67), (218,71), (0,0), (219,171), (219,240), (0,0), (219,101), (219,65), (0,0), (220,38),
  (220,97), (0,0), (220,69), (220,43)
]

def checkAt (m : Fin 2001) : Bool :=
  if 100 < m.val ∧ m.val % 3 ≠ 0 then
    let data := certificates[m.val - 101]?.getD (0, 0)
    let h : Fin 223 := ⟨data.1 % 223, Nat.mod_lt _ (by decide)⟩
    let fuel : Fin 263 := ⟨data.2 % 263, Nat.mod_lt _ (by decide)⟩
    originalCheck m h fuel
  else true

def blockIndex (block offset : ℕ) : Fin 2001 :=
  ⟨(10 * block + offset) % 2001, Nat.mod_lt _ (by decide)⟩

def checkBlock (block : ℕ) : Bool :=
  (List.range 10).all (fun offset => checkAt (blockIndex block offset))

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk00 (block : ℕ) (lower : 0 ≤ block) (upper : block < 60) :
    checkBlock block = true := by
  interval_cases block
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked060 : checkBlock 60 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked061 : checkBlock 61 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked062 : checkBlock 62 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked063 : checkBlock 63 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked064 : checkBlock 64 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked065 : checkBlock 65 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked066 : checkBlock 66 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked067 : checkBlock 67 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked068 : checkBlock 68 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked069 : checkBlock 69 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked070 : checkBlock 70 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked071 : checkBlock 71 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked072 : checkBlock 72 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked073 : checkBlock 73 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked074 : checkBlock 74 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked075 : checkBlock 75 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked076 : checkBlock 76 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked077 : checkBlock 77 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked078 : checkBlock 78 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked079 : checkBlock 79 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked080 : checkBlock 80 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked081 : checkBlock 81 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked082 : checkBlock 82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked083 : checkBlock 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk01 (block : ℕ) (lower : 60 ≤ block) (upper : block < 84) :
    checkBlock block = true := by
  interval_cases block
  · exact checked060
  · exact checked061
  · exact checked062
  · exact checked063
  · exact checked064
  · exact checked065
  · exact checked066
  · exact checked067
  · exact checked068
  · exact checked069
  · exact checked070
  · exact checked071
  · exact checked072
  · exact checked073
  · exact checked074
  · exact checked075
  · exact checked076
  · exact checked077
  · exact checked078
  · exact checked079
  · exact checked080
  · exact checked081
  · exact checked082
  · exact checked083

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked084 : checkBlock 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked085 : checkBlock 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked086 : checkBlock 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked087 : checkBlock 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked088 : checkBlock 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked089 : checkBlock 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked090 : checkBlock 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked091 : checkBlock 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked092 : checkBlock 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked093 : checkBlock 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked094 : checkBlock 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked095 : checkBlock 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked096 : checkBlock 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked097 : checkBlock 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked098 : checkBlock 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked099 : checkBlock 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked100 : checkBlock 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked101 : checkBlock 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked102 : checkBlock 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk02 (block : ℕ) (lower : 84 ≤ block) (upper : block < 103) :
    checkBlock block = true := by
  interval_cases block
  · exact checked084
  · exact checked085
  · exact checked086
  · exact checked087
  · exact checked088
  · exact checked089
  · exact checked090
  · exact checked091
  · exact checked092
  · exact checked093
  · exact checked094
  · exact checked095
  · exact checked096
  · exact checked097
  · exact checked098
  · exact checked099
  · exact checked100
  · exact checked101
  · exact checked102

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked103 : checkBlock 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked104 : checkBlock 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked105 : checkBlock 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked106 : checkBlock 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked107 : checkBlock 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked108 : checkBlock 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked109 : checkBlock 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked110 : checkBlock 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked111 : checkBlock 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked112 : checkBlock 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked113 : checkBlock 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked114 : checkBlock 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked115 : checkBlock 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked116 : checkBlock 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked117 : checkBlock 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked118 : checkBlock 118 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk03 (block : ℕ) (lower : 103 ≤ block) (upper : block < 119) :
    checkBlock block = true := by
  interval_cases block
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked119 : checkBlock 119 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked120 : checkBlock 120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked121 : checkBlock 121 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked122 : checkBlock 122 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked123 : checkBlock 123 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked124 : checkBlock 124 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked125 : checkBlock 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked126 : checkBlock 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked127 : checkBlock 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked128 : checkBlock 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked129 : checkBlock 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked130 : checkBlock 130 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked131 : checkBlock 131 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked132 : checkBlock 132 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk04 (block : ℕ) (lower : 119 ≤ block) (upper : block < 133) :
    checkBlock block = true := by
  interval_cases block
  · exact checked119
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127
  · exact checked128
  · exact checked129
  · exact checked130
  · exact checked131
  · exact checked132

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked133 : checkBlock 133 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked134 : checkBlock 134 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked135 : checkBlock 135 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked136 : checkBlock 136 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked137 : checkBlock 137 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked138 : checkBlock 138 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked139 : checkBlock 139 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked140 : checkBlock 140 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked141 : checkBlock 141 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked142 : checkBlock 142 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked143 : checkBlock 143 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked144 : checkBlock 144 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked145 : checkBlock 145 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk05 (block : ℕ) (lower : 133 ≤ block) (upper : block < 146) :
    checkBlock block = true := by
  interval_cases block
  · exact checked133
  · exact checked134
  · exact checked135
  · exact checked136
  · exact checked137
  · exact checked138
  · exact checked139
  · exact checked140
  · exact checked141
  · exact checked142
  · exact checked143
  · exact checked144
  · exact checked145

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked146 : checkBlock 146 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked147 : checkBlock 147 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked148 : checkBlock 148 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked149 : checkBlock 149 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked150 : checkBlock 150 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked151 : checkBlock 151 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked152 : checkBlock 152 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked153 : checkBlock 153 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked154 : checkBlock 154 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked155 : checkBlock 155 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk06 (block : ℕ) (lower : 146 ≤ block) (upper : block < 156) :
    checkBlock block = true := by
  interval_cases block
  · exact checked146
  · exact checked147
  · exact checked148
  · exact checked149
  · exact checked150
  · exact checked151
  · exact checked152
  · exact checked153
  · exact checked154
  · exact checked155

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked156 : checkBlock 156 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked157 : checkBlock 157 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked158 : checkBlock 158 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked159 : checkBlock 159 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked160 : checkBlock 160 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked161 : checkBlock 161 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked162 : checkBlock 162 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked163 : checkBlock 163 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked164 : checkBlock 164 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked165 : checkBlock 165 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk07 (block : ℕ) (lower : 156 ≤ block) (upper : block < 166) :
    checkBlock block = true := by
  interval_cases block
  · exact checked156
  · exact checked157
  · exact checked158
  · exact checked159
  · exact checked160
  · exact checked161
  · exact checked162
  · exact checked163
  · exact checked164
  · exact checked165

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked166 : checkBlock 166 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked167 : checkBlock 167 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked168 : checkBlock 168 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked169 : checkBlock 169 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked170 : checkBlock 170 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked171 : checkBlock 171 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked172 : checkBlock 172 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked173 : checkBlock 173 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk08 (block : ℕ) (lower : 166 ≤ block) (upper : block < 174) :
    checkBlock block = true := by
  interval_cases block
  · exact checked166
  · exact checked167
  · exact checked168
  · exact checked169
  · exact checked170
  · exact checked171
  · exact checked172
  · exact checked173

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked174 : checkBlock 174 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked175 : checkBlock 175 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked176 : checkBlock 176 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked177 : checkBlock 177 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked178 : checkBlock 178 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked179 : checkBlock 179 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked180 : checkBlock 180 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked181 : checkBlock 181 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked182 : checkBlock 182 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk09 (block : ℕ) (lower : 174 ≤ block) (upper : block < 183) :
    checkBlock block = true := by
  interval_cases block
  · exact checked174
  · exact checked175
  · exact checked176
  · exact checked177
  · exact checked178
  · exact checked179
  · exact checked180
  · exact checked181
  · exact checked182

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked183 : checkBlock 183 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked184 : checkBlock 184 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked185 : checkBlock 185 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked186 : checkBlock 186 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked187 : checkBlock 187 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked188 : checkBlock 188 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked189 : checkBlock 189 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked190 : checkBlock 190 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked191 : checkBlock 191 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 (block : ℕ) (lower : 183 ≤ block) (upper : block < 192) :
    checkBlock block = true := by
  interval_cases block
  · exact checked183
  · exact checked184
  · exact checked185
  · exact checked186
  · exact checked187
  · exact checked188
  · exact checked189
  · exact checked190
  · exact checked191

end A065075CheckedCoverage

namespace A065075CheckedCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked192 : checkBlock 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked193 : checkBlock 193 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked194 : checkBlock 194 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked195 : checkBlock 195 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked196 : checkBlock 196 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked197 : checkBlock 197 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked198 : checkBlock 198 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked199 : checkBlock 199 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked200 : checkBlock 200 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 (block : ℕ) (lower : 192 ≤ block) (upper : block < 201) :
    checkBlock block = true := by
  interval_cases block
  · exact checked192
  · exact checked193
  · exact checked194
  · exact checked195
  · exact checked196
  · exact checked197
  · exact checked198
  · exact checked199
  · exact checked200

end A065075CheckedCoverage

namespace A065075CheckedCoverage

theorem allBlocks (block : ℕ) (upper : block < 201) : checkBlock block = true := by
  by_cases bound00 : block < 60
  · exact chunk00 block (by omega) bound00
  by_cases bound01 : block < 84
  · exact chunk01 block (by omega) bound01
  by_cases bound02 : block < 103
  · exact chunk02 block (by omega) bound02
  by_cases bound03 : block < 119
  · exact chunk03 block (by omega) bound03
  by_cases bound04 : block < 133
  · exact chunk04 block (by omega) bound04
  by_cases bound05 : block < 146
  · exact chunk05 block (by omega) bound05
  by_cases bound06 : block < 156
  · exact chunk06 block (by omega) bound06
  by_cases bound07 : block < 166
  · exact chunk07 block (by omega) bound07
  by_cases bound08 : block < 174
  · exact chunk08 block (by omega) bound08
  by_cases bound09 : block < 183
  · exact chunk09 block (by omega) bound09
  by_cases bound10 : block < 192
  · exact chunk10 block (by omega) bound10
  exact chunk11 block (by omega) upper

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (checked : ∀ b : ℕ, b < 201 → checkBlock b = true) :
    OMA.R_oeis_a065075_R1.H1 := by
  change ∀ m : Fin 2001, 100 < m.val → m.val % 3 ≠ 0 →
    ∃ h : Fin 223, ∃ fuel : Fin 263, originalCheck m h fuel = true
  intro m lower residue
  have cap := m.isLt
  have blockBound : m.val / 10 < 201 := by omega
  have offsetBound : m.val % 10 ∈ List.range 10 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hblock : (List.range 10).all (fun offset => checkAt (blockIndex (m.val / 10) offset)) = true :=
    checked (m.val / 10) blockBound
  have coverage := List.all_eq_true.mp hblock (m.val % 10) offsetBound
  have index : blockIndex (m.val / 10) (m.val % 10) = m := by
    apply Fin.ext
    dsimp [blockIndex]
    omega
  rw [index] at coverage
  have domain : 100 < m.val ∧ m.val % 3 ≠ 0 := ⟨lower, residue⟩
  rw [checkAt, if_pos domain] at coverage
  let data := certificates[m.val - 101]?.getD (0, 0)
  let h : Fin 223 := ⟨data.1 % 223, Nat.mod_lt _ (by decide)⟩
  let fuel : Fin 263 := ⟨data.2 % 263, Nat.mod_lt _ (by decide)⟩
  exact ⟨h, fuel, coverage⟩

end A065075CheckedCoverage

theorem OMA.solution : OMA.R_oeis_a065075_R1.H1 := by
  exact A065075CheckedCoverage.finish A065075CheckedCoverage.allBlocks
