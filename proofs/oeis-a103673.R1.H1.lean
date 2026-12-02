import OMAReductions.R_oeis_a103673_R1

open OMA.S_oeis_a103673

/-- A residue of 120 after shifting by j records a contiguous seven-bit block. -/
private theorem binary_infix (m j : ℕ) (hj : m / 2 ^ j % 128 = 120) :
    (Nat.digits 2 120).IsInfix (Nat.digits 2 m) := by
  induction j generalizing m with
  | zero =>
    have h : m % 128 = 120 := by simpa using hj
    have hp : (2 : ℕ) ^ (Nat.digits 2 120).length = 128 := by decide
    have hm : m = 120 + 2 ^ (Nat.digits 2 120).length * (m / 128) := by
      rw [hp, ← h]
      exact (Nat.mod_add_div m 128).symm
    refine ⟨[], Nat.digits 2 (m / 128), ?_⟩
    simpa only [List.nil_append, Nat.digits_append_digits (by decide : 0 < 2)] using
      congrArg (Nat.digits 2) hm.symm
  | succ j ih =>
    have hm : m ≠ 0 := by
      intro hz
      simp [hz] at hj
    have ht : m / 2 / 2 ^ j % 128 = 120 := by
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hj
    obtain ⟨left, right, h⟩ := ih (m / 2) ht
    refine ⟨m % 2 :: left, right, ?_⟩
    rw [Nat.digits_eq_cons_digits_div (b := 2) (by decide) hm]
    simpa only [List.cons_append] using congrArg (List.cons (m % 2)) h

private theorem witnessed (n j : ℕ) (h : n.factorial / 2 ^ j % 128 = 120) : a n = 1 := by
  exact if_pos (binary_infix n.factorial j h)

set_option maxRecDepth 6000 in
private theorem check_66_105 (n : ℕ) (hlo : 66 ≤ n) (hhi : n ≤ 105) : a n = 1 := by
  let shifts : List ℕ :=
    [130, 80, 86, 88, 64, 162, 128, 232, 85, 68,
     90, 113, 71, 177, 189, 371, 322, 339, 107, 78,
     131, 92, 198, 169, 177, 145, 238, 241, 210, 208,
     133, 197, 101, 152, 277, 120, 150, 124, 125, 236]
  apply witnessed n (shifts.getD (n - 66) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_106_145 (n : ℕ) (hlo : 106 ≤ n) (hhi : n ≤ 145) : a n = 1 := by
  let shifts : List ℕ :=
    [306, 99, 132, 310, 148, 152, 106, 106, 407, 113,
     313, 364, 162, 135, 113, 134, 157, 249, 147, 173,
     230, 381, 388, 132, 161, 301, 244, 251, 128, 196,
     291, 139, 204, 265, 266, 392, 491, 274, 143, 337]
  apply witnessed n (shifts.getD (n - 106) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_146_185 (n : ℕ) (hlo : 146 ≤ n) (hhi : n ≤ 185) : a n = 1 := by
  let shifts : List ℕ :=
    [161, 439, 190, 305, 163, 379, 160, 607, 190, 307,
     500, 473, 150, 365, 259, 435, 238, 156, 342, 419,
     294, 159, 195, 346, 163, 221, 184, 182, 309, 216,
     308, 195, 447, 423, 173, 289, 232, 174, 191, 213]
  apply witnessed n (shifts.getD (n - 146) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_186_225 (n : ℕ) (hlo : 186 ≤ n) (hhi : n ≤ 225) : a n = 1 := by
  let shifts : List ℕ :=
    [203, 178, 208, 189, 274, 215, 454, 349, 241, 372,
     388, 441, 296, 662, 598, 509, 492, 281, 228, 794,
     343, 408, 214, 301, 225, 283, 279, 345, 210, 709,
     259, 541, 476, 335, 476, 259, 221, 332, 218, 218]
  apply witnessed n (shifts.getD (n - 186) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_226_265 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 265) : a n = 1 := by
  let shifts : List ℕ :=
    [219, 392, 463, 366, 239, 949, 459, 231, 309, 277,
     320, 354, 229, 315, 233, 233, 370, 255, 324, 254,
     300, 278, 240, 471, 487, 531, 362, 322, 546, 314,
     322, 259, 268, 290, 468, 463, 256, 419, 398, 318]
  apply witnessed n (shifts.getD (n - 226) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_266_305 (n : ℕ) (hlo : 266 ≤ n) (hhi : n ≤ 305) : a n = 1 := by
  let shifts : List ℕ :=
    [316, 400, 289, 404, 302, 340, 386, 972, 382, 304,
     270, 626, 300, 271, 350, 304, 572, 405, 288, 333,
     312, 316, 380, 343, 290, 363, 316, 293, 402, 329,
     290, 298, 299, 363, 328, 293, 374, 465, 506, 312]
  apply witnessed n (shifts.getD (n - 266) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_306_345 (n : ℕ) (hlo : 306 ≤ n) (hhi : n ≤ 345) : a n = 1 := by
  let shifts : List ℕ :=
    [375, 309, 424, 341, 348, 434, 314, 342, 325, 478,
     470, 330, 309, 501, 404, 499, 713, 316, 318, 415,
     370, 551, 322, 513, 630, 554, 452, 464, 443, 326,
     482, 357, 362, 442, 569, 623, 535, 366, 337, 362]
  apply witnessed n (shifts.getD (n - 306) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_346_385 (n : ℕ) (hlo : 346 ≤ n) (hhi : n ≤ 385) : a n = 1 := by
  let shifts : List ℕ :=
    [410, 426, 340, 443, 726, 380, 417, 735, 446, 358,
     382, 573, 687, 356, 414, 353, 518, 393, 627, 534,
     531, 357, 956, 402, 496, 372, 657, 558, 522, 396,
     494, 372, 486, 369, 377, 380, 379, 507, 407, 411]
  apply witnessed n (shifts.getD (n - 346) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_386_425 (n : ℕ) (hlo : 386 ≤ n) (hhi : n ≤ 425) : a n = 1 := by
  let shifts : List ℕ :=
    [700, 641, 481, 444, 419, 429, 463, 519, 413, 433,
     476, 521, 427, 413, 420, 437, 760, 534, 456, 397,
     632, 403, 528, 643, 473, 402, 613, 649, 418, 874,
     524, 414, 459, 438, 663, 518, 612, 553, 417, 476]
  apply witnessed n (shifts.getD (n - 386) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_426_465 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 465) : a n = 1 := by
  let shifts : List ℕ :=
    [423, 446, 512, 420, 443, 431, 730, 438, 542, 426,
     653, 428, 531, 443, 684, 474, 848, 438, 1195, 542,
     453, 492, 442, 442, 443, 632, 575, 514, 454, 553,
     860, 456, 507, 747, 667, 491, 592, 811, 494, 786]
  apply witnessed n (shifts.getD (n - 426) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_466_505 (n : ℕ) (hlo : 466 ≤ n) (hhi : n ≤ 505) : a n = 1 := by
  let shifts : List ℕ :=
    [468, 663, 460, 604, 514, 461, 477, 472, 473, 800,
     535, 490, 468, 472, 473, 473, 474, 676, 663, 529,
     894, 577, 622, 497, 525, 617, 654, 516, 484, 920,
     488, 488, 544, 675, 713, 942, 637, 553, 495, 537]
  apply witnessed n (shifts.getD (n - 466) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_506_545 (n : ℕ) (hlo : 506 ≤ n) (hhi : n ≤ 545) : a n = 1 := by
  let shifts : List ℕ :=
    [558, 1288, 574, 850, 665, 537, 546, 519, 534, 542,
     537, 947, 512, 643, 713, 529, 538, 752, 531, 522,
     548, 640, 557, 644, 588, 566, 526, 716, 582, 527,
     941, 613, 728, 564, 594, 675, 564, 558, 567, 577]
  apply witnessed n (shifts.getD (n - 506) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_546_585 (n : ℕ) (hlo : 546 ≤ n) (hhi : n ≤ 585) : a n = 1 := by
  let shifts : List ℕ :=
    [588, 803, 557, 542, 670, 696, 643, 546, 686, 984,
     556, 683, 792, 550, 643, 629, 762, 555, 680, 557,
     595, 665, 567, 594, 640, 1040, 689, 754, 620, 607,
     593, 621, 659, 785, 587, 574, 665, 835, 715, 668]
  apply witnessed n (shifts.getD (n - 546) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_586_625 (n : ℕ) (hlo : 586 ≤ n) (hhi : n ≤ 625) : a n = 1 := by
  let shifts : List ℕ :=
    [729, 763, 644, 643, 611, 1057, 586, 586, 855, 606,
     611, 646, 590, 640, 673, 604, 594, 620, 648, 671,
     687, 635, 649, 660, 648, 603, 739, 711, 728, 606,
     782, 778, 756, 693, 612, 694, 667, 778, 896, 634]
  apply witnessed n (shifts.getD (n - 586) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_626_665 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 665) : a n = 1 := by
  let shifts : List ℕ :=
    [848, 618, 754, 620, 874, 658, 655, 703, 835, 677,
     725, 633, 628, 893, 737, 666, 839, 636, 638, 660,
     647, 807, 822, 642, 911, 883, 786, 645, 669, 772,
     650, 650, 835, 661, 680, 794, 654, 694, 706, 830]
  apply witnessed n (shifts.getD (n - 626) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_666_705 (n : ℕ) (hlo : 666 ≤ n) (hhi : n ≤ 705) : a n = 1 := by
  let shifts : List ℕ :=
    [684, 707, 670, 660, 805, 661, 791, 1037, 849, 736,
     689, 1147, 762, 747, 968, 790, 779, 735, 707, 1119,
     689, 797, 681, 681, 748, 749, 823, 815, 723, 1007,
     719, 688, 960, 698, 691, 713, 887, 706, 850, 733]
  apply witnessed n (shifts.getD (n - 666) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_706_745 (n : ℕ) (hlo : 706 ≤ n) (hhi : n ≤ 745) : a n = 1 := by
  let shifts : List ℕ :=
    [993, 704, 1218, 701, 880, 806, 1202, 747, 898, 737,
     775, 754, 830, 806, 790, 935, 714, 744, 866, 775,
     744, 784, 798, 975, 779, 751, 824, 723, 934, 724,
     739, 739, 783, 747, 819, 732, 758, 887, 736, 806]
  apply witnessed n (shifts.getD (n - 706) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_746_785 (n : ℕ) (hlo : 746 ≤ n) (hhi : n ≤ 785) : a n = 1 := by
  let shifts : List ℕ :=
    [742, 906, 795, 739, 786, 785, 855, 882, 1034, 922,
     779, 838, 865, 801, 926, 820, 852, 752, 842, 855,
     814, 943, 938, 809, 893, 806, 886, 860, 797, 983,
     1153, 781, 897, 898, 1103, 1196, 785, 802, 805, 961]
  apply witnessed n (shifts.getD (n - 746) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_786_825 (n : ℕ) (hlo : 786 ≤ n) (hhi : n ≤ 825) : a n = 1 := by
  let shifts : List ℕ :=
    [894, 779, 934, 814, 1197, 1206, 789, 931, 816, 858,
     823, 1070, 828, 963, 824, 840, 1067, 795, 1046, 846,
     827, 798, 1076, 902, 802, 1200, 862, 811, 1223, 816,
     927, 839, 822, 1005, 904, 828, 971, 834, 821, 852]
  apply witnessed n (shifts.getD (n - 786) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_826_865 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 865) : a n = 1 := by
  let shifts : List ℕ :=
    [1148, 989, 1223, 947, 970, 1122, 996, 892, 933, 1045,
     838, 829, 860, 1034, 1007, 842, 902, 1361, 957, 851,
     1448, 995, 841, 841, 983, 914, 991, 1062, 845, 1287,
     876, 944, 849, 915, 1578, 905, 1059, 907, 960, 985]
  apply witnessed n (shifts.getD (n - 826) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_866_905 (n : ℕ) (hlo : 866 ≤ n) (hhi : n ≤ 905) : a n = 1 := by
  let shifts : List ℕ :=
    [1054, 1189, 860, 953, 1269, 867, 923, 1124, 865, 871,
     1095, 1056, 951, 896, 898, 915, 1056, 1023, 1172, 1007,
     909, 888, 979, 1080, 924, 1032, 939, 933, 1196, 910,
     890, 890, 891, 940, 1295, 909, 1542, 941, 918, 924]
  apply witnessed n (shifts.getD (n - 866) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_906_945 (n : ℕ) (hlo : 906 ≤ n) (hhi : n ≤ 945) : a n = 1 := by
  let shifts : List ℕ :=
    [1260, 1039, 966, 991, 1012, 1219, 1048, 1071, 1001, 906,
     1149, 991, 1059, 1011, 997, 1124, 933, 948, 1028, 978,
     1095, 943, 993, 1090, 1162, 979, 1318, 924, 1044, 1172,
     935, 928, 1007, 1078, 1069, 1321, 980, 932, 1374, 1170]
  apply witnessed n (shifts.getD (n - 906) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_946_985 (n : ℕ) (hlo : 946 ≤ n) (hhi : n ≤ 985) : a n = 1 := by
  let shifts : List ℕ :=
    [1023, 1039, 1053, 1112, 1015, 1089, 984, 992, 1324, 1049,
     1086, 966, 947, 968, 953, 953, 954, 994, 1131, 1053,
     979, 965, 1322, 1057, 1057, 1002, 1056, 1280, 1026, 1244,
     1037, 1138, 1037, 1138, 971, 1081, 1061, 972, 981, 1083]
  apply witnessed n (shifts.getD (n - 946) 0)
  interval_cases n <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem check_986_1000 (n : ℕ) (hlo : 986 ≤ n) (hhi : n ≤ 1000) : a n = 1 := by
  let shifts : List ℕ :=
    [1034, 1085, 995, 982, 979, 1249, 984, 984, 985, 1055,
     1001, 1119, 1430, 1003, 1058]
  apply witnessed n (shifts.getD (n - 986) 0)
  interval_cases n <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a103673_R1.H1 := by
  intro n hn hmax
  by_cases h : n ≤ 105
  · exact check_66_105 n (by omega) h
  by_cases h : n ≤ 145
  · exact check_106_145 n (by omega) h
  by_cases h : n ≤ 185
  · exact check_146_185 n (by omega) h
  by_cases h : n ≤ 225
  · exact check_186_225 n (by omega) h
  by_cases h : n ≤ 265
  · exact check_226_265 n (by omega) h
  by_cases h : n ≤ 305
  · exact check_266_305 n (by omega) h
  by_cases h : n ≤ 345
  · exact check_306_345 n (by omega) h
  by_cases h : n ≤ 385
  · exact check_346_385 n (by omega) h
  by_cases h : n ≤ 425
  · exact check_386_425 n (by omega) h
  by_cases h : n ≤ 465
  · exact check_426_465 n (by omega) h
  by_cases h : n ≤ 505
  · exact check_466_505 n (by omega) h
  by_cases h : n ≤ 545
  · exact check_506_545 n (by omega) h
  by_cases h : n ≤ 585
  · exact check_546_585 n (by omega) h
  by_cases h : n ≤ 625
  · exact check_586_625 n (by omega) h
  by_cases h : n ≤ 665
  · exact check_626_665 n (by omega) h
  by_cases h : n ≤ 705
  · exact check_666_705 n (by omega) h
  by_cases h : n ≤ 745
  · exact check_706_745 n (by omega) h
  by_cases h : n ≤ 785
  · exact check_746_785 n (by omega) h
  by_cases h : n ≤ 825
  · exact check_786_825 n (by omega) h
  by_cases h : n ≤ 865
  · exact check_826_865 n (by omega) h
  by_cases h : n ≤ 905
  · exact check_866_905 n (by omega) h
  by_cases h : n ≤ 945
  · exact check_906_945 n (by omega) h
  by_cases h : n ≤ 985
  · exact check_946_985 n (by omega) h
  exact check_986_1000 n (by omega) hmax
