import OMAReductions.R_oeis_a103673_R1

open OMA.S_oeis_a103673

private theorem bitWindow (n j : ℕ) (h : (n / 2^j) % 128 = 120) :
    (Nat.digits 2 120).IsInfix (Nat.digits 2 n) := by
  induction j generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    have hl : (Nat.digits 2 120).length = 7 := by decide +kernel
    have he := Nat.digits_append_digits (b:=2) (m:=n/128) (n:=120) (by decide)
    rw [hl] at he
    have hn := Nat.mod_add_div n 128
    rw [h] at hn
    change _ = Nat.digits 2 (120 + 128 * (n/128)) at he
    rw [hn] at he
    rw [← he]
    exact List.infix_append_left
  | succ j ih =>
    have hn : n ≠ 0 := by
      intro hn
      simp [hn] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    apply List.infix_cons
    apply ih
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

private def offsets_66 : Array ℕ := #[130, 80, 86, 88, 64, 162, 128, 232, 85, 68, 90, 113, 71, 177, 189, 371]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_66 : ∀ i : Fin 16,
    (((i.val + 66).factorial) / 2^(offsets_66.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_82 : Array ℕ := #[322, 339, 107, 78, 131, 92, 198, 169, 177, 145, 238, 241, 210, 208, 133, 197]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_82 : ∀ i : Fin 16,
    (((i.val + 82).factorial) / 2^(offsets_82.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_98 : Array ℕ := #[101, 152, 277, 120, 150, 124, 125, 236, 306, 99, 132, 310, 148, 152, 106, 106]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_98 : ∀ i : Fin 16,
    (((i.val + 98).factorial) / 2^(offsets_98.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_114 : Array ℕ := #[407, 113, 313, 364, 162, 135, 113, 134, 157, 249, 147, 173, 230, 381, 388, 132]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_114 : ∀ i : Fin 16,
    (((i.val + 114).factorial) / 2^(offsets_114.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_130 : Array ℕ := #[161, 301, 244, 251, 128, 196, 291, 139, 204, 265, 266, 392, 491, 274, 143, 337]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_130 : ∀ i : Fin 16,
    (((i.val + 130).factorial) / 2^(offsets_130.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_146 : Array ℕ := #[161, 439, 190, 305, 163, 379, 160, 607, 190, 307, 500, 473, 150, 365, 259, 435]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_146 : ∀ i : Fin 16,
    (((i.val + 146).factorial) / 2^(offsets_146.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_162 : Array ℕ := #[238, 156, 342, 419, 294, 159, 195, 346, 163, 221, 184, 182, 309, 216, 308, 195]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_162 : ∀ i : Fin 16,
    (((i.val + 162).factorial) / 2^(offsets_162.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_178 : Array ℕ := #[447, 423, 173, 289, 232, 174, 191, 213, 203, 178, 208, 189, 274, 215, 454, 349]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_178 : ∀ i : Fin 16,
    (((i.val + 178).factorial) / 2^(offsets_178.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_194 : Array ℕ := #[241, 372, 388, 441, 296, 662, 598, 509, 492, 281, 228, 794, 343, 408, 214, 301]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_194 : ∀ i : Fin 16,
    (((i.val + 194).factorial) / 2^(offsets_194.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_210 : Array ℕ := #[225, 283, 279, 345, 210, 709, 259, 541, 476, 335, 476, 259, 221, 332, 218, 218]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_210 : ∀ i : Fin 16,
    (((i.val + 210).factorial) / 2^(offsets_210.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_226 : Array ℕ := #[219, 392, 463, 366, 239, 949, 459, 231, 309, 277, 320, 354, 229, 315, 233, 233]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_226 : ∀ i : Fin 16,
    (((i.val + 226).factorial) / 2^(offsets_226.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_242 : Array ℕ := #[370, 255, 324, 254, 300, 278, 240, 471, 487, 531, 362, 322, 546, 314, 322, 259]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_242 : ∀ i : Fin 16,
    (((i.val + 242).factorial) / 2^(offsets_242.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_258 : Array ℕ := #[268, 290, 468, 463, 256, 419, 398, 318, 316, 400, 289, 404, 302, 340, 386, 972]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_258 : ∀ i : Fin 16,
    (((i.val + 258).factorial) / 2^(offsets_258.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_274 : Array ℕ := #[382, 304, 270, 626, 300, 271, 350, 304, 572, 405, 288, 333, 312, 316, 380, 343]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_274 : ∀ i : Fin 16,
    (((i.val + 274).factorial) / 2^(offsets_274.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_290 : Array ℕ := #[290, 363, 316, 293, 402, 329, 290, 298, 299, 363, 328, 293, 374, 465, 506, 312]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_290 : ∀ i : Fin 16,
    (((i.val + 290).factorial) / 2^(offsets_290.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_306 : Array ℕ := #[375, 309, 424, 341, 348, 434, 314, 342, 325, 478, 470, 330, 309, 501, 404, 499]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_306 : ∀ i : Fin 16,
    (((i.val + 306).factorial) / 2^(offsets_306.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_322 : Array ℕ := #[713, 316, 318, 415, 370, 551, 322, 513, 630, 554, 452, 464, 443, 326, 482, 357]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_322 : ∀ i : Fin 16,
    (((i.val + 322).factorial) / 2^(offsets_322.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_338 : Array ℕ := #[362, 442, 569, 623, 535, 366, 337, 362, 410, 426, 340, 443, 726, 380, 417, 735]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_338 : ∀ i : Fin 16,
    (((i.val + 338).factorial) / 2^(offsets_338.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_354 : Array ℕ := #[446, 358, 382, 573, 687, 356, 414, 353, 518, 393, 627, 534, 531, 357, 956, 402]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_354 : ∀ i : Fin 16,
    (((i.val + 354).factorial) / 2^(offsets_354.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_370 : Array ℕ := #[496, 372, 657, 558, 522, 396, 494, 372, 486, 369, 377, 380, 379, 507, 407, 411]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_370 : ∀ i : Fin 16,
    (((i.val + 370).factorial) / 2^(offsets_370.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_386 : Array ℕ := #[700, 641, 481, 444, 419, 429, 463, 519, 413, 433, 476, 521, 427, 413, 420, 437]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_386 : ∀ i : Fin 16,
    (((i.val + 386).factorial) / 2^(offsets_386.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_402 : Array ℕ := #[760, 534, 456, 397, 632, 403, 528, 643, 473, 402, 613, 649, 418, 874, 524, 414]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_402 : ∀ i : Fin 16,
    (((i.val + 402).factorial) / 2^(offsets_402.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_418 : Array ℕ := #[459, 438, 663, 518, 612, 553, 417, 476, 423, 446, 512, 420, 443, 431, 730, 438]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_418 : ∀ i : Fin 16,
    (((i.val + 418).factorial) / 2^(offsets_418.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_434 : Array ℕ := #[542, 426, 653, 428, 531, 443, 684, 474, 848, 438, 1195, 542, 453, 492, 442, 442]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_434 : ∀ i : Fin 16,
    (((i.val + 434).factorial) / 2^(offsets_434.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_450 : Array ℕ := #[443, 632, 575, 514, 454, 553, 860, 456, 507, 747, 667, 491, 592, 811, 494, 786]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_450 : ∀ i : Fin 16,
    (((i.val + 450).factorial) / 2^(offsets_450.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_466 : Array ℕ := #[468, 663, 460, 604, 514, 461, 477, 472, 473, 800, 535, 490, 468, 472, 473, 473]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_466 : ∀ i : Fin 16,
    (((i.val + 466).factorial) / 2^(offsets_466.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_482 : Array ℕ := #[474, 676, 663, 529, 894, 577, 622, 497, 525, 617, 654, 516, 484, 920, 488, 488]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_482 : ∀ i : Fin 16,
    (((i.val + 482).factorial) / 2^(offsets_482.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_498 : Array ℕ := #[544, 675, 713, 942, 637, 553, 495, 537, 558, 1288, 574, 850, 665, 537, 546, 519]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_498 : ∀ i : Fin 16,
    (((i.val + 498).factorial) / 2^(offsets_498.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_514 : Array ℕ := #[534, 542, 537, 947, 512, 643, 713, 529, 538, 752, 531, 522, 548, 640, 557, 644]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_514 : ∀ i : Fin 16,
    (((i.val + 514).factorial) / 2^(offsets_514.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_530 : Array ℕ := #[588, 566, 526, 716, 582, 527, 941, 613, 728, 564, 594, 675, 564, 558, 567, 577]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_530 : ∀ i : Fin 16,
    (((i.val + 530).factorial) / 2^(offsets_530.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_546 : Array ℕ := #[588, 803, 557, 542, 670, 696, 643, 546, 686, 984, 556, 683, 792, 550, 643, 629]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_546 : ∀ i : Fin 16,
    (((i.val + 546).factorial) / 2^(offsets_546.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_562 : Array ℕ := #[762, 555, 680, 557, 595, 665, 567, 594, 640, 1040, 689, 754, 620, 607, 593, 621]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_562 : ∀ i : Fin 16,
    (((i.val + 562).factorial) / 2^(offsets_562.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_578 : Array ℕ := #[659, 785, 587, 574, 665, 835, 715, 668, 729, 763, 644, 643, 611, 1057, 586, 586]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_578 : ∀ i : Fin 16,
    (((i.val + 578).factorial) / 2^(offsets_578.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_594 : Array ℕ := #[855, 606, 611, 646, 590, 640, 673, 604, 594, 620, 648, 671, 687, 635, 649, 660]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_594 : ∀ i : Fin 16,
    (((i.val + 594).factorial) / 2^(offsets_594.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_610 : Array ℕ := #[648, 603, 739, 711, 728, 606, 782, 778, 756, 693, 612, 694, 667, 778, 896, 634]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_610 : ∀ i : Fin 16,
    (((i.val + 610).factorial) / 2^(offsets_610.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_626 : Array ℕ := #[848, 618, 754, 620, 874, 658, 655, 703, 835, 677, 725, 633, 628, 893, 737, 666]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_626 : ∀ i : Fin 16,
    (((i.val + 626).factorial) / 2^(offsets_626.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_642 : Array ℕ := #[839, 636, 638, 660, 647, 807, 822, 642, 911, 883, 786, 645, 669, 772, 650, 650]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_642 : ∀ i : Fin 16,
    (((i.val + 642).factorial) / 2^(offsets_642.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_658 : Array ℕ := #[835, 661, 680, 794, 654, 694, 706, 830, 684, 707, 670, 660, 805, 661, 791, 1037]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_658 : ∀ i : Fin 16,
    (((i.val + 658).factorial) / 2^(offsets_658.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_674 : Array ℕ := #[849, 736, 689, 1147, 762, 747, 968, 790, 779, 735, 707, 1119, 689, 797, 681, 681]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_674 : ∀ i : Fin 16,
    (((i.val + 674).factorial) / 2^(offsets_674.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_690 : Array ℕ := #[748, 749, 823, 815, 723, 1007, 719, 688, 960, 698, 691, 713, 887, 706, 850, 733]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_690 : ∀ i : Fin 16,
    (((i.val + 690).factorial) / 2^(offsets_690.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_706 : Array ℕ := #[993, 704, 1218, 701, 880, 806, 1202, 747, 898, 737, 775, 754, 830, 806, 790, 935]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_706 : ∀ i : Fin 16,
    (((i.val + 706).factorial) / 2^(offsets_706.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_722 : Array ℕ := #[714, 744, 866, 775, 744, 784, 798, 975, 779, 751, 824, 723, 934, 724, 739, 739]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_722 : ∀ i : Fin 16,
    (((i.val + 722).factorial) / 2^(offsets_722.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_738 : Array ℕ := #[783, 747, 819, 732, 758, 887, 736, 806, 742, 906, 795, 739, 786, 785, 855, 882]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_738 : ∀ i : Fin 16,
    (((i.val + 738).factorial) / 2^(offsets_738.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_754 : Array ℕ := #[1034, 922, 779, 838, 865, 801, 926, 820, 852, 752, 842, 855, 814, 943, 938, 809]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_754 : ∀ i : Fin 16,
    (((i.val + 754).factorial) / 2^(offsets_754.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_770 : Array ℕ := #[893, 806, 886, 860, 797, 983, 1153, 781, 897, 898, 1103, 1196, 785, 802, 805, 961]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_770 : ∀ i : Fin 16,
    (((i.val + 770).factorial) / 2^(offsets_770.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_786 : Array ℕ := #[894, 779, 934, 814, 1197, 1206, 789, 931, 816, 858, 823, 1070, 828, 963, 824, 840]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_786 : ∀ i : Fin 16,
    (((i.val + 786).factorial) / 2^(offsets_786.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_802 : Array ℕ := #[1067, 795, 1046, 846, 827, 798, 1076, 902, 802, 1200, 862, 811, 1223, 816, 927, 839]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_802 : ∀ i : Fin 16,
    (((i.val + 802).factorial) / 2^(offsets_802.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_818 : Array ℕ := #[822, 1005, 904, 828, 971, 834, 821, 852, 1148, 989, 1223, 947, 970, 1122, 996, 892]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_818 : ∀ i : Fin 16,
    (((i.val + 818).factorial) / 2^(offsets_818.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_834 : Array ℕ := #[933, 1045, 838, 829, 860, 1034, 1007, 842, 902, 1361, 957, 851, 1448, 995, 841, 841]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_834 : ∀ i : Fin 16,
    (((i.val + 834).factorial) / 2^(offsets_834.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_850 : Array ℕ := #[983, 914, 991, 1062, 845, 1287, 876, 944, 849, 915, 1578, 905, 1059, 907, 960, 985]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_850 : ∀ i : Fin 16,
    (((i.val + 850).factorial) / 2^(offsets_850.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_866 : Array ℕ := #[1054, 1189, 860, 953, 1269, 867, 923, 1124, 865, 871, 1095, 1056, 951, 896, 898, 915]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_866 : ∀ i : Fin 16,
    (((i.val + 866).factorial) / 2^(offsets_866.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_882 : Array ℕ := #[1056, 1023, 1172, 1007, 909, 888, 979, 1080, 924, 1032, 939, 933, 1196, 910, 890, 890]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_882 : ∀ i : Fin 16,
    (((i.val + 882).factorial) / 2^(offsets_882.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_898 : Array ℕ := #[891, 940, 1295, 909, 1542, 941, 918, 924, 1260, 1039, 966, 991, 1012, 1219, 1048, 1071]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_898 : ∀ i : Fin 16,
    (((i.val + 898).factorial) / 2^(offsets_898.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_914 : Array ℕ := #[1001, 906, 1149, 991, 1059, 1011, 997, 1124, 933, 948, 1028, 978, 1095, 943, 993, 1090]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_914 : ∀ i : Fin 16,
    (((i.val + 914).factorial) / 2^(offsets_914.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_930 : Array ℕ := #[1162, 979, 1318, 924, 1044, 1172, 935, 928, 1007, 1078, 1069, 1321, 980, 932, 1374, 1170]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_930 : ∀ i : Fin 16,
    (((i.val + 930).factorial) / 2^(offsets_930.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_946 : Array ℕ := #[1023, 1039, 1053, 1112, 1015, 1089, 984, 992, 1324, 1049, 1086, 966, 947, 968, 953, 953]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_946 : ∀ i : Fin 16,
    (((i.val + 946).factorial) / 2^(offsets_946.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_962 : Array ℕ := #[954, 994, 1131, 1053, 979, 965, 1322, 1057, 1057, 1002, 1056, 1280, 1026, 1244, 1037, 1138]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_962 : ∀ i : Fin 16,
    (((i.val + 962).factorial) / 2^(offsets_962.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_978 : Array ℕ := #[1037, 1138, 971, 1081, 1061, 972, 981, 1083, 1034, 1085, 995, 982, 979, 1249, 984, 984]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_978 : ∀ i : Fin 16,
    (((i.val + 978).factorial) / 2^(offsets_978.getD i.val 0)) % 128 = 120 := by
  decide +kernel
private def offsets_994 : Array ℕ := #[985, 1055, 1001, 1119, 1430, 1003, 1058]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_994 : ∀ i : Fin 7,
    (((i.val + 994).factorial) / 2^(offsets_994.getD i.val 0)) % 128 = 120 := by
  decide +kernel

private theorem certified (n : ℕ) (hlo : 66 ≤ n) (hhi : n < 1001) :
    ∃ j : ℕ, (n.factorial / 2^j) % 128 = 120 := by
  by_cases hh530 : n < 530
  ·
    by_cases hh290 : n < 290
    ·
      by_cases hh178 : n < 178
      ·
        by_cases hh114 : n < 114
        ·
          by_cases hh82 : n < 82
          ·
            let i : Fin 16 := ⟨n - 66, by omega⟩
            have e : i.val + 66 = n := by dsimp [i]; omega
            exact ⟨offsets_66.getD i.val 0, by simpa only [e] using check_66 i⟩
          ·
            by_cases hh98 : n < 98
            ·
              let i : Fin 16 := ⟨n - 82, by omega⟩
              have e : i.val + 82 = n := by dsimp [i]; omega
              exact ⟨offsets_82.getD i.val 0, by simpa only [e] using check_82 i⟩
            ·
              let i : Fin 16 := ⟨n - 98, by omega⟩
              have e : i.val + 98 = n := by dsimp [i]; omega
              exact ⟨offsets_98.getD i.val 0, by simpa only [e] using check_98 i⟩
        ·
          by_cases hh146 : n < 146
          ·
            by_cases hh130 : n < 130
            ·
              let i : Fin 16 := ⟨n - 114, by omega⟩
              have e : i.val + 114 = n := by dsimp [i]; omega
              exact ⟨offsets_114.getD i.val 0, by simpa only [e] using check_114 i⟩
            ·
              let i : Fin 16 := ⟨n - 130, by omega⟩
              have e : i.val + 130 = n := by dsimp [i]; omega
              exact ⟨offsets_130.getD i.val 0, by simpa only [e] using check_130 i⟩
          ·
            by_cases hh162 : n < 162
            ·
              let i : Fin 16 := ⟨n - 146, by omega⟩
              have e : i.val + 146 = n := by dsimp [i]; omega
              exact ⟨offsets_146.getD i.val 0, by simpa only [e] using check_146 i⟩
            ·
              let i : Fin 16 := ⟨n - 162, by omega⟩
              have e : i.val + 162 = n := by dsimp [i]; omega
              exact ⟨offsets_162.getD i.val 0, by simpa only [e] using check_162 i⟩
      ·
        by_cases hh226 : n < 226
        ·
          by_cases hh194 : n < 194
          ·
            let i : Fin 16 := ⟨n - 178, by omega⟩
            have e : i.val + 178 = n := by dsimp [i]; omega
            exact ⟨offsets_178.getD i.val 0, by simpa only [e] using check_178 i⟩
          ·
            by_cases hh210 : n < 210
            ·
              let i : Fin 16 := ⟨n - 194, by omega⟩
              have e : i.val + 194 = n := by dsimp [i]; omega
              exact ⟨offsets_194.getD i.val 0, by simpa only [e] using check_194 i⟩
            ·
              let i : Fin 16 := ⟨n - 210, by omega⟩
              have e : i.val + 210 = n := by dsimp [i]; omega
              exact ⟨offsets_210.getD i.val 0, by simpa only [e] using check_210 i⟩
        ·
          by_cases hh258 : n < 258
          ·
            by_cases hh242 : n < 242
            ·
              let i : Fin 16 := ⟨n - 226, by omega⟩
              have e : i.val + 226 = n := by dsimp [i]; omega
              exact ⟨offsets_226.getD i.val 0, by simpa only [e] using check_226 i⟩
            ·
              let i : Fin 16 := ⟨n - 242, by omega⟩
              have e : i.val + 242 = n := by dsimp [i]; omega
              exact ⟨offsets_242.getD i.val 0, by simpa only [e] using check_242 i⟩
          ·
            by_cases hh274 : n < 274
            ·
              let i : Fin 16 := ⟨n - 258, by omega⟩
              have e : i.val + 258 = n := by dsimp [i]; omega
              exact ⟨offsets_258.getD i.val 0, by simpa only [e] using check_258 i⟩
            ·
              let i : Fin 16 := ⟨n - 274, by omega⟩
              have e : i.val + 274 = n := by dsimp [i]; omega
              exact ⟨offsets_274.getD i.val 0, by simpa only [e] using check_274 i⟩
    ·
      by_cases hh402 : n < 402
      ·
        by_cases hh338 : n < 338
        ·
          by_cases hh306 : n < 306
          ·
            let i : Fin 16 := ⟨n - 290, by omega⟩
            have e : i.val + 290 = n := by dsimp [i]; omega
            exact ⟨offsets_290.getD i.val 0, by simpa only [e] using check_290 i⟩
          ·
            by_cases hh322 : n < 322
            ·
              let i : Fin 16 := ⟨n - 306, by omega⟩
              have e : i.val + 306 = n := by dsimp [i]; omega
              exact ⟨offsets_306.getD i.val 0, by simpa only [e] using check_306 i⟩
            ·
              let i : Fin 16 := ⟨n - 322, by omega⟩
              have e : i.val + 322 = n := by dsimp [i]; omega
              exact ⟨offsets_322.getD i.val 0, by simpa only [e] using check_322 i⟩
        ·
          by_cases hh370 : n < 370
          ·
            by_cases hh354 : n < 354
            ·
              let i : Fin 16 := ⟨n - 338, by omega⟩
              have e : i.val + 338 = n := by dsimp [i]; omega
              exact ⟨offsets_338.getD i.val 0, by simpa only [e] using check_338 i⟩
            ·
              let i : Fin 16 := ⟨n - 354, by omega⟩
              have e : i.val + 354 = n := by dsimp [i]; omega
              exact ⟨offsets_354.getD i.val 0, by simpa only [e] using check_354 i⟩
          ·
            by_cases hh386 : n < 386
            ·
              let i : Fin 16 := ⟨n - 370, by omega⟩
              have e : i.val + 370 = n := by dsimp [i]; omega
              exact ⟨offsets_370.getD i.val 0, by simpa only [e] using check_370 i⟩
            ·
              let i : Fin 16 := ⟨n - 386, by omega⟩
              have e : i.val + 386 = n := by dsimp [i]; omega
              exact ⟨offsets_386.getD i.val 0, by simpa only [e] using check_386 i⟩
      ·
        by_cases hh466 : n < 466
        ·
          by_cases hh434 : n < 434
          ·
            by_cases hh418 : n < 418
            ·
              let i : Fin 16 := ⟨n - 402, by omega⟩
              have e : i.val + 402 = n := by dsimp [i]; omega
              exact ⟨offsets_402.getD i.val 0, by simpa only [e] using check_402 i⟩
            ·
              let i : Fin 16 := ⟨n - 418, by omega⟩
              have e : i.val + 418 = n := by dsimp [i]; omega
              exact ⟨offsets_418.getD i.val 0, by simpa only [e] using check_418 i⟩
          ·
            by_cases hh450 : n < 450
            ·
              let i : Fin 16 := ⟨n - 434, by omega⟩
              have e : i.val + 434 = n := by dsimp [i]; omega
              exact ⟨offsets_434.getD i.val 0, by simpa only [e] using check_434 i⟩
            ·
              let i : Fin 16 := ⟨n - 450, by omega⟩
              have e : i.val + 450 = n := by dsimp [i]; omega
              exact ⟨offsets_450.getD i.val 0, by simpa only [e] using check_450 i⟩
        ·
          by_cases hh498 : n < 498
          ·
            by_cases hh482 : n < 482
            ·
              let i : Fin 16 := ⟨n - 466, by omega⟩
              have e : i.val + 466 = n := by dsimp [i]; omega
              exact ⟨offsets_466.getD i.val 0, by simpa only [e] using check_466 i⟩
            ·
              let i : Fin 16 := ⟨n - 482, by omega⟩
              have e : i.val + 482 = n := by dsimp [i]; omega
              exact ⟨offsets_482.getD i.val 0, by simpa only [e] using check_482 i⟩
          ·
            by_cases hh514 : n < 514
            ·
              let i : Fin 16 := ⟨n - 498, by omega⟩
              have e : i.val + 498 = n := by dsimp [i]; omega
              exact ⟨offsets_498.getD i.val 0, by simpa only [e] using check_498 i⟩
            ·
              let i : Fin 16 := ⟨n - 514, by omega⟩
              have e : i.val + 514 = n := by dsimp [i]; omega
              exact ⟨offsets_514.getD i.val 0, by simpa only [e] using check_514 i⟩
  ·
    by_cases hh770 : n < 770
    ·
      by_cases hh642 : n < 642
      ·
        by_cases hh578 : n < 578
        ·
          by_cases hh546 : n < 546
          ·
            let i : Fin 16 := ⟨n - 530, by omega⟩
            have e : i.val + 530 = n := by dsimp [i]; omega
            exact ⟨offsets_530.getD i.val 0, by simpa only [e] using check_530 i⟩
          ·
            by_cases hh562 : n < 562
            ·
              let i : Fin 16 := ⟨n - 546, by omega⟩
              have e : i.val + 546 = n := by dsimp [i]; omega
              exact ⟨offsets_546.getD i.val 0, by simpa only [e] using check_546 i⟩
            ·
              let i : Fin 16 := ⟨n - 562, by omega⟩
              have e : i.val + 562 = n := by dsimp [i]; omega
              exact ⟨offsets_562.getD i.val 0, by simpa only [e] using check_562 i⟩
        ·
          by_cases hh610 : n < 610
          ·
            by_cases hh594 : n < 594
            ·
              let i : Fin 16 := ⟨n - 578, by omega⟩
              have e : i.val + 578 = n := by dsimp [i]; omega
              exact ⟨offsets_578.getD i.val 0, by simpa only [e] using check_578 i⟩
            ·
              let i : Fin 16 := ⟨n - 594, by omega⟩
              have e : i.val + 594 = n := by dsimp [i]; omega
              exact ⟨offsets_594.getD i.val 0, by simpa only [e] using check_594 i⟩
          ·
            by_cases hh626 : n < 626
            ·
              let i : Fin 16 := ⟨n - 610, by omega⟩
              have e : i.val + 610 = n := by dsimp [i]; omega
              exact ⟨offsets_610.getD i.val 0, by simpa only [e] using check_610 i⟩
            ·
              let i : Fin 16 := ⟨n - 626, by omega⟩
              have e : i.val + 626 = n := by dsimp [i]; omega
              exact ⟨offsets_626.getD i.val 0, by simpa only [e] using check_626 i⟩
      ·
        by_cases hh706 : n < 706
        ·
          by_cases hh674 : n < 674
          ·
            by_cases hh658 : n < 658
            ·
              let i : Fin 16 := ⟨n - 642, by omega⟩
              have e : i.val + 642 = n := by dsimp [i]; omega
              exact ⟨offsets_642.getD i.val 0, by simpa only [e] using check_642 i⟩
            ·
              let i : Fin 16 := ⟨n - 658, by omega⟩
              have e : i.val + 658 = n := by dsimp [i]; omega
              exact ⟨offsets_658.getD i.val 0, by simpa only [e] using check_658 i⟩
          ·
            by_cases hh690 : n < 690
            ·
              let i : Fin 16 := ⟨n - 674, by omega⟩
              have e : i.val + 674 = n := by dsimp [i]; omega
              exact ⟨offsets_674.getD i.val 0, by simpa only [e] using check_674 i⟩
            ·
              let i : Fin 16 := ⟨n - 690, by omega⟩
              have e : i.val + 690 = n := by dsimp [i]; omega
              exact ⟨offsets_690.getD i.val 0, by simpa only [e] using check_690 i⟩
        ·
          by_cases hh738 : n < 738
          ·
            by_cases hh722 : n < 722
            ·
              let i : Fin 16 := ⟨n - 706, by omega⟩
              have e : i.val + 706 = n := by dsimp [i]; omega
              exact ⟨offsets_706.getD i.val 0, by simpa only [e] using check_706 i⟩
            ·
              let i : Fin 16 := ⟨n - 722, by omega⟩
              have e : i.val + 722 = n := by dsimp [i]; omega
              exact ⟨offsets_722.getD i.val 0, by simpa only [e] using check_722 i⟩
          ·
            by_cases hh754 : n < 754
            ·
              let i : Fin 16 := ⟨n - 738, by omega⟩
              have e : i.val + 738 = n := by dsimp [i]; omega
              exact ⟨offsets_738.getD i.val 0, by simpa only [e] using check_738 i⟩
            ·
              let i : Fin 16 := ⟨n - 754, by omega⟩
              have e : i.val + 754 = n := by dsimp [i]; omega
              exact ⟨offsets_754.getD i.val 0, by simpa only [e] using check_754 i⟩
    ·
      by_cases hh882 : n < 882
      ·
        by_cases hh818 : n < 818
        ·
          by_cases hh786 : n < 786
          ·
            let i : Fin 16 := ⟨n - 770, by omega⟩
            have e : i.val + 770 = n := by dsimp [i]; omega
            exact ⟨offsets_770.getD i.val 0, by simpa only [e] using check_770 i⟩
          ·
            by_cases hh802 : n < 802
            ·
              let i : Fin 16 := ⟨n - 786, by omega⟩
              have e : i.val + 786 = n := by dsimp [i]; omega
              exact ⟨offsets_786.getD i.val 0, by simpa only [e] using check_786 i⟩
            ·
              let i : Fin 16 := ⟨n - 802, by omega⟩
              have e : i.val + 802 = n := by dsimp [i]; omega
              exact ⟨offsets_802.getD i.val 0, by simpa only [e] using check_802 i⟩
        ·
          by_cases hh850 : n < 850
          ·
            by_cases hh834 : n < 834
            ·
              let i : Fin 16 := ⟨n - 818, by omega⟩
              have e : i.val + 818 = n := by dsimp [i]; omega
              exact ⟨offsets_818.getD i.val 0, by simpa only [e] using check_818 i⟩
            ·
              let i : Fin 16 := ⟨n - 834, by omega⟩
              have e : i.val + 834 = n := by dsimp [i]; omega
              exact ⟨offsets_834.getD i.val 0, by simpa only [e] using check_834 i⟩
          ·
            by_cases hh866 : n < 866
            ·
              let i : Fin 16 := ⟨n - 850, by omega⟩
              have e : i.val + 850 = n := by dsimp [i]; omega
              exact ⟨offsets_850.getD i.val 0, by simpa only [e] using check_850 i⟩
            ·
              let i : Fin 16 := ⟨n - 866, by omega⟩
              have e : i.val + 866 = n := by dsimp [i]; omega
              exact ⟨offsets_866.getD i.val 0, by simpa only [e] using check_866 i⟩
      ·
        by_cases hh946 : n < 946
        ·
          by_cases hh914 : n < 914
          ·
            by_cases hh898 : n < 898
            ·
              let i : Fin 16 := ⟨n - 882, by omega⟩
              have e : i.val + 882 = n := by dsimp [i]; omega
              exact ⟨offsets_882.getD i.val 0, by simpa only [e] using check_882 i⟩
            ·
              let i : Fin 16 := ⟨n - 898, by omega⟩
              have e : i.val + 898 = n := by dsimp [i]; omega
              exact ⟨offsets_898.getD i.val 0, by simpa only [e] using check_898 i⟩
          ·
            by_cases hh930 : n < 930
            ·
              let i : Fin 16 := ⟨n - 914, by omega⟩
              have e : i.val + 914 = n := by dsimp [i]; omega
              exact ⟨offsets_914.getD i.val 0, by simpa only [e] using check_914 i⟩
            ·
              let i : Fin 16 := ⟨n - 930, by omega⟩
              have e : i.val + 930 = n := by dsimp [i]; omega
              exact ⟨offsets_930.getD i.val 0, by simpa only [e] using check_930 i⟩
        ·
          by_cases hh978 : n < 978
          ·
            by_cases hh962 : n < 962
            ·
              let i : Fin 16 := ⟨n - 946, by omega⟩
              have e : i.val + 946 = n := by dsimp [i]; omega
              exact ⟨offsets_946.getD i.val 0, by simpa only [e] using check_946 i⟩
            ·
              let i : Fin 16 := ⟨n - 962, by omega⟩
              have e : i.val + 962 = n := by dsimp [i]; omega
              exact ⟨offsets_962.getD i.val 0, by simpa only [e] using check_962 i⟩
          ·
            by_cases hh994 : n < 994
            ·
              let i : Fin 16 := ⟨n - 978, by omega⟩
              have e : i.val + 978 = n := by dsimp [i]; omega
              exact ⟨offsets_978.getD i.val 0, by simpa only [e] using check_978 i⟩
            ·
              let i : Fin 7 := ⟨n - 994, by omega⟩
              have e : i.val + 994 = n := by dsimp [i]; omega
              exact ⟨offsets_994.getD i.val 0, by simpa only [e] using check_994 i⟩

theorem OMA.solution : OMA.R_oeis_a103673_R1.H1 := by
  intro n hn hmax
  obtain ⟨j, hj⟩ := certified n (by omega) (by omega)
  exact if_pos (bitWindow n.factorial j hj)

