import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

namespace OMAFivePow
private lemma dvd_of_zmod_neg_one (p t k : ℕ) (h : (5 : ZMod p) ^ t = -1) :
    p ∣ 1 + 5 ^ (t * (2 * k + 1)) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [pow_mul, h, Odd.neg_one_pow ⟨k, rfl⟩]
  ring

private lemma pow5_5120 : (5 : ZMod 40961) ^ 5120 = -1 := by
  have h0 : (5 : ZMod 40961) ^ 1 = (5 : ZMod 40961) := by decide
  have h1 : (5 : ZMod 40961) ^ 2 = (25 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 2 = ((5 : ZMod 40961) ^ 1) ^ 2 := by rw [← pow_mul]
      _ = (5 : ZMod 40961) ^ 2 := by rw [h0]
      _ = (25 : ZMod 40961) := by decide
  have h2 : (5 : ZMod 40961) ^ 5 = (3125 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 5 = ((5 : ZMod 40961) ^ 2) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (25 : ZMod 40961) ^ 2 * 5 := by rw [h1]
      _ = (3125 : ZMod 40961) := by decide
  have h3 : (5 : ZMod 40961) ^ 10 = (16907 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 10 = ((5 : ZMod 40961) ^ 5) ^ 2 := by rw [← pow_mul]
      _ = (3125 : ZMod 40961) ^ 2 := by rw [h2]
      _ = (16907 : ZMod 40961) := by decide
  have h4 : (5 : ZMod 40961) ^ 20 = (20791 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 20 = ((5 : ZMod 40961) ^ 10) ^ 2 := by rw [← pow_mul]
      _ = (16907 : ZMod 40961) ^ 2 := by rw [h3]
      _ = (20791 : ZMod 40961) := by decide
  have h5 : (5 : ZMod 40961) ^ 40 = (4248 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 40 = ((5 : ZMod 40961) ^ 20) ^ 2 := by rw [← pow_mul]
      _ = (20791 : ZMod 40961) ^ 2 := by rw [h4]
      _ = (4248 : ZMod 40961) := by decide
  have h6 : (5 : ZMod 40961) ^ 80 = (22664 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 80 = ((5 : ZMod 40961) ^ 40) ^ 2 := by rw [← pow_mul]
      _ = (4248 : ZMod 40961) ^ 2 := by rw [h5]
      _ = (22664 : ZMod 40961) := by decide
  have h7 : (5 : ZMod 40961) ^ 160 = (5956 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 160 = ((5 : ZMod 40961) ^ 80) ^ 2 := by rw [← pow_mul]
      _ = (22664 : ZMod 40961) ^ 2 := by rw [h6]
      _ = (5956 : ZMod 40961) := by decide
  have h8 : (5 : ZMod 40961) ^ 320 = (1710 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 320 = ((5 : ZMod 40961) ^ 160) ^ 2 := by rw [← pow_mul]
      _ = (5956 : ZMod 40961) ^ 2 := by rw [h7]
      _ = (1710 : ZMod 40961) := by decide
  have h9 : (5 : ZMod 40961) ^ 640 = (15869 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 640 = ((5 : ZMod 40961) ^ 320) ^ 2 := by rw [← pow_mul]
      _ = (1710 : ZMod 40961) ^ 2 := by rw [h8]
      _ = (15869 : ZMod 40961) := by decide
  have h10 : (5 : ZMod 40961) ^ 1280 = (37894 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 1280 = ((5 : ZMod 40961) ^ 640) ^ 2 := by rw [← pow_mul]
      _ = (15869 : ZMod 40961) ^ 2 := by rw [h9]
      _ = (37894 : ZMod 40961) := by decide
  have h11 : (5 : ZMod 40961) ^ 2560 = (26420 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 2560 = ((5 : ZMod 40961) ^ 1280) ^ 2 := by rw [← pow_mul]
      _ = (37894 : ZMod 40961) ^ 2 := by rw [h10]
      _ = (26420 : ZMod 40961) := by decide
  have h12 : (5 : ZMod 40961) ^ 5120 = (40960 : ZMod 40961) := by
    calc (5 : ZMod 40961) ^ 5120 = ((5 : ZMod 40961) ^ 2560) ^ 2 := by rw [← pow_mul]
      _ = (26420 : ZMod 40961) ^ 2 := by rw [h11]
      _ = (40960 : ZMod 40961) := by decide
  rw [h12]; decide
private lemma pow5_7168 : (5 : ZMod 114689) ^ 7168 = -1 := by
  have h0 : (5 : ZMod 114689) ^ 1 = (5 : ZMod 114689) := by decide
  have h1 : (5 : ZMod 114689) ^ 3 = (125 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 3 = ((5 : ZMod 114689) ^ 1) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (5 : ZMod 114689) ^ 2 * 5 := by rw [h0]
      _ = (125 : ZMod 114689) := by decide
  have h2 : (5 : ZMod 114689) ^ 7 = (78125 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 7 = ((5 : ZMod 114689) ^ 3) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (125 : ZMod 114689) ^ 2 * 5 := by rw [h1]
      _ = (78125 : ZMod 114689) := by decide
  have h3 : (5 : ZMod 114689) ^ 14 = (111112 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 14 = ((5 : ZMod 114689) ^ 7) ^ 2 := by rw [← pow_mul]
      _ = (78125 : ZMod 114689) ^ 2 := by rw [h2]
      _ = (111112 : ZMod 114689) := by decide
  have h4 : (5 : ZMod 114689) ^ 28 = (64450 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 28 = ((5 : ZMod 114689) ^ 14) ^ 2 := by rw [← pow_mul]
      _ = (111112 : ZMod 114689) ^ 2 := by rw [h3]
      _ = (64450 : ZMod 114689) := by decide
  have h5 : (5 : ZMod 114689) ^ 56 = (110987 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 56 = ((5 : ZMod 114689) ^ 28) ^ 2 := by rw [← pow_mul]
      _ = (64450 : ZMod 114689) ^ 2 := by rw [h4]
      _ = (110987 : ZMod 114689) := by decide
  have h6 : (5 : ZMod 114689) ^ 112 = (56813 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 112 = ((5 : ZMod 114689) ^ 56) ^ 2 := by rw [← pow_mul]
      _ = (110987 : ZMod 114689) ^ 2 := by rw [h5]
      _ = (56813 : ZMod 114689) := by decide
  have h7 : (5 : ZMod 114689) ^ 224 = (24442 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 224 = ((5 : ZMod 114689) ^ 112) ^ 2 := by rw [← pow_mul]
      _ = (56813 : ZMod 114689) ^ 2 := by rw [h6]
      _ = (24442 : ZMod 114689) := by decide
  have h8 : (5 : ZMod 114689) ^ 448 = (111052 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 448 = ((5 : ZMod 114689) ^ 224) ^ 2 := by rw [← pow_mul]
      _ = (24442 : ZMod 114689) ^ 2 := by rw [h7]
      _ = (111052 : ZMod 114689) := by decide
  have h9 : (5 : ZMod 114689) ^ 896 = (38534 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 896 = ((5 : ZMod 114689) ^ 448) ^ 2 := by rw [← pow_mul]
      _ = (111052 : ZMod 114689) ^ 2 := by rw [h8]
      _ = (38534 : ZMod 114689) := by decide
  have h10 : (5 : ZMod 114689) ^ 1792 = (105362 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 1792 = ((5 : ZMod 114689) ^ 896) ^ 2 := by rw [← pow_mul]
      _ = (38534 : ZMod 114689) ^ 2 := by rw [h9]
      _ = (105362 : ZMod 114689) := by decide
  have h11 : (5 : ZMod 114689) ^ 3584 = (58667 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 3584 = ((5 : ZMod 114689) ^ 1792) ^ 2 := by rw [← pow_mul]
      _ = (105362 : ZMod 114689) ^ 2 := by rw [h10]
      _ = (58667 : ZMod 114689) := by decide
  have h12 : (5 : ZMod 114689) ^ 7168 = (114688 : ZMod 114689) := by
    calc (5 : ZMod 114689) ^ 7168 = ((5 : ZMod 114689) ^ 3584) ^ 2 := by rw [← pow_mul]
      _ = (58667 : ZMod 114689) ^ 2 := by rw [h11]
      _ = (114688 : ZMod 114689) := by decide
  rw [h12]; decide
private lemma pow5_29696 : (5 : ZMod 59393) ^ 29696 = -1 := by
  have h0 : (5 : ZMod 59393) ^ 1 = (5 : ZMod 59393) := by decide
  have h1 : (5 : ZMod 59393) ^ 3 = (125 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 3 = ((5 : ZMod 59393) ^ 1) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (5 : ZMod 59393) ^ 2 * 5 := by rw [h0]
      _ = (125 : ZMod 59393) := by decide
  have h2 : (5 : ZMod 59393) ^ 7 = (18732 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 7 = ((5 : ZMod 59393) ^ 3) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (125 : ZMod 59393) ^ 2 * 5 := by rw [h1]
      _ = (18732 : ZMod 59393) := by decide
  have h3 : (5 : ZMod 59393) ^ 14 = (53373 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 14 = ((5 : ZMod 59393) ^ 7) ^ 2 := by rw [← pow_mul]
      _ = (18732 : ZMod 59393) ^ 2 := by rw [h2]
      _ = (53373 : ZMod 59393) := by decide
  have h4 : (5 : ZMod 59393) ^ 29 = (53350 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 29 = ((5 : ZMod 59393) ^ 14) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (53373 : ZMod 59393) ^ 2 * 5 := by rw [h3]
      _ = (53350 : ZMod 59393) := by decide
  have h5 : (5 : ZMod 59393) ^ 58 = (50547 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 58 = ((5 : ZMod 59393) ^ 29) ^ 2 := by rw [← pow_mul]
      _ = (53350 : ZMod 59393) ^ 2 := by rw [h4]
      _ = (50547 : ZMod 59393) := by decide
  have h6 : (5 : ZMod 59393) ^ 116 = (31135 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 116 = ((5 : ZMod 59393) ^ 58) ^ 2 := by rw [← pow_mul]
      _ = (50547 : ZMod 59393) ^ 2 := by rw [h5]
      _ = (31135 : ZMod 59393) := by decide
  have h7 : (5 : ZMod 59393) ^ 232 = (35072 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 232 = ((5 : ZMod 59393) ^ 116) ^ 2 := by rw [← pow_mul]
      _ = (31135 : ZMod 59393) ^ 2 := by rw [h6]
      _ = (35072 : ZMod 59393) := by decide
  have h8 : (5 : ZMod 59393) ^ 464 = (16154 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 464 = ((5 : ZMod 59393) ^ 232) ^ 2 := by rw [← pow_mul]
      _ = (35072 : ZMod 59393) ^ 2 := by rw [h7]
      _ = (16154 : ZMod 59393) := by decide
  have h9 : (5 : ZMod 59393) ^ 928 = (38267 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 928 = ((5 : ZMod 59393) ^ 464) ^ 2 := by rw [← pow_mul]
      _ = (16154 : ZMod 59393) ^ 2 := by rw [h8]
      _ = (38267 : ZMod 59393) := by decide
  have h10 : (5 : ZMod 59393) ^ 1856 = (28874 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 1856 = ((5 : ZMod 59393) ^ 928) ^ 2 := by rw [← pow_mul]
      _ = (38267 : ZMod 59393) ^ 2 := by rw [h9]
      _ = (28874 : ZMod 59393) := by decide
  have h11 : (5 : ZMod 59393) ^ 3712 = (8335 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 3712 = ((5 : ZMod 59393) ^ 1856) ^ 2 := by rw [← pow_mul]
      _ = (28874 : ZMod 59393) ^ 2 := by rw [h10]
      _ = (8335 : ZMod 59393) := by decide
  have h12 : (5 : ZMod 59393) ^ 7424 = (41808 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 7424 = ((5 : ZMod 59393) ^ 3712) ^ 2 := by rw [← pow_mul]
      _ = (8335 : ZMod 59393) ^ 2 := by rw [h11]
      _ = (41808 : ZMod 59393) := by decide
  have h13 : (5 : ZMod 59393) ^ 14848 = (32267 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 14848 = ((5 : ZMod 59393) ^ 7424) ^ 2 := by rw [← pow_mul]
      _ = (41808 : ZMod 59393) ^ 2 := by rw [h12]
      _ = (32267 : ZMod 59393) := by decide
  have h14 : (5 : ZMod 59393) ^ 29696 = (59392 : ZMod 59393) := by
    calc (5 : ZMod 59393) ^ 29696 = ((5 : ZMod 59393) ^ 14848) ^ 2 := by rw [← pow_mul]
      _ = (32267 : ZMod 59393) ^ 2 := by rw [h13]
      _ = (59392 : ZMod 59393) := by decide
  rw [h14]; decide
private lemma pow5_35840 : (5 : ZMod 40961) ^ 35840 = -1 := by
  calc (5 : ZMod 40961) ^ 35840 = ((5 : ZMod 40961) ^ 5120) ^ 7 := by rw [← pow_mul]
    _ = (-1 : ZMod 40961) ^ 7 := by rw [pow5_5120]
    _ = -1 := by decide
private lemma pow5_60416 : (5 : ZMod 120833) ^ 60416 = -1 := by
  have h0 : (5 : ZMod 120833) ^ 1 = (5 : ZMod 120833) := by decide
  have h1 : (5 : ZMod 120833) ^ 3 = (125 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 3 = ((5 : ZMod 120833) ^ 1) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (5 : ZMod 120833) ^ 2 * 5 := by rw [h0]
      _ = (125 : ZMod 120833) := by decide
  have h2 : (5 : ZMod 120833) ^ 7 = (78125 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 7 = ((5 : ZMod 120833) ^ 3) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (125 : ZMod 120833) ^ 2 * 5 := by rw [h1]
      _ = (78125 : ZMod 120833) := by decide
  have h3 : (5 : ZMod 120833) ^ 14 = (119962 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 14 = ((5 : ZMod 120833) ^ 7) ^ 2 := by rw [← pow_mul]
      _ = (78125 : ZMod 120833) ^ 2 := by rw [h2]
      _ = (119962 : ZMod 120833) := by decide
  have h4 : (5 : ZMod 120833) ^ 29 = (47382 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 29 = ((5 : ZMod 120833) ^ 14) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (119962 : ZMod 120833) ^ 2 * 5 := by rw [h3]
      _ = (47382 : ZMod 120833) := by decide
  have h5 : (5 : ZMod 120833) ^ 59 = (4753 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 59 = ((5 : ZMod 120833) ^ 29) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (47382 : ZMod 120833) ^ 2 * 5 := by rw [h4]
      _ = (4753 : ZMod 120833) := by decide
  have h6 : (5 : ZMod 120833) ^ 118 = (116071 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 118 = ((5 : ZMod 120833) ^ 59) ^ 2 := by rw [← pow_mul]
      _ = (4753 : ZMod 120833) ^ 2 := by rw [h5]
      _ = (116071 : ZMod 120833) := by decide
  have h7 : (5 : ZMod 120833) ^ 236 = (80873 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 236 = ((5 : ZMod 120833) ^ 118) ^ 2 := by rw [← pow_mul]
      _ = (116071 : ZMod 120833) ^ 2 := by rw [h6]
      _ = (80873 : ZMod 120833) := by decide
  have h8 : (5 : ZMod 120833) ^ 472 = (114338 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 472 = ((5 : ZMod 120833) ^ 236) ^ 2 := by rw [← pow_mul]
      _ = (80873 : ZMod 120833) ^ 2 := by rw [h7]
      _ = (114338 : ZMod 120833) := by decide
  have h9 : (5 : ZMod 120833) ^ 944 = (14308 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 944 = ((5 : ZMod 120833) ^ 472) ^ 2 := by rw [← pow_mul]
      _ = (114338 : ZMod 120833) ^ 2 := by rw [h8]
      _ = (14308 : ZMod 120833) := by decide
  have h10 : (5 : ZMod 120833) ^ 1888 = (27762 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 1888 = ((5 : ZMod 120833) ^ 944) ^ 2 := by rw [← pow_mul]
      _ = (14308 : ZMod 120833) ^ 2 := by rw [h9]
      _ = (27762 : ZMod 120833) := by decide
  have h11 : (5 : ZMod 120833) ^ 3776 = (55770 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 3776 = ((5 : ZMod 120833) ^ 1888) ^ 2 := by rw [← pow_mul]
      _ = (27762 : ZMod 120833) ^ 2 := by rw [h10]
      _ = (55770 : ZMod 120833) := by decide
  have h12 : (5 : ZMod 120833) ^ 7552 = (51480 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 7552 = ((5 : ZMod 120833) ^ 3776) ^ 2 := by rw [← pow_mul]
      _ = (55770 : ZMod 120833) ^ 2 := by rw [h11]
      _ = (51480 : ZMod 120833) := by decide
  have h13 : (5 : ZMod 120833) ^ 15104 = (81044 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 15104 = ((5 : ZMod 120833) ^ 7552) ^ 2 := by rw [← pow_mul]
      _ = (51480 : ZMod 120833) ^ 2 := by rw [h12]
      _ = (81044 : ZMod 120833) := by decide
  have h14 : (5 : ZMod 120833) ^ 30208 = (10555 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 30208 = ((5 : ZMod 120833) ^ 15104) ^ 2 := by rw [← pow_mul]
      _ = (81044 : ZMod 120833) ^ 2 := by rw [h13]
      _ = (10555 : ZMod 120833) := by decide
  have h15 : (5 : ZMod 120833) ^ 60416 = (120832 : ZMod 120833) := by
    calc (5 : ZMod 120833) ^ 60416 = ((5 : ZMod 120833) ^ 30208) ^ 2 := by rw [← pow_mul]
      _ = (10555 : ZMod 120833) ^ 2 := by rw [h14]
      _ = (120832 : ZMod 120833) := by decide
  rw [h15]; decide
private lemma pow5_94208 : (5 : ZMod 188417) ^ 94208 = -1 := by
  have h0 : (5 : ZMod 188417) ^ 1 = (5 : ZMod 188417) := by decide
  have h1 : (5 : ZMod 188417) ^ 2 = (25 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 2 = ((5 : ZMod 188417) ^ 1) ^ 2 := by rw [← pow_mul]
      _ = (5 : ZMod 188417) ^ 2 := by rw [h0]
      _ = (25 : ZMod 188417) := by decide
  have h2 : (5 : ZMod 188417) ^ 5 = (3125 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 5 = ((5 : ZMod 188417) ^ 2) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (25 : ZMod 188417) ^ 2 * 5 := by rw [h1]
      _ = (3125 : ZMod 188417) := by decide
  have h3 : (5 : ZMod 188417) ^ 11 = (28122 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 11 = ((5 : ZMod 188417) ^ 5) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (3125 : ZMod 188417) ^ 2 * 5 := by rw [h2]
      _ = (28122 : ZMod 188417) := by decide
  have h4 : (5 : ZMod 188417) ^ 23 = (115258 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 23 = ((5 : ZMod 188417) ^ 11) ^ 2 * 5 := by rw [← pow_mul, ← pow_succ]
      _ = (28122 : ZMod 188417) ^ 2 * 5 := by rw [h3]
      _ = (115258 : ZMod 188417) := by decide
  have h5 : (5 : ZMod 188417) ^ 46 = (65979 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 46 = ((5 : ZMod 188417) ^ 23) ^ 2 := by rw [← pow_mul]
      _ = (115258 : ZMod 188417) ^ 2 := by rw [h4]
      _ = (65979 : ZMod 188417) := by decide
  have h6 : (5 : ZMod 188417) ^ 92 = (42073 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 92 = ((5 : ZMod 188417) ^ 46) ^ 2 := by rw [← pow_mul]
      _ = (65979 : ZMod 188417) ^ 2 := by rw [h5]
      _ = (42073 : ZMod 188417) := by decide
  have h7 : (5 : ZMod 188417) ^ 184 = (148031 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 184 = ((5 : ZMod 188417) ^ 92) ^ 2 := by rw [← pow_mul]
      _ = (42073 : ZMod 188417) ^ 2 := by rw [h6]
      _ = (148031 : ZMod 188417) := by decide
  have h8 : (5 : ZMod 188417) ^ 368 = (91444 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 368 = ((5 : ZMod 188417) ^ 184) ^ 2 := by rw [← pow_mul]
      _ = (148031 : ZMod 188417) ^ 2 := by rw [h7]
      _ = (91444 : ZMod 188417) := by decide
  have h9 : (5 : ZMod 188417) ^ 736 = (58676 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 736 = ((5 : ZMod 188417) ^ 368) ^ 2 := by rw [← pow_mul]
      _ = (91444 : ZMod 188417) ^ 2 := by rw [h8]
      _ = (58676 : ZMod 188417) := by decide
  have h10 : (5 : ZMod 188417) ^ 1472 = (117552 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 1472 = ((5 : ZMod 188417) ^ 736) ^ 2 := by rw [← pow_mul]
      _ = (58676 : ZMod 188417) ^ 2 := by rw [h9]
      _ = (117552 : ZMod 188417) := by decide
  have h11 : (5 : ZMod 188417) ^ 2944 = (158341 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 2944 = ((5 : ZMod 188417) ^ 1472) ^ 2 := by rw [← pow_mul]
      _ = (117552 : ZMod 188417) ^ 2 := by rw [h10]
      _ = (158341 : ZMod 188417) := by decide
  have h12 : (5 : ZMod 188417) ^ 5888 = (164176 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 5888 = ((5 : ZMod 188417) ^ 2944) ^ 2 := by rw [← pow_mul]
      _ = (158341 : ZMod 188417) ^ 2 := by rw [h11]
      _ = (164176 : ZMod 188417) := by decide
  have h13 : (5 : ZMod 188417) ^ 11776 = (141875 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 11776 = ((5 : ZMod 188417) ^ 5888) ^ 2 := by rw [← pow_mul]
      _ = (164176 : ZMod 188417) ^ 2 := by rw [h12]
      _ = (141875 : ZMod 188417) := by decide
  have h14 : (5 : ZMod 188417) ^ 23552 = (115932 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 23552 = ((5 : ZMod 188417) ^ 11776) ^ 2 := by rw [← pow_mul]
      _ = (141875 : ZMod 188417) ^ 2 := by rw [h13]
      _ = (115932 : ZMod 188417) := by decide
  have h15 : (5 : ZMod 188417) ^ 47104 = (67180 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 47104 = ((5 : ZMod 188417) ^ 23552) ^ 2 := by rw [← pow_mul]
      _ = (115932 : ZMod 188417) ^ 2 := by rw [h14]
      _ = (67180 : ZMod 188417) := by decide
  have h16 : (5 : ZMod 188417) ^ 94208 = (188416 : ZMod 188417) := by
    calc (5 : ZMod 188417) ^ 94208 = ((5 : ZMod 188417) ^ 47104) ^ 2 := by rw [← pow_mul]
      _ = (67180 : ZMod 188417) ^ 2 := by rw [h15]
      _ = (188416 : ZMod 188417) := by decide
  rw [h16]; decide
end OMAFivePow

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro t ht k
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨40961, by norm_num, by norm_num, OMAFivePow.dvd_of_zmod_neg_one _ _ k OMAFivePow.pow5_5120, by norm_num⟩
  · exact ⟨114689, by norm_num, by norm_num, OMAFivePow.dvd_of_zmod_neg_one _ _ k OMAFivePow.pow5_7168, by norm_num⟩
  · exact ⟨59393, by norm_num, by norm_num, OMAFivePow.dvd_of_zmod_neg_one _ _ k OMAFivePow.pow5_29696, by norm_num⟩
  · exact ⟨40961, by norm_num, by norm_num, OMAFivePow.dvd_of_zmod_neg_one _ _ k OMAFivePow.pow5_35840, by norm_num⟩
  · exact ⟨120833, by norm_num, by norm_num, OMAFivePow.dvd_of_zmod_neg_one _ _ k OMAFivePow.pow5_60416, by norm_num⟩
  · exact ⟨188417, by norm_num, by norm_num, OMAFivePow.dvd_of_zmod_neg_one _ _ k OMAFivePow.pow5_94208, by norm_num⟩
