import OMAReductions.R_oeis_a131617_R1

/-!
Reduction oeis-a131617.R1.H2.R1 of step oeis-a131617.R1.H2 (`3^k` has a decimal digit `5` for every
`k > 10^9`).

The multiplicative order of `3` modulo `10^4` is `500`, so the last four decimal digits of `3^k`
depend only on `k mod 500`. A kernel computation shows that for 89 of the 500 classes these four
digits already contain a `5`, which settles those classes outright (about 18 percent of all
`k`). The 411 remaining classes are split, in increasing order, into H1 to H4.
-/

namespace OMA.R_oeis_a131617_R1_H2_R1

/-- The first 103 of the 411 classes mod 500 not settled by the last four decimal digits. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53,
    54, 58, 59, 60, 61, 62, 63, 64, 65, 68, 72, 73, 74, 75, 76, 77, 80, 81, 82, 85, 86, 87, 88, 89,
    90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112,
    113, 114, 115, 116, 117, 118, 120, 121] : List ℕ) →
  5 ∈ Nat.digits 10 (3 ^ k)

/-- The second 103 of the 411 classes mod 500 not settled by the last four decimal digits. -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 135, 136, 137, 138, 139, 140, 141, 142, 143,
    144, 145, 146, 147, 149, 150, 151, 152, 153, 154, 158, 162, 163, 164, 165, 168, 169, 170, 172,
    173, 174, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 195, 196,
    197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 209, 213, 214, 215, 216, 217, 218, 219,
    220, 223, 224, 225, 226, 227, 228, 229, 230, 231, 235, 236, 237, 238, 239, 240, 241, 244, 245,
    246, 248, 249, 250, 251, 252, 253, 254] : List ℕ) →
  5 ∈ Nat.digits 10 (3 ^ k)

/-- The third 103 of the 411 classes mod 500 not settled by the last four decimal digits. -/
def H3 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([258, 259, 260, 261, 262, 263, 264, 265, 269, 270, 272, 273, 274, 275, 276, 277, 278, 279, 280,
    281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299,
    300, 301, 302, 303, 304, 305, 306, 307, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319,
    320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 332, 335, 338, 339, 340, 341, 342, 343,
    344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 358, 359, 360, 361, 362, 363, 368, 369,
    370, 372, 374, 375, 376, 377, 378, 379] : List ℕ) →
  5 ∈ Nat.digits 10 (3 ^ k)

/-- The fourth 102 of the 411 classes mod 500 not settled by the last four decimal digits. -/
def H4 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([380, 381, 382, 383, 384, 388, 389, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402,
    403, 404, 405, 406, 407, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
    423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 436, 437, 438, 439, 440, 441, 442, 443, 444,
    445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 459, 460, 461, 462, 463, 464, 465, 468, 469,
    470, 472, 473, 475, 476, 478, 479, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492,
    493, 494, 495, 496, 497, 498, 499] : List ℕ) →
  5 ∈ Nat.digits 10 (3 ^ k)

lemma digit_eq (i : ℕ) : ∀ x : ℕ, x / 10 ^ i % 10 = 5 → 5 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at h
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at h
      · exact hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

lemma digit_mod (x i : ℕ) (hi : i < 4) : x / 10 ^ i % 10 = x % 10000 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10000 := by
    rw [← pow_succ, show (10000 : ℕ) = 10 ^ 4 by norm_num]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10000),
    Nat.mod_mod_of_dvd x hd]

lemma pow_period : 3 ^ 500 % 10000 = 1 := by decide +kernel

lemma pow_mod_red (n : ℕ) : 3 ^ n % 10000 = 3 ^ (n % 500) % 10000 := by
  conv_lhs => rw [← Nat.div_add_mod n 500, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, pow_period, one_pow]
  simp

set_option maxRecDepth 100000 in
lemma chk : (List.range 500).filter (fun c =>
    (List.range 4).all (fun i => 3 ^ c % 10000 / 10 ^ i % 10 != 5)) =
    [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53,
    54, 58, 59, 60, 61, 62, 63, 64, 65, 68, 72, 73, 74, 75, 76, 77, 80, 81, 82, 85, 86, 87, 88, 89,
    90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112,
    113, 114, 115, 116, 117, 118, 120, 121] ++
    [122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 135, 136, 137, 138, 139, 140, 141, 142, 143,
    144, 145, 146, 147, 149, 150, 151, 152, 153, 154, 158, 162, 163, 164, 165, 168, 169, 170, 172,
    173, 174, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 195, 196,
    197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 209, 213, 214, 215, 216, 217, 218, 219,
    220, 223, 224, 225, 226, 227, 228, 229, 230, 231, 235, 236, 237, 238, 239, 240, 241, 244, 245,
    246, 248, 249, 250, 251, 252, 253, 254] ++
    [258, 259, 260, 261, 262, 263, 264, 265, 269, 270, 272, 273, 274, 275, 276, 277, 278, 279, 280,
    281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299,
    300, 301, 302, 303, 304, 305, 306, 307, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319,
    320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 332, 335, 338, 339, 340, 341, 342, 343,
    344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 358, 359, 360, 361, 362, 363, 368, 369,
    370, 372, 374, 375, 376, 377, 378, 379] ++
    [380, 381, 382, 383, 384, 388, 389, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402,
    403, 404, 405, 406, 407, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
    423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 436, 437, 438, 439, 440, 441, 442, 443, 444,
    445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 459, 460, 461, 462, 463, 464, 465, 468, 469,
    470, 472, 473, 475, 476, 478, 479, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492,
    493, 494, 495, 496, 497, 498, 499] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a131617_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  by_cases hz : ∃ i, i < 4 ∧ 3 ^ (k % 500) % 10000 / 10 ^ i % 10 = 5
  · obtain ⟨i, hi, hz⟩ := hz
    apply digit_eq i (3 ^ k)
    rw [digit_mod _ i hi, pow_mod_red]
    exact hz
  · have hmem : k % 500 ∈ (List.range 500).filter (fun c =>
    (List.range 4).all (fun i => 3 ^ c % 10000 / 10 ^ i % 10 != 5)) := by
      rw [List.mem_filter, List.mem_range]
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      simpa [bne_iff_ne] using fun h => hz ⟨i, hi, h⟩
    rw [chk] at hmem
    rcases List.mem_append.mp hmem with hmem | m4
    · rcases List.mem_append.mp hmem with hmem | m3
      · rcases List.mem_append.mp hmem with m1 | m2
        · exact h1 k hk m1
        · exact h2 k hk m2
      · exact h3 k hk m3
    · exact h4 k hk m4

end OMA.R_oeis_a131617_R1_H2_R1
