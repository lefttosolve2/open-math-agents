import OMAReductions.R_oeis_a268597_R1
import Mathlib

/-! Positive witnesses for the finite part of OEIS A268597. Each table
entry stores the witness minus one, so positivity is automatic. Euler's
product formula makes the 201 remainder checks small kernel computations. -/

private def offsets : List ℕ :=
  [0, 3, 8, 7, 24, 17, 14, 15, 20, 49, 34, 35,
   32, 97, 38, 31, 64, 53, 50, 99, 44, 69, 94, 71,
   68, 337, 62, 195, 160, 109, 86, 63, 92, 129, 74, 107,
   216, 181, 98, 199, 184, 169, 122, 139, 116, 189, 214, 143,
   140, 249, 234, 675, 328, 161, 158, 391, 152, 321, 370, 219,
   176, 493, 134, 127, 304, 289, 426, 259, 200, 309, 334, 215,
   212, 433, 206, 363, 244, 637, 510, 399, 188, 369, 394, 339,
   248, 517, 414, 279, 580, 409, 266, 379, 260, 429, 622, 287,
   1500, 601, 278, 499, 484, 461, 302, 1351, 224, 657, 514, 323,
   320, 349, 230, 783, 544, 529, 338, 643, 296, 741, 538, 439,
   1330, 1633, 1242, 987, 624, 509, 254, 255, 272, 609, 634, 579,
   392, 853, 350, 519, 916, 569, 410, 619, 284, 669, 362, 431,
   384, 937, 422, 867, 1528, 549, 446, 727, 452, 489, 754, 1275,
   1056, 1021, 470, 799, 784, 485, 1098, 739, 356, 789, 454, 679,
   344, 649, 458, 1035, 1168, 829, 374, 559, 864, 1161, 1210, 819,
   536, 2053, 398, 759, 904, 889, 846, 859, 404, 1245, 1990, 575,
   572, 3001, 506, 1203, 964, 869, 590, 999, 596]

private def remainder (w : ℕ) : ℕ :=
  let x := w+1
  w % ((x / ∏ p ∈ x.primeFactors, p) * ∏ p ∈ x.primeFactors, (p-1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
private theorem table : offsets.map remainder = List.range 201 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a268597_R1.H1 := by
  intro n hn
  have h : n ∈ offsets.map remainder := table ▸ List.mem_range.mpr (by omega)
  obtain ⟨w,_,hw⟩ := List.mem_map.mp h
  refine ⟨w+1, by omega, ?_⟩
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.add_sub_cancel]
  exact hw
