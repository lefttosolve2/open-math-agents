import FormalConjectures.OEIS.«234360»
import Mathlib.Tactic.NormNum.PowMod

/-! Certificates for the counterexample 1408 from the OEIS Open project.
Each possible square root is ruled out by a divisor or a base-two Fermat test.
Credit: @Deldor14. -/
namespace OMA.Composite
private def phi (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p-1)
private lemma phi_eq (n : ℕ) : phi n = n.totient := (Nat.totient_eq_div_primeFactors_mul n).symm
private def cand (k : ℕ) : ℕ := (k+1)^(phi (1408-k)/2) - k

private lemma fermat {p : ℕ} (h : (2 : ZMod p)^p ≠ 2) : ¬ p.Prime := by
  intro hp
  have : Fact p.Prime := ⟨hp⟩
  exact h (ZMod.pow_card _)


private abbrev Row := {k : ℕ // ¬(cand k).Prime}
-- Split the witness power into four equal powers and a final small power.
private abbrev witness (k e r : ℕ) : ℕ := ((k + 1) ^ e) ^ 4 * (k + 1) ^ r - k

private def row (k e r : ℕ) (he : cand k = witness k e r := by decide +kernel)
    (hw : (2 : ZMod (witness k e r)) ^ witness k e r ≠ 2 := by
      unfold witness
      simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMul, Nat.reduceSub]
      reduce_mod_char
      all_goals decide +kernel) : Row :=
  ⟨k, by rw [he]; exact fermat hw⟩

private def fermatBlock0 : List Row := [
  row 11 157 2,
  row 17 159 0,
  row 30 78 0,
  row 41 170 3,
  row 65 156 0]

private def fermatBlock1 : List Row := [
  row 75 157 2,
  row 77 151 1,
  row 84 82 2,
  row 95 150 0,
  row 125 160 1]

private def fermatBlock2 : List Row := [
  row 138 63 0,
  row 146 78 3,
  row 153 125 0,
  row 164 77 2,
  row 168 60 0]

private def fermatBlock3 : List Row := [
  row 170 77 1,
  row 192 72 0,
  row 200 75 0,
  row 203 120 0,
  row 210 74 3]

private def fermatBlock4 : List Row := [
  row 221 148 1,
  row 228 58 0,
  row 230 67 2,
  row 233 115 0,
  row 234 73 1]

private def fermatBlock5 : List Row := [
  row 254 72 0,
  row 255 144 0,
  row 264 60 0,
  row 266 71 1,
  row 275 127 2]

private def fermatBlock6 : List Row := [
  row 282 70 1,
  row 287 130 2,
  row 305 137 3,
  row 317 136 1,
  row 329 123 0]

private def fermatBlock7 : List Row := [
  row 335 126 0,
  row 345 132 3,
  row 354 60 0,
  row 357 131 1,
  row 369 129 3]

private def fermatBlock8 : List Row := [
  row 383 100 0,
  row 398 50 0,
  row 438 48 0,
  row 444 60 0,
  row 458 45 0]

private def fermatBlock9 : List Row := [
  row 459 108 0,
  row 462 52 2,
  row 464 58 0,
  row 474 58 1,
  row 494 57 0]

private def fermatBlock10 : List Row := [
  row 524 48 0,
  row 530 54 3,
  row 534 49 2,
  row 539 97 2,
  row 548 42 0]

private def fermatBlock11 : List Row := [
  row 566 52 2,
  row 567 101 2,
  row 569 104 3,
  row 584 51 0,
  row 590 51 0]

private def fermatBlock12 : List Row := [
  row 614 49 2,
  row 621 98 1,
  row 623 78 0,
  row 632 48 0,
  row 644 47 2]

private def fermatBlock13 : List Row := [
  row 650 47 1,
  row 665 92 3,
  row 668 36 0,
  row 678 36 0,
  row 686 42 3]

private def fermatBlock14 : List Row := [
  row 693 60 0,
  row 695 82 2,
  row 704 40 0,
  row 714 43 1,
  row 717 86 1]

private def fermatBlock15 : List Row := [
  row 719 78 0,
  row 734 42 0,
  row 735 84 0,
  row 737 75 0,
  row 752 40 0]

private def fermatBlock16 : List Row := [
  row 756 40 2,
  row 765 80 1,
  row 773 63 0,
  row 779 72 0,
  row 780 39 0]

private def fermatBlock17 : List Row := [
  row 782 39 0,
  row 786 38 3,
  row 788 30 0,
  row 789 77 1,
  row 809 74 3]

private def fermatBlock18 : List Row := [
  row 810 33 0,
  row 819 67 2,
  row 825 65 0,
  row 849 63 0,
  row 852 34 2]

private def fermatBlock19 : List Row := [
  row 854 34 2,
  row 866 33 3,
  row 867 67 2,
  row 884 32 2,
  row 885 65 1]

private def fermatBlock20 : List Row := [
  row 888 24 0,
  row 893 51 0,
  row 894 32 0,
  row 899 63 2,
  row 906 31 1]

private def fermatBlock21 : List Row := [
  row 912 30 0,
  row 914 27 0,
  row 915 56 0,
  row 944 28 0,
  row 965 55 1]

private def fermatBlock22 : List Row := [
  row 971 49 2,
  row 978 21 0,
  row 980 26 2,
  row 986 26 1,
  row 1007 50 0]

private def fermatBlock23 : List Row := [
  row 1013 39 0,
  row 1026 23 3,
  row 1040 22 0,
  row 1041 45 3,
  row 1083 30 0]

private def fermatBlock24 : List Row := [
  row 1092 19 2,
  row 1109 33 0,
  row 1118 14 0,
  row 1125 35 1,
  row 1133 25 0]

private def fermatBlock25 : List Row := [
  row 1152 16 0,
  row 1157 31 1,
  row 1165 20 1,
  row 1179 28 2,
  row 1185 27 3]

private def fermatBlock26 : List Row := [
  row 1194 13 1,
  row 1197 26 1,
  row 1218 9 0,
  row 1227 22 2,
  row 1251 19 2]

private def fermatBlock27 : List Row := [
  row 1253 15 0,
  row 1266 8 3,
  row 1274 8 1,
  row 1277 16 1,
  row 1278 6 0]

private def fermatBlock28 : List Row := [
  row 1284 7 2,
  row 1286 7 2,
  row 1295 14 0,
  row 1299 13 2,
  row 1316 5 2]

private def fermatBlock29 : List Row := [
  row 1322 5 1,
  row 1334 4 2,
  row 1335 9 0,
  row 1341 8 1,
  row 1364 2 2]

private def fermatBlock30 : List Row := [
  row 1365 5 1,
  row 1371 4 2,
  row 1386 1 1]

private def hard : List Row :=
  fermatBlock0 ++
  fermatBlock1 ++
  fermatBlock2 ++
  fermatBlock3 ++
  fermatBlock4 ++
  fermatBlock5 ++
  fermatBlock6 ++
  fermatBlock7 ++
  fermatBlock8 ++
  fermatBlock9 ++
  fermatBlock10 ++
  fermatBlock11 ++
  fermatBlock12 ++
  fermatBlock13 ++
  fermatBlock14 ++
  fermatBlock15 ++
  fermatBlock16 ++
  fermatBlock17 ++
  fermatBlock18 ++
  fermatBlock19 ++
  fermatBlock20 ++
  fermatBlock21 ++
  fermatBlock22 ++
  fermatBlock23 ++
  fermatBlock24 ++
  fermatBlock25 ++
  fermatBlock26 ++
  fermatBlock27 ++
  fermatBlock28 ++
  fermatBlock29 ++
  fermatBlock30

private def divisors : Array ℕ := #[
  0, 3, 31, 13, 3, 8819, 43, 3, 7, 5867, 3, 0, 47, 3, 47, 7,
  3, 0, 191, 3, 13679, 5, 3, 29, 601, 3, 23, 347, 3, 7, 0, 3,
  881, 97, 3, 13, 7, 3, 1483, 19, 3, 0, 17, 3, 269, 19, 3, 37,
  107, 3, 7, 7, 3, 13, 2971, 3, 5, 7, 3, 67, 11, 3, 199, 37,
  3, 0, 5, 3, 67, 743, 3, 7, 7, 3, 7, 0, 3, 0, 7, 3,
  101, 11, 3, 41, 0, 3, 8719, 101, 3, 19, 313, 3, 7, 7, 3, 0,
  5, 3, 17, 7, 3, 1129, 7, 3, 9161, 3307, 3, 7, 23, 3, 487, 5,
  3, 7, 11, 3, 5, 23, 3, 19, 7, 3, 13, 7, 3, 0, 5, 3,
  89, 41, 3, 17293, 4987, 3, 7, 11, 3, 17, 0, 3, 17, 5, 3, 547,
  13, 3, 0, 73, 3, 83, 43, 3, 29, 0, 3, 7, 5, 3, 67, 79,
  3, 5, 7, 3, 0, 7, 3, 397, 0, 3, 0, 31, 3, 23, 31, 3,
  5, 5, 3, 7, 2381, 3, 101, 7, 3, 19, 5, 3, 11, 41, 3, 5,
  0, 3, 4363, 587, 3, 7, 449, 3, 0, 5, 3, 0, 7, 3, 5, 1063,
  3, 13, 0, 3, 11, 19, 3, 1531, 5, 3, 7, 7, 3, 0, 17, 3,
  11, 7, 3, 73, 0, 3, 0, 73, 3, 0, 0, 3, 5, 41, 3, 7,
  103, 3, 7, 13, 3, 47, 7, 3, 37, 31, 3, 5, 103, 3, 0, 0,
  3, 5, 4339, 3, 7, 5, 3, 167, 0, 3, 0, 7, 3, 67, 7, 3,
  2423, 19, 3, 0, 137, 3, 11, 5839, 3, 7, 0, 3, 23, 149, 3, 0,
  7, 3, 67, 17, 3, 17, 23, 3, 5, 67, 3, 271, 13, 3, 7, 2753,
  3, 0, 5, 3, 13, 7, 3, 5, 7, 3, 59, 59, 3, 0, 31, 3,
  19, 14281, 3, 7, 19, 3, 4027, 283, 3, 0, 7, 3, 283, 229, 3, 0,
  5, 3, 7, 251, 3, 5, 11, 3, 7, 0, 3, 7, 83, 3, 31, 7,
  3, 11, 0, 3, 47, 0, 3, 7, 13, 3, 1613, 181, 3, 7, 5, 3,
  79, 0, 3, 5, 7, 3, 139, 293, 3, 5, 13, 3, 23, 5, 3, 0,
  29, 3, 5, 53, 3, 809, 31, 3, 41, 7, 3, 331, 5, 3, 0, 11,
  3, 5, 5, 3, 23, 1949, 3, 7, 7, 3, 11, 11, 3, 29, 7, 3,
  5, 5, 3, 223, 41, 3, 7, 19, 3, 137, 23, 3, 7, 7, 3, 5,
  109, 3, 431, 7, 3, 4363, 0, 3, 157, 269, 3, 11, 0, 3, 5, 13,
  3, 7, 47, 3, 13, 149, 3, 23, 5, 3, 0, 0, 3, 19, 0, 3,
  0, 337, 3, 19, 1901, 3, 7, 5, 3, 7, 0, 3, 5, 7, 3, 43,
  7, 3, 5, 241, 3, 11, 19, 3, 127, 647, 3, 7, 7307, 3, 0, 23,
  3, 5, 7, 3, 11, 17, 3, 2083, 199, 3, 5, 37, 3, 67, 13, 3,
  7, 7, 3, 23, 5507, 3, 19, 7, 3, 11, 197, 3, 0, 13, 3, 7,
  17, 3, 0, 577, 3, 7, 0, 3, 5, 67, 3, 0, 7, 3, 149, 7,
  3, 107, 19, 3, 0, 503, 3, 5, 31, 3, 7, 11, 3, 881, 113, 3,
  19, 7, 3, 359, 4231, 3, 0, 0, 3, 0, 31, 3, 2473, 67, 3, 7,
  5, 3, 7, 157, 3, 983, 7, 3, 0, 23, 3, 23, 37, 3, 0, 509,
  3, 37, 233, 3, 5, 11731, 3, 7, 19, 3, 23, 7, 3, 151, 5, 3,
  37, 11, 3, 7, 5527, 3, 0, 197, 3, 7, 269, 3, 139, 0, 3, 0,
  7, 3, 5, 7, 3, 1213, 11, 3, 0, 17, 3, 103, 5, 3, 7, 127,
  3, 5, 5, 3, 0, 7, 3, 211, 1249, 3, 0, 173, 3, 59, 641, 3,
  5, 5, 3, 7, 967, 3, 29, 37, 3, 0, 5, 3, 0, 2633, 3, 67,
  13, 3, 61, 83, 3, 13, 0, 3739, 7, 1657, 3, 11, 353, 3, 0, 7,
  3, 11, 127, 3, 31, 0, 3, 0, 5, 3, 13, 71, 3, 5, 7, 3,
  0, 1699, 3, 19, 7, 3, 521, 5, 3, 367, 0, 3, 5, 0, 3, 0,
  109, 3, 5, 7, 3, 1321, 97, 3, 89, 7, 3, 13, 67, 3, 0, 0,
  3, 0, 67, 3, 17, 5, 3, 7, 7, 3, 13, 43, 3, 41, 7, 3,
  0, 7, 3, 379, 0, 3, 53, 53, 3, 1187, 11, 3, 7, 0, 3, 7,
  23, 3, 13, 5, 3, 0, 7, 3, 5, 5, 3, 0, 0, 3, 0, 3089,
  3, 7, 0, 3, 0, 0, 3, 5, 7, 3, 173, 401, 3, 11, 97, 3,
  17, 29, 3, 17, 11, 3, 7, 13, 3, 0, 0, 3, 17, 7, 3, 13,
  5, 3, 18869, 0, 3, 59, 13, 3, 14831, 0, 3, 7, 317, 3, 11, 5,
  3, 19, 7, 3, 5, 13, 3, 11, 37, 3, 23, 19, 3, 769, 5, 3,
  7, 0, 3, 7, 0, 3, 0, 7, 3, 199, 283, 3, 47, 389, 3, 11,
  3767, 3, 0, 0, 3, 7, 7, 3, 13, 31, 3, 313, 5, 3, 7933, 10711,
  3, 5, 5, 3, 0, 0, 3, 13, 0, 3, 7, 7, 3, 0, 0, 3,
  5, 7, 3, 0, 1163, 3, 199, 11, 3, 3793, 0, 3, 5477, 11, 3, 7,
  0, 3, 0, 0, 3, 1667, 7, 3, 107, 6047, 10039, 569, 31, 3, 5, 3413,
  3, 887, 59, 3, 7, 1579, 3, 293, 5, 3, 19, 7, 3, 271, 7, 3,
  0, 29, 3, 7, 2437, 3, 1753, 5, 3, 7, 10847, 3, 5, 19, 3, 37,
  7, 3, 5, 7, 3, 0, 5, 3, 7, 89, 3, 0, 11, 3, 7, 23,
  3, 5, 0, 3, 0, 5, 3, 179, 7, 3, 0, 191, 3, 271, 47, 3,
  2917, 11, 3, 7, 107, 3, 7, 1801, 3, 5, 7, 3, 3359, 10501, 3, 0,
  727, 3, 349, 47, 3, 0, 19, 3, 5, 7, 3, 7, 67, 3, 439, 7,
  3, 6361, 0, 3, 13, 59, 3, 5, 571, 3, 67, 5059, 3, 7, 17, 3,
  0, 0, 3, 41, 7, 3, 11, 5, 3, 19, 163, 3, 37, 547, 3, 17,
  5, 3, 7, 11, 3, 239, 13, 3, 101, 7, 3, 23, 157, 3, 31, 5,
  3, 67, 19009, 3, 13, 11681, 3, 7, 7, 3, 101, 0, 3, 359, 7, 3,
  67, 7, 3, 3559, 0, 3, 4127, 61, 3, 5, 1223, 3, 7, 61, 3, 3373,
  53, 3, 71, 7, 3, 0, 7, 3, 107, 19, 3, 7, 5, 3, 0, 6131,
  3, 5, 223, 3, 631, 0, 3, 13, 7, 3, 17, 2693, 3, 0, 13, 3,
  5, 5, 3, 43, 67, 3, 7, 7, 3, 19, 61, 3, 11, 7, 3, 5,
  0, 3, 67, 1069, 3, 0, 733, 3, 17, 5, 3, 7, 937, 0, 941, 11,
  3, 11, 7, 3, 257, 7, 3, 151, 5, 3, 7, 0, 3, 11, 11, 3,
  7, 0, 3, 281, 149, 3, 12641, 7, 3, 79, 0, 3, 5, 0, 3, 14771,
  23, 3, 5, 31, 3, 7, 7, 3, 17, 97, 3, 541, 7, 3, 11, 11,
  3, 5, 0, 3, 2711, 5, 3, 13, 11, 3, 5, 0, 3, 1097, 953, 3,
  19, 7, 3, 23, 1229, 3, 13, 47, 3, 29, 197, 3, 11, 23, 17, 7,
  7, 3, 11, 0, 3, 0, 7, 3, 5, 5, 3, 937, 23, 3, 13, 389,
  3, 53, 0, 3, 7, 53, 3, 5, 569, 3, 0, 7, 3, 0, 0, 3,
  19, 863, 3, 7, 0, 3, 0, 5, 3, 7, 11, 3, 101, 139, 3, 0,
  5, 3, 73, 0, 3, 241, 67, 3, 31, 107, 3, 31, 877, 3, 7, 5,
  3, 131, 37, 3, 0, 7, 3, 47, 7, 3, 0, 61, 3, 557, 5, 5,
  37, 29, 3, 7, 1033, 3, 0, 0, 3, 5, 7, 3, 23, 0, 3, 89,
  17, 3, 97, 23, 3, 11, 313, 3, 7, 7, 67, 7, 5, 3, 19, 7,
  3, 8243, 5, 3, 0, 0, 3, 7, 11, 3, 13, 0, 3, 7, 7, 3,
  5, 5, 3, 17, 7, 127, 2351, 3413, 3, 1597, 0, 3, 223, 11, 11, 5,
  83, 3, 7, 2417, 3, 53, 19, 19, 13, 7, 0, 373, 0, 0, 0, 0]

private def checked (k : ℕ) : Bool :=
  let d := divisors[k]?.getD 0
  if d = 0 then decide (k ∈ hard.map Subtype.val) || decide (cand k ≤ 1)
  else decide (1 < d ∧ d < cand k ∧ cand k % d = 0)

private lemma checked_sound {k : ℕ} (h : checked k = true) : ¬(cand k).Prime := by
  dsimp only [checked] at h
  split at h
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨z, _, hz⟩ := List.mem_map.mp h
      exact hz ▸ z.property
    · exact fun hp => (Nat.not_lt_of_ge h) hp.one_lt
  · simp only [decide_eq_true_eq] at h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h.2.2) h.1 h.2.1

set_option maxHeartbeats 1600000 in
private theorem block (i : Fin 44) : ∀ j : Fin 32, checked (32*i.val+j.val+1) = true := by
  fin_cases i <;> decide +kernel

private lemma all_checked (k : ℕ) (h0 : 0 < k) (hk : k < 1406) : checked k = true := by
  let j : Fin 32 := ⟨(k-1)%32, Nat.mod_lt _ (by decide)⟩
  let b := (k-1)/32
  have hsplit : k = 32*b + j.val + 1 := by dsimp [b,j]; omega
  rw [hsplit]
  exact block ⟨b, by dsimp [b]; omega⟩ j

end OMA.Composite

open OMA.Composite in
theorem OMA.solution : type_of% @OeisA234360.conjecture_2 := by
  intro h
  obtain ⟨k, hk0, hk, p, hp, heq⟩ := h 1408 (by decide)
  by_cases hlarge : 1406 ≤ k
  · have hp' := hp.two_le
    have ht : (1408-k).totient = 1 := Nat.totient_eq_one_iff.mpr (by omega)
    rw [ht,pow_one] at heq
    nlinarith [Nat.zero_le p]
  · have hphi := Nat.totient_even (show 2 < 1408-k by omega)
    obtain ⟨t,ht⟩ := hphi
    have hx : p+k = (k+1)^t := by
      rw [ht, pow_add, ← sq] at heq
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) heq
    have hpval : cand k = p := by
      unfold cand
      rw [phi_eq,ht,show (t+t)/2=t by omega,← hx]
      omega
    exact checked_sound (all_checked k hk0 (by omega)) (hpval.symm ▸ hp)
