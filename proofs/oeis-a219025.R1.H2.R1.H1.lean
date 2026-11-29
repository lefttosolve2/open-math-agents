import OMAReductions.R_oeis_a219025_R1_H2_R1

namespace OMA.A219025Window

-- Numbers above the square-root bound are prime if coprime to its factorial.
private def divisorProduct : ℕ := 0x6002d89152e11364ccf77163209f5b313c3de4c0c842cf02eac990e432dc93a48f765f3cf88e1e48dcd779f985a0b729599c3c3504a684bf1b76741fd40acf4f8c7d87eba8ef0efb55bafe75881e012db60495306afec2cc6b30235d590ee2a1614e75e94ef737b511ee8e70fb29dd1f3526085389e98d07de000000000000000000000000000000000000000000000

private theorem factorial_eq : Nat.factorial 187 = divisorProduct := by
  rw [Nat.factorial_eq_factorialBinarySplitting] <;> decide +kernel

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 187 then decide p.Prime else decide (p ≤ 35000 ∧ p.gcd divisorProduct = 1)

private theorem primeSound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hmax, hgcd⟩ := of_decide_eq_true h
    rw [← factorial_eq] at hgcd
    by_contra hnp
    have hmin := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp hgcd
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
    have hlarge : 188 ^ 2 ≤ p.minFac ^ 2 :=
      Nat.pow_le_pow_left (show 188 ≤ p.minFac by omega) 2
    norm_num at hlarge
    omega

private def Claim (n : ℕ) : Prop :=
  ∃ q : ℕ, q < n ∧ q.Prime ∧ (6 * n - q).Prime ∧ (6 * n + q).Prime

private def check (n q : ℕ) : Bool :=
  decide (q < n) && primeCheck q && primeCheck (6 * n - q) && primeCheck (6 * n + q)

private theorem sound {n q : ℕ} (h : check n q = true) : Claim n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlt, hq⟩, hlo⟩, hhi⟩ := h
  exact ⟨q, hlt, primeSound hq, primeSound hlo, primeSound hhi⟩

private def checkBlock (start : ℕ) (qs : List ℕ) : Bool :=
  (qs.zipIdx start).all (fun (q, n) => check n q)

private theorem useBlock {start : ℕ} {qs : List ℕ} (h : checkBlock start qs = true)
    (i : ℕ) (hi : i < qs.length) : Claim (start + i) := by
  unfold checkBlock at h
  have hrows := List.forall_mem_zipIdx.mp (List.all_eq_true.mp h)
  exact sound (hrows i hi)

-- Each entry records a witness for the corresponding integer in its block.

private theorem block1006 : checkBlock 1006 [
    7, 5, 5, 47, 7, 13, 19, 11, 5, 11, 5, 11, 229, 103, 31, 5,
    11, 5, 53, 61, 43, 11, 5, 23, 17, 13, 19, 131, 7, 7, 5, 79,
    29, 13, 23, 17, 5, 11, 7, 7, 47, 5, 11, 7, 23, 5, 11, 19] = true := by
  decide +kernel

private theorem block1054 : checkBlock 1054 [
    13, 7, 7, 19, 5, 43, 7, 7, 101, 11, 5, 31, 53, 79, 19, 137,
    31, 47, 59, 11, 47, 23, 97, 11, 79, 47, 11, 5, 71, 71, 233, 19,
    47, 31, 79, 13, 11, 17, 101, 5, 13, 7, 5, 109, 11, 13, 19, 53] = true := by
  decide +kernel

private theorem block1102 : checkBlock 1102 [
    41, 19, 337, 23, 17, 61, 11, 47, 41, 7, 19, 41, 5, 11, 5, 131,
    29, 5, 17, 7, 29, 131, 83, 13, 23, 29, 59, 83, 43, 5, 11, 5,
    23, 17, 13, 19, 5, 7, 17, 17, 11, 139, 7, 13, 7, 79, 19, 23] = true := by
  decide +kernel

private theorem block1150 : checkBlock 1150 [
    17, 43, 5, 139, 53, 19, 103, 59, 79, 5, 11, 5, 5, 19, 7, 7,
    5, 11, 11, 13, 7, 13, 71, 19, 83, 7, 13, 151, 11, 5, 23, 17,
    101, 29, 47, 41, 13, 131, 59, 163, 11, 67, 181, 29, 13, 41, 17, 5] = true := by
  decide +kernel

private theorem block1198 : checkBlock 1198 [
    59, 17, 7, 13, 109, 11, 5, 17, 7, 5, 5, 43, 23, 223, 59, 31,
    37, 7, 13, 5, 61, 7, 11, 5, 79, 31, 107, 19, 103, 31, 131, 43,
    31, 103, 41, 89, 53, 41, 83, 11, 59, 17, 47, 13, 131, 41, 13, 11] = true := by
  decide +kernel

private theorem block1246 : checkBlock 1246 [
    83, 5, 11, 5, 23, 17, 5, 11, 17, 7, 13, 5, 11, 5, 13, 7,
    11, 5, 7, 13, 7, 19, 31, 7, 29, 23, 11, 31, 5, 67, 13, 19,
    19, 53, 7, 5, 11, 29, 13, 7, 43, 5, 29, 7, 13, 43, 71, 31] = true := by
  decide +kernel

private theorem block1294 : checkBlock 1294 [
    173, 47, 17, 41, 29, 107, 41, 17, 71, 59, 83, 37, 43, 151, 19, 13,
    7, 13, 5, 5, 17, 11, 23, 61, 29, 13, 13, 7, 5, 11, 7, 13,
    7, 139, 41, 37, 29, 23, 109, 61, 97, 59, 23, 59, 11, 83, 29, 7] = true := by
  decide +kernel

private theorem block1342 : checkBlock 1342 [
    41, 109, 5, 11, 17, 29, 29, 7, 11, 5, 11, 29, 23, 37, 43, 19,
    31, 7, 59, 5, 61, 31, 37, 19, 73, 31, 29, 5, 11, 5, 11, 5,
    53, 13, 13, 29, 5, 37, 7, 43, 5, 79, 7, 19, 47, 31, 41, 43] = true := by
  decide +kernel

private theorem block1390 : checkBlock 1390 [
    23, 17, 79, 5, 67, 7, 13, 5, 59, 107, 23, 17, 101, 29, 5, 113,
    7, 19, 19, 7, 41, 47, 29, 59, 17, 23, 67, 41, 89, 13, 7, 13,
    5, 71, 83, 13, 17, 19, 5, 53, 17, 13, 71, 71, 5, 13, 7, 41] = true := by
  decide +kernel

private theorem block1438 : checkBlock 1438 [
    19, 7, 41, 17, 11, 11, 17, 7, 13, 59, 11, 5, 7, 7, 19, 19,
    17, 11, 5, 5, 59, 7, 19, 13, 11, 41, 23, 29, 43, 19, 29, 7,
    17, 5, 29, 131, 5, 11, 7, 31, 19, 13, 13, 37, 31, 31, 37, 23] = true := by
  decide +kernel

private theorem block1486 : checkBlock 1486 [
    53, 29, 5, 67, 11, 5, 11, 71, 103, 29, 53, 19, 19, 157, 29, 5,
    79, 11, 17, 19, 7, 109, 19, 5, 31, 37, 31, 79, 43, 47, 37, 59,
    79, 23, 17, 83, 5, 71, 7, 23, 5, 11, 31, 13, 7, 13, 11, 11] = true := by
  decide +kernel

private theorem block1534 : checkBlock 1534 [
    5, 11, 107, 19, 29, 7, 37, 37, 31, 19, 107, 13, 67, 41, 5, 17,
    19, 13, 29, 79, 13, 7, 13, 61, 29, 17, 11, 47, 31, 41, 7, 13,
    223, 11, 5, 17, 17, 5, 29, 41, 23, 11, 17, 29, 5, 37, 17, 47] = true := by
  decide +kernel

private theorem block1582 : checkBlock 1582 [
    19, 179, 7, 37, 5, 11, 151, 13, 7, 67, 61, 61, 67, 31, 37, 31,
    41, 7, 13, 73, 11, 5, 5, 109, 7, 19, 29, 23, 17, 23, 71, 139,
    5, 29, 47, 41, 11, 53, 23, 7, 11, 5, 5, 17, 13, 19, 19, 7] = true := by
  decide +kernel

private theorem block1630 : checkBlock 1630 [
    11, 5, 11, 31, 13, 7, 13, 11, 11, 5, 11, 13, 19, 29, 7, 13,
    47, 251, 149, 7, 29, 23, 11, 11, 17, 43, 5, 151, 19, 13, 101, 43,
    89, 29, 53, 17, 73, 101, 59, 47, 47, 53, 59, 29, 137, 11, 47, 89] = true := by
  decide +kernel

private theorem block1678 : checkBlock 1678 [
    31, 5, 11, 7, 151, 5, 37, 31, 17, 11, 241, 43, 29, 5, 11, 19,
    5, 7, 17, 41, 149, 17, 23, 37, 31, 41, 43, 37, 67, 31, 5, 103,
    7, 7, 29, 11, 17, 23, 7, 29, 5, 43, 17, 5, 11, 5, 13, 7] = true := by
  decide +kernel

private theorem block1726 : checkBlock 1726 [
    13, 29, 31, 17, 11, 43, 61, 29, 73, 19, 17, 31, 29, 43, 13, 13,
    61, 5, 37, 7, 23, 5, 11, 7, 13, 7, 179, 41, 167, 29, 23, 89,
    19, 53, 29, 167, 41, 11, 17, 23, 67, 5, 19, 13, 7, 13, 19, 71] = true := by
  decide +kernel

private theorem block1774 : checkBlock 1774 [
    13, 37, 67, 5, 41, 17, 29, 23, 41, 11, 367, 19, 7, 11, 5, 5,
    31, 7, 19, 101, 73, 61, 5, 71, 59, 5, 47, 53, 41, 19, 43, 31,
    47, 5, 11, 7, 7, 113, 11, 11, 53, 59, 7, 71, 41, 23, 17, 23] = true := by
  decide +kernel

private theorem block1822 : checkBlock 1822 [
    41, 149, 5, 97, 17, 109, 11, 83, 7, 7, 101, 5, 67, 17, 43, 139,
    41, 97, 47, 67, 5, 11, 5, 13, 7, 11, 5, 23, 13, 13, 19, 31,
    7, 43, 23, 29, 29, 5, 11, 5, 41, 19, 13, 71, 47, 41, 31, 37] = true := by
  decide +kernel

private theorem block1870 : checkBlock 1870 [
    23, 13, 19, 41, 67, 7, 5, 11, 11, 13, 7, 13, 19, 19, 17, 11,
    5, 61, 41, 17, 11, 47, 31, 41, 47, 41, 7, 29, 5, 43, 47, 37,
    59, 19, 13, 7, 53, 5, 79, 17, 23, 23, 79, 11, 13, 7, 7, 229] = true := by
  decide +kernel

private theorem block1918 : checkBlock 1918 [
    11, 103, 29, 23, 61, 11, 53, 47, 37, 59, 19, 23, 53, 7, 5, 19,
    17, 23, 127, 179, 311, 47, 61, 53, 149, 41, 67, 73, 43, 61, 11, 5,
    19, 73, 31, 61, 7, 13, 47, 41, 29, 23, 17, 23, 29, 61, 5, 11] = true := by
  decide +kernel

private theorem block1966 : checkBlock 1966 [
    17, 19, 19, 7, 7, 5, 31, 59, 23, 17, 67, 41, 29, 53, 17, 23,
    5, 11, 37, 13, 7, 19, 5, 7, 13, 7, 19, 151, 5, 11, 5, 29,
    19, 13, 41, 37, 31, 31, 13, 19, 83, 31, 61, 17, 11, 97, 29, 29] = true := by
  decide +kernel

private theorem block2014 : checkBlock 2014 [
    13, 17, 23, 5, 11, 5, 23, 17, 31, 19, 107, 7, 7, 89, 59, 67,
    17, 67, 151, 41, 7, 53, 53, 19, 269, 7, 13, 5, 11, 5, 13, 7,
    13, 19, 191, 53, 23, 17, 11, 29, 23, 61, 7, 79, 109, 103, 13, 43] = true := by
  decide +kernel

private theorem block2062 : checkBlock 2062 [
    29, 31, 7, 11, 5, 11, 29, 23, 97, 47, 19, 59, 7, 29, 23, 11,
    11, 17, 7, 53, 5, 19, 7, 7, 37, 5, 11, 7, 13, 7, 61, 11,
    37, 31, 7, 29, 71, 17, 11, 5, 29, 29, 13, 11, 17, 5, 11, 17] = true := by
  decide +kernel

private theorem block2110 : checkBlock 2110 [
    83, 47, 31, 19, 13, 31, 7, 61, 5, 43, 23, 13, 11, 241, 47, 7,
    43, 19, 131, 17, 41, 5, 29, 101, 5, 11, 7, 31, 71, 293, 59, 47,
    71, 59, 43, 29, 23, 29, 79, 5, 7, 13, 5, 89, 17, 11, 17, 31] = true := by
  decide +kernel

private theorem block2158 : checkBlock 2158 [
    31, 13, 7, 7, 31, 5, 17, 11, 13, 61, 29, 107, 13, 17, 31, 5,
    103, 13, 7, 59, 31, 73, 47, 23, 29, 5, 5, 11, 67, 29, 19, 13,
    19, 37, 31, 59, 13, 7, 73, 5, 29, 23, 17, 23, 29, 31, 5, 11] = true := by
  decide +kernel

private theorem block2206 : checkBlock 2206 [
    73, 71, 19, 5, 31, 47, 109, 19, 43, 23, 317, 11, 59, 17, 7, 13,
    5, 29, 53, 101, 43, 191, 29, 7, 41, 127, 241, 59, 7, 11, 5, 41,
    29, 17, 23, 5, 11, 41, 13, 7, 137, 5, 11, 43, 13, 7, 101, 5] = true := by
  decide +kernel

private theorem block2254 : checkBlock 2254 [
    67, 7, 223, 359, 71, 137, 7, 53, 5, 41, 7, 23, 73, 11, 11, 137,
    7, 7, 79, 11, 47, 31, 23, 29, 19, 5, 11, 5, 5, 11, 7, 13,
    5, 29, 31, 23, 11, 17, 29, 71, 43, 11, 13, 59, 211, 5, 41, 97] = true := by
  decide +kernel

private theorem block2302 : checkBlock 2302 [
    61, 11, 17, 71, 5, 61, 59, 23, 19, 7, 31, 5, 127, 11, 17, 19,
    5, 7, 13, 5, 31, 59, 23, 17, 43, 89, 61, 97, 17, 23, 59, 31,
    5, 47, 17, 11, 29, 23, 11, 37, 19, 29, 7, 13, 5, 71, 89, 13] = true := by
  decide +kernel

private theorem block2350 : checkBlock 2350 [
    43, 317, 31, 31, 53, 23, 107, 109, 5, 5, 17, 7, 239, 19, 97, 17,
    47, 5, 179, 7, 23, 67, 11, 89, 37, 43, 113, 19, 181, 53, 107, 37,
    11, 5, 23, 17, 73, 19, 79, 7, 47, 23, 59, 11, 23, 67, 73, 41] = true := by
  decide +kernel

private theorem block2398 : checkBlock 2398 [
    19, 7, 11, 5, 11, 29, 13, 7, 13, 5, 41, 7, 29, 97, 61, 41,
    5, 29, 7, 41, 29, 107, 17, 7, 29, 5, 7, 7, 5, 29, 89, 17,
    47, 43, 29, 41, 53, 17, 23, 31, 71, 5, 13, 7, 31, 101, 73, 13] = true := by
  decide +kernel

private theorem block2446 : checkBlock 2446 [
    7, 89, 59, 37, 17, 7, 29, 5, 7, 7, 5, 5, 11, 13, 7, 13,
    41, 19, 13, 7, 17, 19, 61, 17, 7, 5, 11, 41, 23, 19, 13, 229,
    71, 5, 11, 43, 5, 31, 53, 13, 137, 109, 41, 5, 11, 23, 5, 11] = true := by
  decide +kernel

private theorem block2494 : checkBlock 2494 [
    67, 13, 7, 31, 229, 37, 17, 67, 61, 89, 7, 47, 113, 11, 101, 23,
    47, 83, 11, 5, 7, 17, 5, 19, 31, 7, 19, 5, 41, 61, 5, 11,
    17, 31, 19, 13, 7, 13, 71, 61, 67, 17, 17, 5, 41, 7, 23, 13] = true := by
  decide +kernel

private theorem block2542 : checkBlock 2542 [
    11, 31, 5, 7, 13, 5, 11, 5, 13, 7, 71, 11, 5, 31, 23, 71,
    29, 5, 31, 7, 11, 5, 7, 61, 5, 11, 31, 13, 7, 13, 19, 89,
    17, 11, 5, 11, 29, 23, 13, 73, 19, 71, 7, 17, 43, 29, 31, 7] = true := by
  decide +kernel

private theorem block2590 : checkBlock 2590 [
    29, 5, 109, 61, 5, 11, 7, 89, 19, 13, 19, 23, 29, 11, 5, 11,
    7, 41, 19, 7, 11, 5, 11, 59, 43, 41, 53, 31, 29, 47, 41, 47,
    5, 11, 5, 11, 17, 29, 19, 13, 7, 37, 5, 11, 13, 7, 7, 151] = true := by
  decide +kernel

private theorem block2638 : checkBlock 2638 [
    31, 43, 37, 43, 29, 61, 73, 11, 193, 5, 71, 7, 13, 17, 11, 5,
    47, 7, 23, 29, 11, 17, 41, 7, 211, 89, 83, 17, 5, 31, 89, 43,
    13, 113, 31, 31, 43, 17, 83, 5, 5, 13, 7, 17, 5, 29, 7, 139] = true := by
  decide +kernel

private theorem block2686 : checkBlock 2686 [
    157, 19, 59, 7, 43, 43, 41, 31, 23, 59, 73, 41, 5, 107, 17, 17,
    19, 31, 7, 37, 13, 11, 19, 127, 7, 73, 89, 61, 17, 59, 23, 79,
    41, 47, 19, 7, 31, 89, 5, 11, 7, 89, 151, 73, 31, 47, 29, 29] = true := by
  decide +kernel

private theorem block2734 : checkBlock 2734 [
    23, 41, 5, 5, 59, 13, 7, 83, 41, 89, 13, 17, 43, 5, 41, 67,
    19, 13, 61, 101, 5, 37, 17, 61, 19, 7, 7, 37, 79, 151, 23, 17,
    23, 29, 41, 47, 13, 7, 29, 19, 13, 43, 5, 11, 61, 17, 19, 13] = true := by
  decide +kernel

private theorem block2782 : checkBlock 2782 [
    131, 5, 43, 19, 13, 19, 199, 167, 47, 17, 11, 29, 23, 41, 47, 41,
    41, 137, 71, 157, 71, 71, 163, 71, 7, 79, 89, 67, 29, 23, 29, 149,
    5, 11, 7, 19, 19, 13, 17, 5, 5, 109, 43, 13, 73, 19, 79, 37] = true := by
  decide +kernel

private theorem block2830 : checkBlock 2830 [
    53, 7, 29, 109, 17, 17, 5, 11, 139, 7, 7, 53, 41, 79, 43, 23,
    23, 41, 11, 73, 7, 53, 5, 19, 83, 7, 103, 89, 11, 37, 23, 43,
    179, 11, 47, 67, 7, 149, 109, 107, 11, 67, 109, 79, 13, 41, 163, 31] = true := by
  decide +kernel

private theorem block2878 : checkBlock 2878 [
    59, 17, 41, 47, 101, 89, 13, 11, 17, 5, 89, 7, 19, 5, 31, 31,
    13, 19, 17, 5, 5, 7, 17, 13, 19, 31, 7, 13, 47, 41, 29, 23,
    11, 17, 5, 11, 7, 7, 13, 71, 11, 5, 31, 43, 41, 41, 53, 31] = true := by
  decide +kernel

private theorem block2926 : checkBlock 2926 [
    17, 11, 29, 5, 29, 13, 191, 29, 5, 13, 7, 139, 29, 157, 17, 23,
    29, 79, 5, 11, 7, 101, 19, 13, 127, 23, 139, 11, 67, 17, 53, 5,
    41, 7, 23, 17, 11, 29, 23, 61, 67, 89, 19, 23, 31, 37, 5, 101] = true := by
  decide +kernel

private theorem block2974 : checkBlock 2974 [
    7, 13, 67, 179, 41, 37, 29, 5, 11, 59, 53, 19, 5, 59, 191, 5,
    17, 43, 29, 19, 7, 11, 5, 5, 59, 83, 13, 83, 31, 29, 37, 17,
    23, 139, 71, 5, 17, 23, 59, 19, 37, 29, 37, 41, 11, 17, 23, 5] = true := by
  decide +kernel

private theorem block3022 : checkBlock 3022 [
    11, 5, 47, 19, 13, 19, 211, 43, 11, 5, 59, 71, 13, 19, 17, 11,
    5, 17, 11, 23, 61, 29, 47, 17, 53, 29, 19, 7, 11, 5, 59, 11,
    17, 23, 103, 29, 19, 13, 7, 13, 61, 419, 13, 11, 17, 31, 179, 13] = true := by
  decide +kernel

private theorem block3070 : checkBlock 3070 [
    7, 13, 19, 5, 17, 7, 5, 19, 71, 47, 23, 53, 11, 5, 197, 7,
    23, 19, 11, 53, 47, 7, 31, 191, 23, 17, 137, 79, 5, 137, 17, 113,
    59, 101, 37, 89, 43, 59, 31, 17, 137, 5, 131, 41, 47, 11, 5, 11] = true := by
  decide +kernel

private theorem block3118 : checkBlock 3118 [
    191, 43, 29, 47, 41, 19, 13, 7, 37, 31, 19, 137, 7, 73, 5, 5,
    113, 109, 23, 151, 31, 197, 139, 53, 59, 61, 5, 139, 37, 191, 29, 107,
    113, 7, 139, 239, 127, 17, 23, 31, 31, 167, 13, 7, 59, 31, 67, 11] = true := by
  decide +kernel

private theorem block3166 : checkBlock 3166 [
    17, 29, 29, 67, 11, 47, 19, 199, 7, 19, 83, 11, 89, 5, 7, 127,
    181, 139, 17, 29, 47, 41, 181, 47, 67, 67, 11, 79, 43, 13, 37, 151,
    31, 13, 19, 43, 211, 239, 13, 19, 23, 31, 11, 5, 29, 7, 61, 11] = true := by
  decide +kernel

private theorem block3214 : checkBlock 3214 [
    17, 83, 23, 71, 71, 5, 53, 7, 59, 79, 43, 31, 23, 29, 59, 73,
    7, 5, 11, 19, 13, 7, 13, 5, 5, 7, 7, 17, 5, 11, 7, 7,
    7, 19, 19, 37, 31, 37, 29, 41, 17, 23, 5, 11, 5, 23, 17, 193] = true := by
  decide +kernel

private theorem block3262 : checkBlock 3262 [
    31, 19, 13, 7, 13, 59, 101, 73, 61, 73, 29, 61, 73, 47, 53, 131,
    59, 13, 19, 127, 5, 11, 5, 29, 173, 5, 11, 17, 13, 7, 211, 5,
    13, 7, 17, 19, 79, 67, 41, 13, 151, 101, 137, 11, 17, 181, 5, 13] = true := by
  decide +kernel

private theorem block3310 : checkBlock 3310 [
    7, 23, 19, 11, 43, 23, 53, 11, 19, 23, 7, 37, 5, 11, 17, 13,
    7, 101, 5, 37, 17, 7, 19, 109, 7, 13, 5, 29, 79, 13, 11, 17,
    61, 191, 43, 19, 13, 19, 41, 23, 29, 17, 5, 5, 23, 13, 7, 19] = true := by
  decide +kernel

private theorem block3358 : checkBlock 3358 [
    101, 7, 13, 17, 11, 5, 113, 29, 23, 29, 61, 113, 103, 7, 109, 89,
    43, 19, 113, 61, 19, 13, 47, 37, 5, 29, 43, 13, 83, 89, 5, 7,
    7, 13, 5, 11, 5, 23, 17, 29, 19, 5, 7, 37, 19, 59, 17, 103] = true := by
  decide +kernel

private theorem block3406 : checkBlock 3406 [
    5, 101, 59, 23, 17, 67, 61, 71, 127, 59, 13, 19, 211, 7, 13, 17,
    11, 5, 67, 43, 7, 79, 59, 53, 31, 53, 71, 191, 127, 17, 23, 59,
    79, 7, 41, 47, 11, 59, 53, 137, 83, 71, 61, 13, 7, 13, 5, 211] = true := by
  decide +kernel

private theorem block3454 : checkBlock 3454 [
    7, 13, 17, 11, 5, 5, 11, 7, 131, 29, 103, 17, 53, 71, 89, 43,
    67, 53, 89, 331, 137, 79, 47, 199, 11, 127, 7, 13, 5, 41, 17, 11,
    13, 179, 31, 5, 19, 17, 31, 59, 17, 11, 37, 19, 29, 73, 17, 5] = true := by
  decide +kernel

private theorem block3502 : checkBlock 3502 [
    11, 5, 7, 29, 23, 19, 101, 53, 29, 83, 71, 11, 17, 31, 73, 41,
    41, 7, 19, 37, 11, 31, 5, 7, 7, 151, 11, 5, 11, 7, 29, 29,
    17, 17, 5, 101, 41, 13, 29, 67, 31, 11, 53, 43, 7, 281, 109, 47] = true := by
  decide +kernel

private theorem block3550 : checkBlock 3550 [
    17, 113, 29, 5, 167, 11, 157, 59, 29, 37, 19, 53, 151, 109, 7, 7,
    5, 5, 11, 67, 13, 7, 241, 61, 37, 17, 37, 29, 61, 7, 13, 5,
    11, 5, 13, 7, 13, 41, 29, 43, 17, 17, 59, 29, 5, 7, 13, 5] = true := by
  decide +kernel

private theorem block3598 : checkBlock 3598 [
    11, 5, 11, 5, 89, 29, 23, 17, 37, 31, 79, 7, 13, 17, 11, 5,
    67, 113, 107, 101, 59, 13, 7, 13, 5, 239, 7, 23, 17, 5, 31, 47,
    7, 13, 79, 41, 17, 7, 43, 19, 11, 17, 19, 5, 11, 71, 47, 11] = true := by
  decide +kernel

private theorem block3646 : checkBlock 3646 [
    5, 11, 89, 43, 29, 107, 31, 59, 13, 67, 7, 61, 89, 43, 17, 37,
    79, 179, 7, 13, 67, 11, 5, 17, 7, 13, 5, 41, 7, 13, 17, 11,
    5, 37, 13, 7, 19, 31, 53, 19, 7, 11, 5, 23, 7, 13, 5, 541] = true := by
  decide +kernel

private theorem block3694 : checkBlock 3694 [
    7, 23, 17, 11, 41, 83, 29, 53, 59, 29, 53, 41, 43, 149, 59, 227,
    13, 7, 181, 5, 7, 13, 137, 131, 61, 67, 29, 23, 59, 31, 37, 47,
    13, 19, 331, 7, 11, 5, 89, 151, 37, 43, 67, 31, 19, 67, 7, 37] = true := by
  decide +kernel

private theorem block3742 : checkBlock 3742 [
    359, 11, 17, 61, 7, 29, 79, 47, 31, 5, 29, 151, 43, 19, 5, 31,
    151, 13, 11, 113, 41, 131, 53, 23, 23, 149, 199, 83, 71, 13, 11, 71,
    7, 29, 13, 89, 29, 5, 11, 277, 251, 19, 5, 11, 347, 5, 11, 7] = true := by
  decide +kernel

private theorem block3790 : checkBlock 3790 [
    43, 5, 31, 19, 13, 101, 7, 5, 19, 17, 17, 137, 5, 41, 37, 23,
    127, 59, 179, 47, 83, 5, 89, 139, 23, 31, 157, 41, 131, 7, 43, 67,
    11, 79, 67, 13, 97, 41, 5, 37, 37, 43, 19, 5, 67, 7, 5, 5] = true := by
  decide +kernel

private theorem block3838 : checkBlock 3838 [
    11, 5, 13, 7, 11, 5, 7, 11, 5, 61, 29, 23, 43, 53, 31, 79,
    7, 13, 37, 61, 61, 73, 29, 7, 29, 11, 17, 103, 7, 131, 19, 13,
    31, 53, 59, 41, 47, 41, 83, 59, 59, 5, 11, 7, 41, 29, 7, 17] = true := by
  decide +kernel

private theorem block3886 : checkBlock 3886 [
    5, 11, 131, 23, 29, 53, 19, 89, 7, 167, 83, 179, 109, 23, 31, 67,
    211, 79, 7, 109, 37, 151, 109, 83, 13, 7, 151, 19, 53, 59, 97, 29,
    181, 17, 11, 67, 101, 29, 5, 11, 7, 5, 31, 7, 13, 23, 11, 5] = true := by
  decide +kernel

private theorem block3934 : checkBlock 3934 [
    5, 17, 7, 41, 5, 53, 31, 17, 19, 29, 83, 7, 13, 5, 59, 67,
    67, 37, 41, 29, 37, 11, 17, 71, 5, 7, 7, 23, 29, 11, 17, 23,
    23, 29, 19, 13, 7, 7, 79, 19, 13, 19, 23, 31, 11, 5, 7, 7] = true := by
  decide +kernel

private theorem block3982 : checkBlock 3982 [
    19, 11, 5, 83, 103, 149, 29, 23, 31, 47, 41, 71, 7, 53, 5, 11,
    31, 13, 7, 13, 11, 11, 5, 53, 7, 19, 29, 53, 11, 5, 11, 29,
    7, 7, 13, 5, 5, 7, 13, 43, 19, 31, 7, 29, 23, 41, 61, 5] = true := by
  decide +kernel

private theorem block4030 : checkBlock 4030 [
    43, 17, 11, 241, 113, 13, 13, 151, 131, 5, 11, 113, 29, 79, 17, 47,
    53, 131, 41, 43, 71, 67, 61, 89, 227, 83, 107, 139, 11, 17, 31, 7,
    239, 41, 293, 17, 17, 11, 359, 7, 61, 13, 11, 31, 37, 31, 13, 19] = true := by
  decide +kernel

private theorem block4078 : checkBlock 4078 [
    229, 53, 37, 13, 79, 29, 5, 37, 17, 5, 19, 17, 7, 47, 19, 139,
    47, 23, 107, 11, 71, 173, 83, 193, 19, 149, 53, 79, 127, 199, 101, 23,
    37, 43, 61, 19, 7, 7, 13, 31, 181, 163, 29, 67, 61, 29, 173, 17] = true := by
  decide +kernel

private theorem block4126 : checkBlock 4126 [
    7, 79, 109, 7, 13, 23, 29, 439, 5, 11, 107, 29, 19, 13, 19, 5,
    71, 59, 13, 19, 67, 41, 29, 73, 23, 17, 5, 59, 47, 13, 17, 179,
    5, 103, 7, 13, 5, 11, 5, 23, 17, 31, 29, 43, 53, 47, 79, 59] = true := by
  decide +kernel

private theorem block4174 : checkBlock 4174 [
    13, 37, 113, 109, 79, 37, 7, 97, 5, 131, 7, 37, 5, 5, 41, 13,
    13, 73, 31, 5, 193, 59, 7, 61, 41, 67, 29, 23, 41, 29, 5, 109,
    7, 5, 5, 7, 41, 37, 29, 31, 23, 53, 43, 41, 139, 7, 19, 17] = true := by
  decide +kernel

private theorem block4222 : checkBlock 4222 [
    11, 29, 5, 7, 17, 5, 241, 17, 31, 37, 19, 41, 157, 37, 7, 31,
    19, 23, 17, 7, 5, 5, 7, 113, 103, 59, 179, 47, 37, 83, 89, 61,
    53, 7, 67, 19, 109, 163, 19, 43, 11, 139, 5, 11, 7, 19, 31, 53] = true := by
  decide +kernel

private theorem block4270 : checkBlock 4270 [
    19, 17, 11, 5, 23, 7, 17, 5, 11, 73, 13, 7, 71, 5, 37, 7,
    43, 19, 71, 67, 7, 13, 11, 41, 397, 23, 17, 11, 131, 47, 41, 13,
    139, 71, 23, 11, 37, 71, 181, 13, 13, 47, 31, 11, 113, 23, 7, 29] = true := by
  decide +kernel

private theorem block4318 : checkBlock 4318 [
    5, 67, 31, 7, 19, 5, 97, 19, 13, 19, 29, 23, 37, 17, 11, 109,
    137, 7, 13, 19, 181, 193, 43, 107, 31, 41, 43, 29, 23, 29, 89, 227,
    71, 7, 29, 149, 17, 11, 17, 29, 29, 113, 107, 5, 11, 59, 43, 13] = true := by
  decide +kernel

private theorem block4366 : checkBlock 4366 [
    7, 61, 19, 37, 17, 23, 5, 11, 7, 13, 5, 59, 41, 23, 13, 23,
    29, 89, 43, 47, 23, 71, 11, 13, 31, 53, 5, 41, 7, 23, 83, 11,
    71, 23, 7, 293, 5, 19, 7, 7, 13, 71, 11, 5, 29, 73, 41, 19] = true := by
  decide +kernel

private theorem block4414 : checkBlock 4414 [
    5, 11, 17, 71, 191, 83, 19, 13, 101, 59, 47, 11, 17, 131, 29, 17,
    67, 47, 271, 101, 43, 37, 167, 61, 71, 7, 7, 167, 61, 11, 17, 23,
    7, 41, 5, 7, 13, 5, 11, 5, 7, 7, 23, 41, 11, 23, 23, 67] = true := by
  decide +kernel

private theorem block4462 : checkBlock 4462 [
    41, 61, 97, 31, 37, 19, 31, 113, 19, 13, 31, 109, 5, 11, 7, 29,
    199, 53, 41, 5, 11, 5, 23, 17, 37, 29, 89, 13, 13, 97, 59, 109,
    17, 11, 17, 29, 29, 67, 73, 53, 19, 59, 7, 13, 223, 31, 61, 23] = true := by
  decide +kernel

private theorem block4510 : checkBlock 4510 [
    17, 7, 5, 199, 7, 13, 233, 41, 229, 83, 59, 17, 59, 191, 53, 41,
    83, 269, 109, 67, 73, 113, 89, 131, 7, 31, 37, 31, 31, 37, 43, 7,
    109, 19, 73, 11, 5, 419, 11, 103, 29, 23, 239, 19, 43, 31, 193, 89] = true := by
  decide +kernel

private theorem block4558 : checkBlock 4558 [
    19, 73, 89, 83, 281, 79, 23, 137, 113, 5, 41, 17, 11, 317, 5, 11,
    13, 89, 127, 191, 11, 67, 71, 307, 251, 11, 23, 29, 67, 241, 251, 5,
    11, 5, 191, 131, 83, 41, 97, 151, 59, 53, 17, 67, 61, 79, 7, 103] = true := by
  decide +kernel

private theorem block4606 : checkBlock 4606 [
    53, 11, 199, 37, 13, 83, 19, 61, 53, 43, 5, 71, 311, 23, 19, 37,
    31, 5, 5, 13, 7, 11, 5, 73, 13, 7, 59, 5, 5, 7, 7, 5,
    19, 17, 61, 37, 89, 59, 37, 23, 67, 59, 5, 47, 17, 13, 29, 101] = true := by
  decide +kernel

private theorem block4654 : checkBlock 4654 [
    23, 11, 17, 41, 5, 7, 7, 157, 11, 131, 17, 7, 103, 109, 11, 13,
    37, 43, 79, 19, 13, 19, 163, 61, 41, 23, 29, 193, 5, 11, 5, 13,
    7, 41, 101, 47, 41, 37, 29, 61, 113, 59, 53, 19, 89, 83, 19, 5] = true := by
  decide +kernel

private theorem block4702 : checkBlock 4702 [
    181, 131, 5, 47, 53, 41, 29, 43, 59, 83, 191, 281, 5, 7, 13, 5,
    11, 5, 31, 107, 131, 109, 67, 43, 37, 151, 19, 163, 29, 107, 41, 5,
    193, 23, 13, 11, 19, 5, 7, 17, 41, 19, 53, 7, 37, 89, 11, 47] = true := by
  decide +kernel

private theorem block4750 : checkBlock 4750 [
    37, 7, 79, 19, 47, 17, 23, 5, 11, 5, 11, 7, 31, 19, 13, 17,
    23, 5, 11, 7, 23, 5, 11, 11, 13, 7, 7, 41, 19, 13, 17, 17,
    5, 139, 7, 13, 13, 149, 31, 37, 11, 43, 41, 101, 53, 19, 17, 11] = true := by
  decide +kernel

private theorem block4798 : checkBlock 4798 [
    29, 23, 7, 53, 5, 131, 137, 13, 23, 29, 11, 17, 67, 113, 29, 71,
    17, 11, 37, 31, 41, 13, 41, 83, 89, 11, 17, 29, 23, 61, 41, 47,
    47, 37, 31, 19, 197, 197, 7, 5, 5, 113, 19, 13, 281, 79, 37, 7] = true := by
  decide +kernel

private theorem block4846 : checkBlock 4846 [
    53, 19, 79, 73, 23, 47, 11, 281, 23, 7, 73, 5, 19, 53, 7, 13,
    19, 31, 17, 11, 5, 29, 61, 7, 11, 5, 11, 31, 43, 19, 13, 41,
    59, 23, 59, 17, 5, 29, 7, 23, 47, 11, 59, 103, 7, 43, 101, 31] = true := by
  decide +kernel

private theorem block4894 : checkBlock 4894 [
    37, 31, 13, 19, 41, 5, 11, 5, 11, 19, 13, 7, 7, 31, 5, 127,
    23, 103, 29, 5, 47, 37, 73, 29, 79, 13, 47, 43, 5, 251, 43, 19,
    73, 79, 31, 7, 7, 13, 19, 31, 37, 23, 17, 11, 41, 107, 29, 17] = true := by
  decide +kernel

private theorem block4942 : checkBlock 4942 [
    11, 59, 53, 71, 7, 41, 101, 23, 17, 277, 29, 149, 113, 59, 53, 19,
    179, 83, 43, 97, 31, 149, 67, 29, 7, 61, 139, 53, 17, 7, 349, 79,
    7, 13, 23, 11, 5, 7, 47, 97, 29, 19, 23, 37, 43, 5, 61, 13] = true := by
  decide +kernel

private theorem block4990 : checkBlock 4990 [
    19, 67, 31, 31, 47, 43, 113, 109, 41, 277, 11] = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a219025_R1_H2_R1.H1 := by
  intro n _ hlo hhi
  by_cases h3022 : n < 3022
  ·
    by_cases h2014 : n < 2014
    ·
      by_cases h1486 : n < 1486
      ·
        by_cases h1246 : n < 1246
        ·
          by_cases h1102 : n < 1102
          ·
            by_cases h1054 : n < 1054
            ·
              have hc := useBlock block1006 (n - 1006) (by change n - 1006 < 48; omega)
              rwa [show 1006 + (n - 1006) = n by omega] at hc
            ·
              have hc := useBlock block1054 (n - 1054) (by change n - 1054 < 48; omega)
              rwa [show 1054 + (n - 1054) = n by omega] at hc
          ·
            by_cases h1150 : n < 1150
            ·
              have hc := useBlock block1102 (n - 1102) (by change n - 1102 < 48; omega)
              rwa [show 1102 + (n - 1102) = n by omega] at hc
            ·
              by_cases h1198 : n < 1198
              ·
                have hc := useBlock block1150 (n - 1150) (by change n - 1150 < 48; omega)
                rwa [show 1150 + (n - 1150) = n by omega] at hc
              ·
                have hc := useBlock block1198 (n - 1198) (by change n - 1198 < 48; omega)
                rwa [show 1198 + (n - 1198) = n by omega] at hc
        ·
          by_cases h1342 : n < 1342
          ·
            by_cases h1294 : n < 1294
            ·
              have hc := useBlock block1246 (n - 1246) (by change n - 1246 < 48; omega)
              rwa [show 1246 + (n - 1246) = n by omega] at hc
            ·
              have hc := useBlock block1294 (n - 1294) (by change n - 1294 < 48; omega)
              rwa [show 1294 + (n - 1294) = n by omega] at hc
          ·
            by_cases h1390 : n < 1390
            ·
              have hc := useBlock block1342 (n - 1342) (by change n - 1342 < 48; omega)
              rwa [show 1342 + (n - 1342) = n by omega] at hc
            ·
              by_cases h1438 : n < 1438
              ·
                have hc := useBlock block1390 (n - 1390) (by change n - 1390 < 48; omega)
                rwa [show 1390 + (n - 1390) = n by omega] at hc
              ·
                have hc := useBlock block1438 (n - 1438) (by change n - 1438 < 48; omega)
                rwa [show 1438 + (n - 1438) = n by omega] at hc
      ·
        by_cases h1726 : n < 1726
        ·
          by_cases h1582 : n < 1582
          ·
            by_cases h1534 : n < 1534
            ·
              have hc := useBlock block1486 (n - 1486) (by change n - 1486 < 48; omega)
              rwa [show 1486 + (n - 1486) = n by omega] at hc
            ·
              have hc := useBlock block1534 (n - 1534) (by change n - 1534 < 48; omega)
              rwa [show 1534 + (n - 1534) = n by omega] at hc
          ·
            by_cases h1630 : n < 1630
            ·
              have hc := useBlock block1582 (n - 1582) (by change n - 1582 < 48; omega)
              rwa [show 1582 + (n - 1582) = n by omega] at hc
            ·
              by_cases h1678 : n < 1678
              ·
                have hc := useBlock block1630 (n - 1630) (by change n - 1630 < 48; omega)
                rwa [show 1630 + (n - 1630) = n by omega] at hc
              ·
                have hc := useBlock block1678 (n - 1678) (by change n - 1678 < 48; omega)
                rwa [show 1678 + (n - 1678) = n by omega] at hc
        ·
          by_cases h1870 : n < 1870
          ·
            by_cases h1774 : n < 1774
            ·
              have hc := useBlock block1726 (n - 1726) (by change n - 1726 < 48; omega)
              rwa [show 1726 + (n - 1726) = n by omega] at hc
            ·
              by_cases h1822 : n < 1822
              ·
                have hc := useBlock block1774 (n - 1774) (by change n - 1774 < 48; omega)
                rwa [show 1774 + (n - 1774) = n by omega] at hc
              ·
                have hc := useBlock block1822 (n - 1822) (by change n - 1822 < 48; omega)
                rwa [show 1822 + (n - 1822) = n by omega] at hc
          ·
            by_cases h1918 : n < 1918
            ·
              have hc := useBlock block1870 (n - 1870) (by change n - 1870 < 48; omega)
              rwa [show 1870 + (n - 1870) = n by omega] at hc
            ·
              by_cases h1966 : n < 1966
              ·
                have hc := useBlock block1918 (n - 1918) (by change n - 1918 < 48; omega)
                rwa [show 1918 + (n - 1918) = n by omega] at hc
              ·
                have hc := useBlock block1966 (n - 1966) (by change n - 1966 < 48; omega)
                rwa [show 1966 + (n - 1966) = n by omega] at hc
    ·
      by_cases h2494 : n < 2494
      ·
        by_cases h2254 : n < 2254
        ·
          by_cases h2110 : n < 2110
          ·
            by_cases h2062 : n < 2062
            ·
              have hc := useBlock block2014 (n - 2014) (by change n - 2014 < 48; omega)
              rwa [show 2014 + (n - 2014) = n by omega] at hc
            ·
              have hc := useBlock block2062 (n - 2062) (by change n - 2062 < 48; omega)
              rwa [show 2062 + (n - 2062) = n by omega] at hc
          ·
            by_cases h2158 : n < 2158
            ·
              have hc := useBlock block2110 (n - 2110) (by change n - 2110 < 48; omega)
              rwa [show 2110 + (n - 2110) = n by omega] at hc
            ·
              by_cases h2206 : n < 2206
              ·
                have hc := useBlock block2158 (n - 2158) (by change n - 2158 < 48; omega)
                rwa [show 2158 + (n - 2158) = n by omega] at hc
              ·
                have hc := useBlock block2206 (n - 2206) (by change n - 2206 < 48; omega)
                rwa [show 2206 + (n - 2206) = n by omega] at hc
        ·
          by_cases h2350 : n < 2350
          ·
            by_cases h2302 : n < 2302
            ·
              have hc := useBlock block2254 (n - 2254) (by change n - 2254 < 48; omega)
              rwa [show 2254 + (n - 2254) = n by omega] at hc
            ·
              have hc := useBlock block2302 (n - 2302) (by change n - 2302 < 48; omega)
              rwa [show 2302 + (n - 2302) = n by omega] at hc
          ·
            by_cases h2398 : n < 2398
            ·
              have hc := useBlock block2350 (n - 2350) (by change n - 2350 < 48; omega)
              rwa [show 2350 + (n - 2350) = n by omega] at hc
            ·
              by_cases h2446 : n < 2446
              ·
                have hc := useBlock block2398 (n - 2398) (by change n - 2398 < 48; omega)
                rwa [show 2398 + (n - 2398) = n by omega] at hc
              ·
                have hc := useBlock block2446 (n - 2446) (by change n - 2446 < 48; omega)
                rwa [show 2446 + (n - 2446) = n by omega] at hc
      ·
        by_cases h2734 : n < 2734
        ·
          by_cases h2590 : n < 2590
          ·
            by_cases h2542 : n < 2542
            ·
              have hc := useBlock block2494 (n - 2494) (by change n - 2494 < 48; omega)
              rwa [show 2494 + (n - 2494) = n by omega] at hc
            ·
              have hc := useBlock block2542 (n - 2542) (by change n - 2542 < 48; omega)
              rwa [show 2542 + (n - 2542) = n by omega] at hc
          ·
            by_cases h2638 : n < 2638
            ·
              have hc := useBlock block2590 (n - 2590) (by change n - 2590 < 48; omega)
              rwa [show 2590 + (n - 2590) = n by omega] at hc
            ·
              by_cases h2686 : n < 2686
              ·
                have hc := useBlock block2638 (n - 2638) (by change n - 2638 < 48; omega)
                rwa [show 2638 + (n - 2638) = n by omega] at hc
              ·
                have hc := useBlock block2686 (n - 2686) (by change n - 2686 < 48; omega)
                rwa [show 2686 + (n - 2686) = n by omega] at hc
        ·
          by_cases h2878 : n < 2878
          ·
            by_cases h2782 : n < 2782
            ·
              have hc := useBlock block2734 (n - 2734) (by change n - 2734 < 48; omega)
              rwa [show 2734 + (n - 2734) = n by omega] at hc
            ·
              by_cases h2830 : n < 2830
              ·
                have hc := useBlock block2782 (n - 2782) (by change n - 2782 < 48; omega)
                rwa [show 2782 + (n - 2782) = n by omega] at hc
              ·
                have hc := useBlock block2830 (n - 2830) (by change n - 2830 < 48; omega)
                rwa [show 2830 + (n - 2830) = n by omega] at hc
          ·
            by_cases h2926 : n < 2926
            ·
              have hc := useBlock block2878 (n - 2878) (by change n - 2878 < 48; omega)
              rwa [show 2878 + (n - 2878) = n by omega] at hc
            ·
              by_cases h2974 : n < 2974
              ·
                have hc := useBlock block2926 (n - 2926) (by change n - 2926 < 48; omega)
                rwa [show 2926 + (n - 2926) = n by omega] at hc
              ·
                have hc := useBlock block2974 (n - 2974) (by change n - 2974 < 48; omega)
                rwa [show 2974 + (n - 2974) = n by omega] at hc
  ·
    by_cases h4030 : n < 4030
    ·
      by_cases h3502 : n < 3502
      ·
        by_cases h3262 : n < 3262
        ·
          by_cases h3118 : n < 3118
          ·
            by_cases h3070 : n < 3070
            ·
              have hc := useBlock block3022 (n - 3022) (by change n - 3022 < 48; omega)
              rwa [show 3022 + (n - 3022) = n by omega] at hc
            ·
              have hc := useBlock block3070 (n - 3070) (by change n - 3070 < 48; omega)
              rwa [show 3070 + (n - 3070) = n by omega] at hc
          ·
            by_cases h3166 : n < 3166
            ·
              have hc := useBlock block3118 (n - 3118) (by change n - 3118 < 48; omega)
              rwa [show 3118 + (n - 3118) = n by omega] at hc
            ·
              by_cases h3214 : n < 3214
              ·
                have hc := useBlock block3166 (n - 3166) (by change n - 3166 < 48; omega)
                rwa [show 3166 + (n - 3166) = n by omega] at hc
              ·
                have hc := useBlock block3214 (n - 3214) (by change n - 3214 < 48; omega)
                rwa [show 3214 + (n - 3214) = n by omega] at hc
        ·
          by_cases h3358 : n < 3358
          ·
            by_cases h3310 : n < 3310
            ·
              have hc := useBlock block3262 (n - 3262) (by change n - 3262 < 48; omega)
              rwa [show 3262 + (n - 3262) = n by omega] at hc
            ·
              have hc := useBlock block3310 (n - 3310) (by change n - 3310 < 48; omega)
              rwa [show 3310 + (n - 3310) = n by omega] at hc
          ·
            by_cases h3406 : n < 3406
            ·
              have hc := useBlock block3358 (n - 3358) (by change n - 3358 < 48; omega)
              rwa [show 3358 + (n - 3358) = n by omega] at hc
            ·
              by_cases h3454 : n < 3454
              ·
                have hc := useBlock block3406 (n - 3406) (by change n - 3406 < 48; omega)
                rwa [show 3406 + (n - 3406) = n by omega] at hc
              ·
                have hc := useBlock block3454 (n - 3454) (by change n - 3454 < 48; omega)
                rwa [show 3454 + (n - 3454) = n by omega] at hc
      ·
        by_cases h3742 : n < 3742
        ·
          by_cases h3598 : n < 3598
          ·
            by_cases h3550 : n < 3550
            ·
              have hc := useBlock block3502 (n - 3502) (by change n - 3502 < 48; omega)
              rwa [show 3502 + (n - 3502) = n by omega] at hc
            ·
              have hc := useBlock block3550 (n - 3550) (by change n - 3550 < 48; omega)
              rwa [show 3550 + (n - 3550) = n by omega] at hc
          ·
            by_cases h3646 : n < 3646
            ·
              have hc := useBlock block3598 (n - 3598) (by change n - 3598 < 48; omega)
              rwa [show 3598 + (n - 3598) = n by omega] at hc
            ·
              by_cases h3694 : n < 3694
              ·
                have hc := useBlock block3646 (n - 3646) (by change n - 3646 < 48; omega)
                rwa [show 3646 + (n - 3646) = n by omega] at hc
              ·
                have hc := useBlock block3694 (n - 3694) (by change n - 3694 < 48; omega)
                rwa [show 3694 + (n - 3694) = n by omega] at hc
        ·
          by_cases h3886 : n < 3886
          ·
            by_cases h3790 : n < 3790
            ·
              have hc := useBlock block3742 (n - 3742) (by change n - 3742 < 48; omega)
              rwa [show 3742 + (n - 3742) = n by omega] at hc
            ·
              by_cases h3838 : n < 3838
              ·
                have hc := useBlock block3790 (n - 3790) (by change n - 3790 < 48; omega)
                rwa [show 3790 + (n - 3790) = n by omega] at hc
              ·
                have hc := useBlock block3838 (n - 3838) (by change n - 3838 < 48; omega)
                rwa [show 3838 + (n - 3838) = n by omega] at hc
          ·
            by_cases h3934 : n < 3934
            ·
              have hc := useBlock block3886 (n - 3886) (by change n - 3886 < 48; omega)
              rwa [show 3886 + (n - 3886) = n by omega] at hc
            ·
              by_cases h3982 : n < 3982
              ·
                have hc := useBlock block3934 (n - 3934) (by change n - 3934 < 48; omega)
                rwa [show 3934 + (n - 3934) = n by omega] at hc
              ·
                have hc := useBlock block3982 (n - 3982) (by change n - 3982 < 48; omega)
                rwa [show 3982 + (n - 3982) = n by omega] at hc
    ·
      by_cases h4510 : n < 4510
      ·
        by_cases h4270 : n < 4270
        ·
          by_cases h4126 : n < 4126
          ·
            by_cases h4078 : n < 4078
            ·
              have hc := useBlock block4030 (n - 4030) (by change n - 4030 < 48; omega)
              rwa [show 4030 + (n - 4030) = n by omega] at hc
            ·
              have hc := useBlock block4078 (n - 4078) (by change n - 4078 < 48; omega)
              rwa [show 4078 + (n - 4078) = n by omega] at hc
          ·
            by_cases h4174 : n < 4174
            ·
              have hc := useBlock block4126 (n - 4126) (by change n - 4126 < 48; omega)
              rwa [show 4126 + (n - 4126) = n by omega] at hc
            ·
              by_cases h4222 : n < 4222
              ·
                have hc := useBlock block4174 (n - 4174) (by change n - 4174 < 48; omega)
                rwa [show 4174 + (n - 4174) = n by omega] at hc
              ·
                have hc := useBlock block4222 (n - 4222) (by change n - 4222 < 48; omega)
                rwa [show 4222 + (n - 4222) = n by omega] at hc
        ·
          by_cases h4366 : n < 4366
          ·
            by_cases h4318 : n < 4318
            ·
              have hc := useBlock block4270 (n - 4270) (by change n - 4270 < 48; omega)
              rwa [show 4270 + (n - 4270) = n by omega] at hc
            ·
              have hc := useBlock block4318 (n - 4318) (by change n - 4318 < 48; omega)
              rwa [show 4318 + (n - 4318) = n by omega] at hc
          ·
            by_cases h4414 : n < 4414
            ·
              have hc := useBlock block4366 (n - 4366) (by change n - 4366 < 48; omega)
              rwa [show 4366 + (n - 4366) = n by omega] at hc
            ·
              by_cases h4462 : n < 4462
              ·
                have hc := useBlock block4414 (n - 4414) (by change n - 4414 < 48; omega)
                rwa [show 4414 + (n - 4414) = n by omega] at hc
              ·
                have hc := useBlock block4462 (n - 4462) (by change n - 4462 < 48; omega)
                rwa [show 4462 + (n - 4462) = n by omega] at hc
      ·
        by_cases h4750 : n < 4750
        ·
          by_cases h4606 : n < 4606
          ·
            by_cases h4558 : n < 4558
            ·
              have hc := useBlock block4510 (n - 4510) (by change n - 4510 < 48; omega)
              rwa [show 4510 + (n - 4510) = n by omega] at hc
            ·
              have hc := useBlock block4558 (n - 4558) (by change n - 4558 < 48; omega)
              rwa [show 4558 + (n - 4558) = n by omega] at hc
          ·
            by_cases h4654 : n < 4654
            ·
              have hc := useBlock block4606 (n - 4606) (by change n - 4606 < 48; omega)
              rwa [show 4606 + (n - 4606) = n by omega] at hc
            ·
              by_cases h4702 : n < 4702
              ·
                have hc := useBlock block4654 (n - 4654) (by change n - 4654 < 48; omega)
                rwa [show 4654 + (n - 4654) = n by omega] at hc
              ·
                have hc := useBlock block4702 (n - 4702) (by change n - 4702 < 48; omega)
                rwa [show 4702 + (n - 4702) = n by omega] at hc
        ·
          by_cases h4894 : n < 4894
          ·
            by_cases h4798 : n < 4798
            ·
              have hc := useBlock block4750 (n - 4750) (by change n - 4750 < 48; omega)
              rwa [show 4750 + (n - 4750) = n by omega] at hc
            ·
              by_cases h4846 : n < 4846
              ·
                have hc := useBlock block4798 (n - 4798) (by change n - 4798 < 48; omega)
                rwa [show 4798 + (n - 4798) = n by omega] at hc
              ·
                have hc := useBlock block4846 (n - 4846) (by change n - 4846 < 48; omega)
                rwa [show 4846 + (n - 4846) = n by omega] at hc
          ·
            by_cases h4942 : n < 4942
            ·
              have hc := useBlock block4894 (n - 4894) (by change n - 4894 < 48; omega)
              rwa [show 4894 + (n - 4894) = n by omega] at hc
            ·
              by_cases h4990 : n < 4990
              ·
                have hc := useBlock block4942 (n - 4942) (by change n - 4942 < 48; omega)
                rwa [show 4942 + (n - 4942) = n by omega] at hc
              ·
                have hc := useBlock block4990 (n - 4990) (by change n - 4990 < 11; omega)
                rwa [show 4990 + (n - 4990) = n by omega] at hc

end OMA.A219025Window

theorem OMA.solution : OMA.R_oeis_a219025_R1_H2_R1.H1 :=
  OMA.A219025Window.solve
