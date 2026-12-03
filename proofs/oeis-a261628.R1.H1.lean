import OMAReductions.R_oeis_a261628_R1

-- Target from reductions/oeis-a261628.R1.lean (Apache-2.0).
-- The tables below give one prime witness for each consecutive integer, starting at seven.
open OMA.S_oeis_a261628

private def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt - 1)).all (fun m ↦ n % m != 0)

private theorem primeCheck_sound {n : ℕ} (h : primeCheck n = true) : n.Prime := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm hmn hd ↦ ?_⟩
  have hmem : m ∈ List.range' 2 (n.sqrt - 1) := by
    simp only [List.mem_range'_1]
    omega
  simpa [Nat.mod_eq_zero_of_dvd hd] using h.2 m hmem

-- Taking logarithms gives level n times log 2 at most three times log (5 * n).
private def level (n : ℕ) := ((5 * n) ^ 3).log2

private def row (n p : ℕ) : Bool :=
  let d := p * np n - 1
  primeCheck p && primeCheck (n - d) && primeCheck (n + d) &&
    decide ((300 * p) ^ 2 < 2 * n * (69 * level n) ^ 2)

private def rows (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => row n p && rows (n + 1) ps

private def Covers (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b → ∃ p, row n p = true

private theorem coverBlock (a b : ℕ) (ps : List ℕ)
    (endpt : a + ps.length = b) (h : rows a ps = true) : Covers a b := by
  subst b
  induction ps generalizing a with
  | nil => intro n h₁ h₂; simp at h₂; omega
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
    intro n hlo hhi
    by_cases hn : n = a
    · exact hn ▸ ⟨p, hp⟩
    · exact ih (a + 1) ht n (by omega) (by simp at hhi; omega)

private theorem joinBlocks {a b c : ℕ} (l : Covers a b) (r : Covers b c) : Covers a c := by
  intro n ha hc
  by_cases hb : n < b
  · exact l n ha hb
  · exact r n (by omega) hc

private theorem block7 : Covers 7 71 := by
  let ps : List ℕ := [
    5, 2, 3, 2, 7, 3, 7, 2, 3, 2, 7, 3, 13, 2, 3, 5,
    7, 3, 7, 2, 5, 5, 13, 7, 13, 5, 5, 2, 7, 3, 7, 5,
    3, 2, 13, 3, 31, 2, 3, 17, 7, 3, 13, 2, 11, 5, 7, 7,
    13, 2, 5, 11, 13, 7, 19, 5, 5, 2, 7, 3, 7, 11, 3, 2]
  exact coverBlock 7 71 ps (by decide) (by decide +kernel)

private theorem block71 : Covers 71 135 := by
  let ps : List ℕ := [
    13, 13, 7, 17, 5, 2, 7, 3, 19, 5, 3, 11, 31, 3, 13, 2,
    17, 5, 19, 19, 13, 5, 5, 17, 7, 7, 31, 5, 3, 2, 13, 3,
    7, 2, 3, 2, 7, 3, 31, 2, 3, 23, 61, 7, 13, 17, 11, 5,
    13, 19, 19, 5, 17, 29, 13, 7, 31, 11, 3, 11, 19, 3, 7, 2]
  exact coverBlock 71 135 ps (by decide) (by decide +kernel)

private theorem block135 : Covers 135 199 := by
  let ps : List ℕ := [
    5, 29, 31, 13, 13, 5, 11, 41, 7, 3, 7, 17, 11, 5, 19, 7,
    13, 11, 5, 2, 19, 13, 7, 5, 23, 2, 13, 3, 37, 17, 3, 29,
    31, 3, 13, 2, 23, 5, 7, 13, 19, 2, 5, 11, 13, 7, 19, 5,
    11, 23, 7, 3, 7, 5, 11, 5, 43, 43, 31, 2, 3, 2, 31, 13]
  exact coverBlock 135 199 ps (by decide) (by decide +kernel)

private theorem block199 : Covers 199 263 := by
  let ps : List ℕ := [
    43, 17, 11, 5, 31, 13, 7, 17, 17, 53, 19, 7, 13, 11, 17, 29,
    19, 13, 7, 11, 23, 5, 31, 43, 61, 17, 3, 2, 31, 3, 79, 2,
    3, 5, 7, 3, 7, 2, 5, 23, 13, 37, 31, 5, 71, 17, 7, 3,
    37, 5, 23, 11, 13, 13, 31, 2, 17, 29, 7, 13, 19, 2, 11, 11]
  exact coverBlock 199 263 ps (by decide) (by decide +kernel)

private theorem block263 : Covers 263 327 := by
  let ps : List ℕ := [
    7, 7, 43, 2, 5, 23, 13, 7, 43, 5, 5, 2, 7, 3, 7, 41,
    3, 2, 13, 13, 127, 17, 23, 23, 7, 3, 19, 11, 23, 11, 61, 7,
    13, 29, 17, 71, 19, 19, 31, 5, 11, 17, 13, 13, 31, 23, 3, 2,
    43, 3, 37, 2, 3, 17, 37, 31, 13, 41, 11, 5, 31, 7, 13, 17]
  exact coverBlock 263 327 ps (by decide) (by decide +kernel)

private theorem block327 : Covers 327 391 := by
  let ps : List ℕ := [
    11, 11, 19, 19, 19, 11, 17, 2, 19, 37, 31, 11, 29, 5, 61, 3,
    7, 53, 29, 17, 37, 43, 19, 2, 3, 11, 7, 3, 19, 2, 11, 5,
    43, 7, 13, 41, 5, 17, 19, 7, 31, 11, 11, 2, 13, 13, 7, 29,
    23, 2, 67, 3, 31, 11, 3, 53, 37, 3, 13, 2, 71, 5, 31, 37]
  exact coverBlock 327 391 ps (by decide) (by decide +kernel)

private theorem block391 : Covers 391 455 := by
  let ps : List ℕ := [
    19, 5, 5, 23, 7, 7, 61, 23, 3, 11, 19, 43, 7, 23, 5, 17,
    61, 13, 13, 5, 11, 23, 31, 3, 7, 17, 17, 11, 31, 19, 13, 11,
    41, 59, 7, 3, 7, 41, 11, 5, 13, 151, 67, 17, 5, 2, 7, 3,
    19, 5, 3, 11, 61, 3, 13, 2, 17, 5, 19, 79, 13, 5, 5, 17]
  exact coverBlock 391 455 ps (by decide) (by decide +kernel)

private theorem block455 : Covers 455 519 := by
  let ps : List ℕ := [
    7, 73, 151, 5, 3, 2, 19, 3, 151, 2, 3, 17, 37, 103, 31, 5,
    29, 53, 7, 7, 13, 17, 11, 11, 13, 31, 19, 11, 5, 59, 7, 19,
    157, 11, 3, 17, 13, 181, 7, 47, 5, 59, 7, 73, 43, 5, 3, 23,
    61, 3, 19, 2, 17, 101, 61, 31, 13, 5, 11, 29, 7, 13, 31, 83]
  exact coverBlock 455 519 ps (by decide) (by decide +kernel)

private theorem block519 : Covers 519 583 := by
  let ps : List ℕ := [
    29, 11, 43, 61, 151, 17, 17, 47, 37, 43, 43, 107, 11, 5, 31, 7,
    13, 17, 71, 41, 19, 19, 79, 11, 101, 2, 43, 13, 61, 23, 29, 47,
    43, 3, 67, 17, 47, 29, 37, 151, 13, 2, 41, 83, 7, 73, 43, 2,
    5, 23, 79, 31, 31, 41, 5, 2, 13, 43, 31, 5, 23, 17, 13, 3]
  exact coverBlock 519 583 ps (by decide) (by decide +kernel)

private theorem block583 : Covers 583 647 := by
  let ps : List ℕ := [
    37, 47, 17, 23, 31, 13, 13, 2, 23, 11, 7, 13, 19, 2, 5, 11,
    43, 7, 31, 23, 5, 2, 13, 7, 7, 5, 11, 2, 43, 3, 7, 23,
    3, 2, 31, 13, 13, 11, 23, 5, 31, 19, 7, 17, 107, 41, 13, 7,
    13, 23, 41, 29, 19, 3, 7, 11, 23, 11, 43, 43, 31, 2, 3, 23]
  exact coverBlock 583 647 ps (by decide) (by decide +kernel)

private theorem block647 : Covers 647 711 := by
  let ps : List ℕ := [
    7, 3, 43, 2, 11, 5, 7, 19, 37, 2, 5, 41, 19, 7, 31, 11,
    11, 23, 13, 13, 7, 5, 23, 29, 13, 43, 61, 83, 3, 17, 211, 3,
    61, 2, 29, 5, 37, 13, 43, 17, 5, 23, 13, 19, 19, 5, 17, 17,
    79, 3, 37, 11, 41, 5, 19, 13, 31, 29, 5, 17, 67, 13, 19, 5]
  exact coverBlock 647 711 ps (by decide) (by decide +kernel)

private theorem block711 : Covers 711 775 := by
  let ps : List ℕ := [
    29, 11, 31, 3, 43, 29, 17, 5, 43, 19, 13, 11, 5, 17, 73, 13,
    97, 23, 11, 2, 13, 73, 7, 47, 17, 2, 37, 3, 13, 11, 3, 5,
    67, 13, 7, 47, 5, 5, 73, 37, 19, 5, 71, 2, 73, 3, 31, 41,
    3, 5, 61, 31, 7, 23, 5, 29, 7, 43, 19, 47, 3, 41, 157, 7]
  exact coverBlock 711 775 ps (by decide) (by decide +kernel)

private theorem block775 : Covers 775 839 := by
  let ps : List ℕ := [
    37, 17, 101, 5, 19, 109, 31, 41, 41, 23, 13, 13, 37, 71, 71, 11,
    19, 3, 37, 17, 113, 29, 151, 13, 13, 29, 29, 131, 7, 103, 19, 17,
    47, 11, 13, 7, 43, 83, 17, 23, 7, 3, 7, 5, 11, 5, 61, 31,
    37, 2, 3, 2, 31, 163, 79, 5, 23, 11, 7, 3, 103, 47, 17, 41]
  exact coverBlock 775 839 ps (by decide) (by decide +kernel)

private theorem block839 : Covers 839 903 := by
  let ps : List ℕ := [
    19, 7, 13, 11, 17, 17, 19, 19, 37, 5, 11, 59, 13, 13, 31, 17,
    3, 2, 31, 3, 109, 2, 3, 53, 67, 73, 13, 23, 11, 5, 13, 7,
    13, 5, 11, 23, 13, 67, 277, 53, 3, 2, 61, 3, 127, 2, 3, 17,
    61, 73, 31, 41, 29, 53, 37, 7, 13, 17, 11, 11, 13, 19, 19, 23]
  exact coverBlock 839 903 ps (by decide) (by decide +kernel)

private theorem block903 : Covers 903 967 := by
  let ps : List ℕ := [
    17, 47, 43, 43, 31, 11, 3, 29, 31, 13, 7, 17, 5, 47, 31, 61,
    151, 5, 101, 23, 61, 3, 43, 23, 41, 5, 19, 61, 79, 11, 5, 29,
    7, 37, 31, 5, 3, 29, 13, 3, 67, 2, 89, 47, 7, 31, 43, 2,
    41, 23, 67, 7, 37, 47, 11, 41, 13, 37, 79, 5, 101, 23, 13, 13]
  exact coverBlock 903 967 ps (by decide) (by decide +kernel)

private theorem block967 : Covers 967 1031 := by
  let ps : List ℕ := [
    31, 41, 3, 47, 43, 3, 37, 2, 23, 29, 7, 151, 13, 2, 11, 53,
    31, 7, 67, 17, 5, 11, 43, 31, 73, 11, 17, 2, 19, 7, 241, 11,
    23, 5, 19, 31, 7, 29, 29, 137, 97, 13, 13, 41, 3, 11, 37, 3,
    7, 2, 5, 11, 43, 37, 13, 5, 11, 53, 7, 3, 7, 41, 11, 5]
  exact coverBlock 967 1031 ps (by decide) (by decide +kernel)

private theorem block1031 : Covers 1031 1095 := by
  let ps : List ℕ := [
    19, 31, 37, 29, 5, 2, 61, 13, 31, 5, 11, 5, 61, 3, 7, 53,
    17, 41, 103, 19, 13, 71, 41, 17, 7, 3, 7, 23, 11, 5, 31, 181,
    31, 17, 5, 2, 37, 43, 19, 11, 23, 11, 211, 7, 13, 53, 17, 5,
    19, 67, 13, 11, 71, 17, 67, 19, 37, 53, 3, 2, 61, 3, 31, 2]
  exact coverBlock 1031 1095 ps (by decide) (by decide +kernel)

private theorem block1095 : Covers 1095 1159 := by
  let ps : List ℕ := [
    3, 17, 7, 3, 31, 2, 53, 113, 7, 7, 13, 2, 11, 11, 79, 7,
    19, 41, 5, 59, 67, 7, 97, 53, 11, 2, 31, 151, 7, 47, 29, 2,
    37, 13, 43, 11, 23, 41, 31, 19, 19, 23, 167, 71, 43, 79, 13, 23,
    257, 29, 37, 43, 151, 23, 53, 11, 43, 31, 61, 53, 47, 47, 7, 3]
  exact coverBlock 1095 1159 ps (by decide) (by decide +kernel)

private theorem block1159 : Covers 1159 1223 := by
  let ps : List ℕ := [
    43, 29, 11, 5, 61, 37, 37, 29, 5, 23, 19, 31, 43, 5, 227, 29,
    13, 3, 61, 41, 71, 29, 79, 61, 31, 2, 137, 47, 7, 13, 61, 2,
    11, 11, 31, 43, 43, 17, 5, 41, 19, 7, 31, 11, 11, 17, 13, 13,
    7, 11, 23, 41, 19, 13, 277, 53, 3, 83, 67, 3, 19, 2, 29, 5]
  exact coverBlock 1159 1223 ps (by decide) (by decide +kernel)

private theorem block1223 : Covers 1223 1287 := by
  let ps : List ℕ := [
    7, 37, 13, 2, 5, 131, 79, 109, 19, 23, 5, 2, 43, 7, 67, 11,
    11, 5, 19, 31, 7, 29, 53, 17, 31, 151, 79, 17, 29, 101, 31, 3,
    43, 17, 41, 11, 31, 19, 31, 23, 41, 17, 37, 19, 31, 5, 11, 11,
    13, 163, 151, 23, 17, 23, 97, 151, 43, 2, 3, 23, 7, 3, 7, 2]
  exact coverBlock 1223 1287 ps (by decide) (by decide +kernel)

private theorem block1287 : Covers 1287 1351 := by
  let ps : List ℕ := [
    5, 5, 13, 7, 13, 5, 5, 2, 7, 3, 7, 5, 3, 2, 19, 3,
    151, 2, 3, 47, 127, 61, 13, 5, 11, 5, 7, 7, 13, 29, 11, 41,
    43, 31, 109, 23, 5, 2, 37, 67, 97, 23, 53, 47, 31, 181, 97, 17,
    47, 23, 31, 31, 43, 11, 41, 53, 67, 19, 109, 83, 197, 131, 61, 37]
  exact coverBlock 1287 1351 ps (by decide) (by decide +kernel)

private theorem block1351 : Covers 1351 1415 := by
  let ps : List ℕ := [
    31, 101, 47, 53, 73, 37, 67, 41, 41, 149, 73, 31, 37, 2, 59, 59,
    7, 31, 79, 2, 11, 41, 67, 37, 73, 29, 5, 41, 61, 37, 79, 53,
    17, 53, 67, 7, 61, 11, 71, 5, 19, 103, 67, 17, 29, 47, 31, 13,
    73, 17, 29, 11, 31, 3, 79, 17, 41, 41, 43, 19, 13, 113, 41, 17]
  exact coverBlock 1351 1415 ps (by decide) (by decide +kernel)

private theorem block1415 : Covers 1415 1479 := by
  let ps : List ℕ := [
    97, 67, 37, 5, 11, 167, 13, 31, 127, 29, 3, 2, 61, 3, 31, 2,
    3, 131, 7, 3, 13, 2, 11, 5, 13, 7, 13, 5, 5, 23, 7, 7,
    151, 83, 3, 2, 43, 73, 7, 23, 5, 2, 31, 13, 13, 11, 11, 5,
    31, 13, 7, 17, 17, 11, 19, 31, 13, 11, 107, 47, 37, 3, 7, 23]
  exact coverBlock 1415 1479 ps (by decide) (by decide +kernel)

private theorem block1479 : Covers 1479 1543 := by
  let ps : List ℕ := [
    53, 5, 31, 151, 61, 2, 3, 2, 7, 3, 43, 2, 3, 83, 7, 3,
    37, 2, 47, 23, 13, 97, 31, 5, 197, 23, 7, 13, 37, 101, 23, 11,
    13, 43, 31, 53, 17, 17, 7, 13, 31, 17, 11, 71, 31, 13, 43, 17,
    5, 41, 31, 19, 79, 11, 11, 23, 37, 7, 7, 23, 29, 5, 19, 163]
  exact coverBlock 1479 1543 ps (by decide) (by decide +kernel)

private theorem block1543 : Covers 1543 1607 := by
  let ps : List ℕ := [
    241, 29, 23, 2, 37, 3, 19, 29, 3, 53, 31, 3, 13, 2, 71, 5,
    61, 19, 19, 5, 5, 17, 7, 7, 97, 23, 3, 281, 13, 43, 7, 47,
    5, 17, 7, 43, 31, 11, 3, 101, 31, 7, 37, 17, 107, 5, 19, 19,
    103, 5, 71, 53, 13, 7, 31, 113, 3, 11, 19, 3, 7, 2, 5, 29]
  exact coverBlock 1543 1607 ps (by decide) (by decide +kernel)

private theorem block1607 : Covers 1607 1671 := by
  let ps : List ℕ := [
    7, 43, 13, 2, 3, 23, 7, 3, 7, 2, 5, 5, 19, 19, 43, 401,
    5, 2, 13, 37, 31, 5, 29, 17, 79, 3, 37, 17, 23, 29, 31, 13,
    19, 29, 23, 11, 271, 13, 19, 83, 11, 11, 139, 7, 43, 23, 17, 23,
    43, 19, 37, 83, 41, 2, 61, 3, 7, 23, 3, 2, 31, 43, 73, 59]
  exact coverBlock 1607 1671 ps (by decide) (by decide +kernel)

private theorem block1671 : Covers 1671 1735 := by
  let ps : List ℕ := [
    53, 53, 37, 37, 19, 29, 71, 11, 43, 7, 13, 191, 17, 29, 103, 37,
    61, 11, 53, 17, 181, 43, 31, 47, 3, 2, 127, 31, 43, 17, 83, 23,
    7, 3, 37, 53, 41, 23, 13, 7, 13, 101, 47, 23, 7, 73, 61, 53,
    23, 11, 13, 13, 31, 83, 17, 17, 7, 3, 31, 47, 11, 5, 181, 7]
  exact coverBlock 1671 1735 ps (by decide) (by decide +kernel)

private theorem block1735 : Covers 1735 1799 := by
  let ps : List ℕ := [
    13, 83, 5, 23, 73, 61, 19, 23, 11, 2, 79, 7, 7, 71, 29, 2,
    139, 151, 7, 17, 23, 2, 151, 13, 19, 71, 29, 11, 127, 127, 13, 23,
    101, 5, 103, 31, 13, 53, 107, 53, 139, 79, 157, 23, 83, 2, 199, 3,
    7, 59, 3, 2, 277, 103, 13, 29, 71, 5, 97, 37, 7, 89, 191, 101]
  exact coverBlock 1735 1799 ps (by decide) (by decide +kernel)

private theorem block1799 : Covers 1799 1863 := by
  let ps : List ℕ := [
    13, 67, 61, 53, 71, 29, 19, 3, 61, 71, 23, 11, 79, 103, 61, 47,
    179, 29, 7, 163, 43, 131, 11, 23, 127, 19, 37, 53, 5, 23, 19, 61,
    31, 23, 47, 17, 13, 13, 37, 71, 29, 47, 31, 73, 151, 17, 23, 53,
    61, 13, 19, 107, 29, 11, 421, 67, 79, 17, 11, 431, 13, 7, 73, 71]
  exact coverBlock 1799 1863 ps (by decide) (by decide +kernel)

private theorem block1863 : Covers 1863 1927 := by
  let ps : List ℕ := [
    17, 2, 43, 3, 7, 11, 3, 2, 61, 3, 7, 2, 3, 2, 31, 163,
    139, 5, 71, 53, 7, 3, 103, 89, 101, 53, 13, 97, 61, 11, 107, 47,
    7, 163, 37, 5, 53, 17, 13, 151, 31, 2, 29, 23, 7, 43, 43, 2,
    23, 41, 37, 19, 37, 149, 17, 83, 13, 7, 163, 5, 11, 47, 79, 13]
  exact coverBlock 1863 1927 ps (by decide) (by decide +kernel)

private theorem block1927 : Covers 1927 1991 := by
  let ps : List ℕ := [
    61, 11, 23, 29, 19, 31, 61, 23, 59, 29, 37, 31, 61, 5, 11, 5,
    31, 37, 67, 17, 41, 41, 79, 19, 79, 11, 41, 89, 43, 67, 97, 23,
    29, 47, 13, 163, 31, 17, 53, 17, 37, 31, 19, 29, 23, 11, 67, 13,
    43, 2, 107, 53, 103, 37, 31, 41, 5, 17, 13, 7, 127, 5, 11, 2]
  exact coverBlock 1927 1991 ps (by decide) (by decide +kernel)

private theorem block1991 : Covers 1991 2055 := by
  let ps : List ℕ := [
    13, 3, 7, 23, 3, 2, 67, 3, 13, 2, 3, 5, 97, 13, 7, 17,
    5, 5, 31, 61, 19, 71, 17, 2, 13, 7, 67, 11, 71, 5, 19, 3,
    7, 23, 29, 113, 127, 13, 151, 17, 53, 11, 7, 3, 19, 17, 107, 23,
    43, 7, 13, 23, 41, 23, 19, 67, 37, 11, 173, 17, 13, 193, 37, 29]
  exact coverBlock 1991 2055 ps (by decide) (by decide +kernel)

private theorem block2055 : Covers 2055 2119 := by
  let ps : List ℕ := [
    29, 29, 31, 3, 31, 11, 23, 563, 37, 13, 67, 2, 71, 101, 31, 37,
    19, 5, 11, 29, 7, 7, 61, 5, 11, 41, 19, 103, 31, 2, 3, 2,
    157, 13, 73, 5, 23, 173, 7, 3, 43, 17, 17, 23, 13, 7, 13, 53,
    41, 59, 7, 13, 97, 11, 23, 11, 31, 13, 31, 113, 17, 53, 37, 61]
  exact coverBlock 2055 2119 ps (by decide) (by decide +kernel)

private theorem block2119 : Covers 2119 2183 := by
  let ps : List ℕ := [
    103, 5, 11, 5, 151, 7, 13, 107, 17, 71, 181, 79, 139, 11, 5, 2,
    7, 3, 7, 131, 3, 2, 13, 31, 61, 83, 17, 17, 7, 3, 13, 101,
    11, 5, 157, 13, 67, 29, 5, 11, 79, 31, 19, 41, 431, 89, 79, 7,
    37, 53, 71, 5, 43, 151, 31, 17, 47, 23, 37, 13, 43, 47, 41, 11]
  exact coverBlock 2119 2183 ps (by decide) (by decide +kernel)

private theorem block2183 : Covers 2183 2247 := by
  let ps : List ℕ := [
    31, 43, 97, 29, 101, 53, 79, 31, 13, 41, 191, 29, 43, 43, 181, 23,
    71, 11, 73, 151, 67, 47, 3, 23, 67, 3, 31, 2, 59, 5, 61, 37,
    37, 59, 5, 83, 79, 61, 19, 113, 17, 23, 13, 7, 67, 83, 23, 5,
    79, 73, 151, 53, 107, 17, 31, 613, 103, 2, 3, 53, 31, 19, 7, 47]
  exact coverBlock 2183 2247 ps (by decide) (by decide +kernel)

private theorem block2247 : Covers 2247 2311 := by
  let ps : List ℕ := [
    5, 23, 109, 19, 31, 23, 17, 17, 13, 7, 37, 281, 23, 5, 151, 13,
    127, 89, 23, 23, 31, 13, 19, 2, 3, 11, 37, 19, 7, 17, 5, 5,
    73, 7, 13, 71, 11, 2, 13, 109, 7, 11, 23, 2, 19, 3, 181, 29,
    3, 23, 61, 43, 13, 17, 89, 5, 7, 19, 37, 17, 41, 83, 43, 19]
  exact coverBlock 2247 2311 ps (by decide) (by decide +kernel)

private theorem block2311 : Covers 2311 2375 := by
  let ps : List ℕ := [
    31, 23, 71, 17, 19, 37, 31, 11, 23, 59, 13, 13, 181, 29, 17, 23,
    31, 31, 19, 11, 59, 23, 61, 19, 43, 2, 5, 23, 43, 67, 31, 5,
    5, 2, 7, 3, 37, 5, 3, 149, 43, 3, 151, 2, 17, 59, 61, 13,
    13, 11, 11, 11, 31, 7, 19, 17, 11, 11, 13, 7, 103, 11, 17, 2]
  exact coverBlock 2311 2375 ps (by decide) (by decide +kernel)

private theorem block2375 : Covers 2375 2439 := by
  let ps : List ℕ := [
    19, 3, 7, 11, 3, 2, 31, 43, 7, 17, 5, 2, 7, 3, 79, 5,
    3, 23, 151, 3, 109, 2, 41, 53, 19, 79, 151, 5, 71, 17, 7, 67,
    31, 5, 29, 71, 13, 31, 127, 2, 23, 53, 7, 43, 139, 2, 83, 23,
    127, 7, 43, 17, 11, 23, 13, 19, 43, 5, 41, 107, 13, 19, 67, 11]
  exact coverBlock 2375 2439 ps (by decide) (by decide +kernel)

private theorem block2439 : Covers 2439 2503 := by
  let ps : List ℕ := [
    3, 179, 19, 3, 61, 2, 23, 29, 31, 13, 73, 5, 53, 53, 7, 7,
    19, 173, 11, 41, 19, 7, 79, 41, 5, 47, 67, 37, 127, 5, 53, 2,
    61, 3, 331, 29, 3, 137, 67, 31, 43, 71, 23, 101, 61, 19, 19, 23,
    71, 53, 43, 7, 103, 71, 47, 29, 37, 127, 61, 41, 23, 59, 43, 73]
  exact coverBlock 2439 2503 ps (by decide) (by decide +kernel)

private theorem block2503 : Covers 2503 2567 := by
  let ps : List ℕ := [
    37, 23, 47, 17, 127, 43, 43, 17, 173, 5, 37, 19, 43, 47, 41, 71,
    61, 37, 19, 71, 167, 137, 67, 3, 151, 41, 89, 5, 181, 43, 61, 29,
    5, 149, 7, 61, 19, 5, 3, 53, 67, 3, 7, 2, 5, 5, 73, 67,
    163, 53, 5, 2, 79, 67, 37, 71, 101, 29, 19, 43, 97, 83, 107, 47]
  exact coverBlock 2503 2567 ps (by decide) (by decide +kernel)

private theorem block2567 : Covers 2567 2631 := by
  let ps : List ℕ := [
    127, 13, 103, 11, 23, 11, 127, 67, 19, 17, 101, 53, 31, 19, 79, 53,
    107, 17, 7, 73, 31, 23, 59, 59, 43, 163, 127, 59, 53, 47, 67, 61,
    61, 5, 59, 23, 61, 7, 13, 29, 191, 53, 79, 31, 61, 11, 5, 29,
    7, 37, 61, 101, 3, 167, 13, 73, 67, 17, 47, 17, 7, 43, 79, 41]
  exact coverBlock 2567 2631 ps (by decide) (by decide +kernel)

private theorem block2631 : Covers 2631 2695 := by
  let ps : List ℕ := [
    41, 41, 157, 7, 43, 29, 47, 11, 19, 97, 331, 11, 311, 53, 13, 7,
    31, 53, 29, 17, 43, 3, 7, 17, 23, 173, 37, 13, 13, 2, 3, 23,
    31, 43, 7, 17, 5, 5, 61, 7, 13, 41, 11, 2, 13, 7, 7, 11,
    71, 2, 19, 3, 7, 47, 3, 2, 67, 3, 19, 2, 3, 11, 7, 3]
  exact coverBlock 2631 2695 ps (by decide) (by decide +kernel)

private theorem block2695 : Covers 2695 2759 := by
  let ps : List ℕ := [
    13, 2, 11, 5, 13, 7, 13, 5, 5, 23, 7, 7, 61, 11, 3, 2,
    19, 61, 7, 53, 5, 2, 61, 43, 13, 5, 11, 5, 31, 3, 7, 47,
    41, 11, 73, 19, 19, 11, 71, 29, 7, 3, 31, 41, 11, 5, 13, 163,
    61, 17, 5, 29, 7, 43, 19, 47, 3, 23, 67, 7, 37, 23, 47, 5]
  exact coverBlock 2695 2759 ps (by decide) (by decide +kernel)

private theorem block2759 : Covers 2759 2823 := by
  let ps : List ℕ := [
    19, 37, 31, 71, 71, 17, 13, 13, 37, 281, 29, 11, 19, 3, 61, 23,
    23, 29, 67, 13, 13, 41, 53, 53, 7, 37, 19, 17, 11, 293, 13, 7,
    43, 53, 5, 2, 7, 3, 7, 11, 3, 2, 61, 181, 367, 47, 29, 107,
    31, 73, 43, 5, 23, 11, 127, 19, 19, 113, 17, 101, 19, 67, 31, 11]
  exact coverBlock 2759 2823 ps (by decide) (by decide +kernel)

private theorem block2823 : Covers 2823 2887 := by
  let ps : List ℕ := [
    131, 17, 37, 13, 31, 5, 29, 71, 13, 61, 277, 23, 3, 59, 61, 3,
    163, 2, 113, 5, 67, 79, 13, 29, 5, 101, 13, 61, 103, 5, 101, 2,
    103, 3, 61, 11, 3, 29, 19, 13, 157, 23, 23, 197, 31, 223, 19, 5,
    83, 41, 31, 7, 43, 17, 41, 101, 19, 19, 199, 11, 5, 17, 43, 43]
  exact coverBlock 2823 2887 ps (by decide) (by decide +kernel)

private theorem block2887 : Covers 2887 2951 := by
  let ps : List ℕ := [
    31, 5, 29, 89, 13, 3, 61, 17, 59, 53, 61, 61, 103, 2, 101, 281,
    7, 103, 157, 2, 11, 71, 31, 79, 61, 113, 5, 29, 13, 19, 151, 5,
    83, 17, 19, 3, 127, 23, 29, 47, 31, 13, 43, 17, 23, 191, 7, 19,
    19, 17, 101, 41, 31, 7, 109, 41, 107, 29, 19, 109, 241, 5, 23, 59]
  exact coverBlock 2887 2951 ps (by decide) (by decide +kernel)

private theorem block2951 : Covers 2951 3001 := by
  let ps : List ℕ := [
    13, 181, 67, 23, 3, 53, 181, 3, 43, 2, 59, 5, 7, 19, 199, 2,
    5, 41, 31, 97, 139, 281, 47, 149, 37, 37, 61, 11, 23, 137, 19, 43,
    67, 29, 17, 17, 151, 31, 73, 11, 29, 113, 31, 13, 43, 47, 41, 41,
    43, 19]
  exact coverBlock 2951 3001 ps (by decide) (by decide +kernel)

private theorem allBlocks : Covers 7 3001 :=
  (joinBlocks
    (joinBlocks
      (joinBlocks
        (joinBlocks
          (joinBlocks block7 block71)
          (joinBlocks block135 (joinBlocks block199 block263)))
        (joinBlocks
          (joinBlocks block327 (joinBlocks block391 block455))
          (joinBlocks block519 (joinBlocks block583 block647))))
      (joinBlocks
        (joinBlocks
          (joinBlocks block711 (joinBlocks block775 block839))
          (joinBlocks block903 (joinBlocks block967 block1031)))
        (joinBlocks
          (joinBlocks block1095 (joinBlocks block1159 block1223))
          (joinBlocks block1287 (joinBlocks block1351 block1415)))))
    (joinBlocks
      (joinBlocks
        (joinBlocks
          (joinBlocks block1479 (joinBlocks block1543 block1607))
          (joinBlocks block1671 (joinBlocks block1735 block1799)))
        (joinBlocks
          (joinBlocks block1863 (joinBlocks block1927 block1991))
          (joinBlocks block2055 (joinBlocks block2119 block2183))))
      (joinBlocks
        (joinBlocks
          (joinBlocks block2247 (joinBlocks block2311 block2375))
          (joinBlocks block2439 (joinBlocks block2503 block2567)))
        (joinBlocks
          (joinBlocks block2631 (joinBlocks block2695 block2759))
          (joinBlocks block2823 (joinBlocks block2887 block2951))))))

private theorem bound {p n : ℕ} (hn : 6 < n)
    (h : (300 * p) ^ 2 < 2 * n * (69 * level n) ^ 2) :
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) := by
  have hp : 0 < (5 * n : ℕ) ^ 3 := by positivity
  have hpow : (2 : ℝ) ^ level n ≤ (5 * (n : ℝ)) ^ 3 := by
    exact_mod_cast Nat.log2_self_le hp.ne'
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  have hk : 0 ≤ (level n : ℝ) := by positivity
  have hlog : 69 * (level n : ℝ) ≤ 300 * Real.log (5 * n) := by
    have hbase : (69 : ℝ) / 100 ≤ Real.log 2 :=
      le_trans (by norm_num) Real.log_two_gt_d9.le
    have hscale := (mul_le_mul_of_nonneg_left hbase hk).trans hl
    push_cast at hscale
    linarith only [hscale]
  have hs := Real.sq_sqrt (show 0 ≤ (2 * n : ℝ) by positivity)
  have hcast : (300 * (p : ℝ)) ^ 2 < 2 * n * (69 * (level n : ℝ)) ^ 2 := by
    exact_mod_cast h
  rw [← hs, ← mul_pow] at hcast
  have hlt : 300 * (p : ℝ) < Real.sqrt (2 * n) * (69 * (level n : ℝ)) :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp hcast
  nlinarith [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (2 * n))]

theorem OMA.solution : OMA.R_oeis_a261628_R1.H1 := by
  intro n hn hm
  obtain ⟨p, h⟩ := allBlocks n (by omega) (by omega)
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨p, primeCheck_sound h.1.1.1, bound hn h.2,
    primeCheck_sound h.1.1.2, primeCheck_sound h.1.2⟩
