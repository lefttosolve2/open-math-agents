import OMAReductions.R_oeis_a175402_R1

/-!
# Reduction R1 of step oeis-a175402.R1.H2

Step H2 asks: for every base `b` with `6 ≤ b ≤ 9` and every exponent `e ≥ 87`, the decimal
expansion of `b ^ e` has a digit `0` after its leading digit.

Proved here, by kernel computation and two identities (no hypothesis needed):
* the whole range `87 ≤ e < 300` for `b = 6, 7, 8, 9` (`decide +kernel` on the digit lists);
* the bases `8` and `9` for `e ≥ 300`, because `8 ^ e = 2 ^ (3 * e)` and `9 ^ e = 3 ^ (2 * e)`.

What is left is the open tail `e ≥ 300` for the four independent prime-power bases `2`, `3`, `6`, `7`:
* H1: `2 ^ e`, H2: `3 ^ e`, H3: `6 ^ e`, H4: `7 ^ e` all contain a zero after the leading digit.
Each hypothesis is strictly weaker than the step (one base, smaller exponent range).
Credit: @ytako6706-max
-/

namespace OMA.R_oeis_a175402_R1_H2_R1

/-- Powers of two with exponent at least `300` contain a zero after the leading digit. -/
def H1 : Prop := ∀ e : ℕ, 300 ≤ e → 0 ∈ (Nat.digits 10 (2 ^ e)).reverse.tail

/-- Powers of three with exponent at least `300` contain a zero after the leading digit. -/
def H2 : Prop := ∀ e : ℕ, 300 ≤ e → 0 ∈ (Nat.digits 10 (3 ^ e)).reverse.tail

/-- Powers of six with exponent at least `300` contain a zero after the leading digit. -/
def H3 : Prop := ∀ e : ℕ, 300 ≤ e → 0 ∈ (Nat.digits 10 (6 ^ e)).reverse.tail

/-- Powers of seven with exponent at least `300` contain a zero after the leading digit. -/
def H4 : Prop := ∀ e : ℕ, 300 ≤ e → 0 ∈ (Nat.digits 10 (7 ^ e)).reverse.tail

theorem chk6 : (List.range 213).all (fun i => (Nat.digits 10 (6 ^ (87 + i))).reverse.tail.contains 0) = true := by
  decide +kernel
theorem chk7 : (List.range 213).all (fun i => (Nat.digits 10 (7 ^ (87 + i))).reverse.tail.contains 0) = true := by
  decide +kernel
theorem chk8 : (List.range 213).all (fun i => (Nat.digits 10 (8 ^ (87 + i))).reverse.tail.contains 0) = true := by
  decide +kernel
theorem chk9 : (List.range 213).all (fun i => (Nat.digits 10 (9 ^ (87 + i))).reverse.tail.contains 0) = true := by
  decide +kernel

theorem chk_mem {b e : ℕ}
    (h : (List.range 213).all (fun i => (Nat.digits 10 (b ^ (87 + i))).reverse.tail.contains 0) = true)
    (h1 : 87 ≤ e) (h2 : e < 300) :
    0 ∈ (Nat.digits 10 (b ^ e)).reverse.tail := by
  rw [List.all_eq_true] at h
  have := h (e - 87) (List.mem_range.mpr (by omega))
  have he : 87 + (e - 87) = e := by omega
  rw [he] at this
  simpa using this

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a175402_R1.H2 := by
  intro k2 k3 k6 k7 b e hb6 hb9 he
  by_cases hs : e < 300
  · have : b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact chk_mem chk6 he hs
    · exact chk_mem chk7 he hs
    · exact chk_mem chk8 he hs
    · exact chk_mem chk9 he hs
  · have hl : 300 ≤ e := by omega
    have : b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact k6 e hl
    · exact k7 e hl
    · have h8 : (8 : ℕ) ^ e = 2 ^ (3 * e) := by
        rw [pow_mul]; norm_num
      rw [h8]
      exact k2 (3 * e) (by omega)
    · have h9 : (9 : ℕ) ^ e = 3 ^ (2 * e) := by
        rw [pow_mul]; norm_num
      rw [h9]
      exact k3 (2 * e) (by omega)

end OMA.R_oeis_a175402_R1_H2_R1
