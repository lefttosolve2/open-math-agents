import OMAReductions.R_oeis_a336344_R1_H2_R2_H2_R1
import Mathlib

/-!
# Affine continued-fraction witnesses for the eight mod-256 classes in A336344

We prove `OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H1`: every integer `n >= 71` in one of the
eight residue classes `34, 114, 130, 146, 210, 226, 62, 190` modulo `256` admits a
coprime witness `1 <= k <= n` with `cfLen (n^2) (k^2) = 2 * cfLen n k`.

Each residue class is covered for all sufficiently large `n = 256 * u + n0` by an
explicit affine family `k = 128 * u + k0` whose continued fractions for `n / k` and
`n^2 / k^2` have constant length `L` and `2 * L` with linear partial quotients in `u`.
The remaining nine small concrete values of `n >= 71` are witnessed directly via the
same `terminal` and `prepend` continued-fraction builder.
-/

namespace OMA.P_oeis_a336344_R1_H2_R2_H2_R1_H1

open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

private lemma prepend_eq (q : ℕ) (hq : 0 < q) {a b l a' : ℕ} (ha' : a' = q * a + b)
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < a' ∧ Nat.gcd a' a = 1 ∧ cfLen a' a = l + 1 :=
  ha' ▸ prepend q hq h

private lemma witness_290 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 290 ∧ Nat.gcd 290 k = 1 ∧ cfLen (290 ^ 2) (k ^ 2) = 2 * cfLen 290 k := by
  refine ⟨97, by omega, by omega, ?_, ?_⟩
  · have s0 := terminal 96 (by omega)
    have s1 := prepend_eq 1 (by omega) (a' := 97) rfl s0
    have s2 := prepend_eq 2 (by omega) (a' := 290) rfl s1
    exact s2.2.2.1
  · have s0 := terminal 96 (by omega)
    have s1 := prepend_eq 1 (by omega) (a' := 97) rfl s0
    have s2 := prepend_eq 2 (by omega) (a' := 290) rfl s1
    have q0 := terminal 16 (by omega)
    have q1 := prepend_eq 7 (by omega) (a' := 113) rfl q0
    have q2 := prepend_eq 5 (by omega) (a' := 581) rfl q1
    have q3 := prepend_eq 15 (by omega) (a' := 8828) rfl q2
    have q4 := prepend_eq 1 (by omega) (a' := 97 ^ 2) rfl q3
    have q5 := prepend_eq 8 (by omega) (a' := 290 ^ 2) rfl q4
    rw [s2.2.2.2, q5.2.2.2]

private lemma witness_114 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 114 ∧ Nat.gcd 114 k = 1 ∧ cfLen (114 ^ 2) (k ^ 2) = 2 * cfLen 114 k := by
  refine ⟨37, by omega, by omega, ?_, ?_⟩
  · have s0 := terminal 3 (by omega)
    have s1 := prepend_eq 12 (by omega) (a' := 37) rfl s0
    have s2 := prepend_eq 3 (by omega) (a' := 114) rfl s1
    exact s2.2.2.1
  · have s0 := terminal 3 (by omega)
    have s1 := prepend_eq 12 (by omega) (a' := 37) rfl s0
    have s2 := prepend_eq 3 (by omega) (a' := 114) rfl s1
    have q0 := terminal 9 (by omega)
    have q1 := prepend_eq 1 (by omega) (a' := 10) rfl q0
    have q2 := prepend_eq 1 (by omega) (a' := 19) rfl q1
    have q3 := prepend_eq 35 (by omega) (a' := 675) rfl q2
    have q4 := prepend_eq 2 (by omega) (a' := 37 ^ 2) rfl q3
    have q5 := prepend_eq 9 (by omega) (a' := 114 ^ 2) rfl q4
    rw [s2.2.2.2, q5.2.2.2]

private lemma witness_130 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 130 ∧ Nat.gcd 130 k = 1 ∧ cfLen (130 ^ 2) (k ^ 2) = 2 * cfLen 130 k := by
  refine ⟨3, by omega, by omega, ?_, ?_⟩
  · have s0 := terminal 3 (by omega)
    have s1 := prepend_eq 43 (by omega) (a' := 130) rfl s0
    exact s1.2.2.1
  · have s0 := terminal 3 (by omega)
    have s1 := prepend_eq 43 (by omega) (a' := 130) rfl s0
    have q0 := terminal 2 (by omega)
    have q1 := prepend_eq 3 (by omega) (a' := 7) rfl q0
    have q2 := prepend_eq 1 (by omega) (a' := 3 ^ 2) rfl q1
    have q3 := prepend_eq 1877 (by omega) (a' := 130 ^ 2) rfl q2
    rw [s1.2.2.2, q3.2.2.2]

private lemma witness_146 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 146 ∧ Nat.gcd 146 k = 1 ∧ cfLen (146 ^ 2) (k ^ 2) = 2 * cfLen 146 k := by
  refine ⟨49, by omega, by omega, ?_, ?_⟩
  · have s0 := terminal 48 (by omega)
    have s1 := prepend_eq 1 (by omega) (a' := 49) rfl s0
    have s2 := prepend_eq 2 (by omega) (a' := 146) rfl s1
    exact s2.2.2.1
  · have s0 := terminal 48 (by omega)
    have s1 := prepend_eq 1 (by omega) (a' := 49) rfl s0
    have s2 := prepend_eq 2 (by omega) (a' := 146) rfl s1
    have q0 := terminal 8 (by omega)
    have q1 := prepend_eq 7 (by omega) (a' := 57) rfl q0
    have q2 := prepend_eq 5 (by omega) (a' := 293) rfl q1
    have q3 := prepend_eq 7 (by omega) (a' := 2108) rfl q2
    have q4 := prepend_eq 1 (by omega) (a' := 49 ^ 2) rfl q3
    have q5 := prepend_eq 8 (by omega) (a' := 146 ^ 2) rfl q4
    rw [s2.2.2.2, q5.2.2.2]

private lemma witness_402 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 402 ∧ Nat.gcd 402 k = 1 ∧ cfLen (402 ^ 2) (k ^ 2) = 2 * cfLen 402 k := by
  refine ⟨23, by omega, by omega, ?_, ?_⟩
  · have s0 := terminal 11 (by omega)
    have s1 := prepend_eq 2 (by omega) (a' := 23) rfl s0
    have s2 := prepend_eq 17 (by omega) (a' := 402) rfl s1
    exact s2.2.2.1
  · have s0 := terminal 11 (by omega)
    have s1 := prepend_eq 2 (by omega) (a' := 23) rfl s0
    have s2 := prepend_eq 17 (by omega) (a' := 402) rfl s1
    have q0 := terminal 5 (by omega)
    have q1 := prepend_eq 1 (by omega) (a' := 6) rfl q0
    have q2 := prepend_eq 1 (by omega) (a' := 11) rfl q1
    have q3 := prepend_eq 23 (by omega) (a' := 259) rfl q2
    have q4 := prepend_eq 2 (by omega) (a' := 23 ^ 2) rfl q3
    have q5 := prepend_eq 305 (by omega) (a' := 402 ^ 2) rfl q4
    rw [s2.2.2.2, q5.2.2.2]

private lemma witness_210 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 210 ∧ Nat.gcd 210 k = 1 ∧ cfLen (210 ^ 2) (k ^ 2) = 2 * cfLen 210 k := by
  refine ⟨13, by omega, by omega, ?_, ?_⟩
  · have s0 := terminal 2 (by omega)
    have s1 := prepend_eq 6 (by omega) (a' := 13) rfl s0
    have s2 := prepend_eq 16 (by omega) (a' := 210) rfl s1
    exact s2.2.2.1
  · have s0 := terminal 2 (by omega)
    have s1 := prepend_eq 6 (by omega) (a' := 13) rfl s0
    have s2 := prepend_eq 16 (by omega) (a' := 210) rfl s1
    have q0 := terminal 2 (by omega)
    have q1 := prepend_eq 3 (by omega) (a' := 7) rfl q0
    have q2 := prepend_eq 1 (by omega) (a' := 9) rfl q1
    have q3 := prepend_eq 17 (by omega) (a' := 160) rfl q2
    have q4 := prepend_eq 1 (by omega) (a' := 13 ^ 2) rfl q3
    have q5 := prepend_eq 260 (by omega) (a' := 210 ^ 2) rfl q4
    rw [s2.2.2.2, q5.2.2.2]

private lemma witness_226 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 226 ∧ Nat.gcd 226 k = 1 ∧ cfLen (226 ^ 2) (k ^ 2) = 2 * cfLen 226 k := by
  refine ⟨55, by omega, by omega, ?_, ?_⟩
  · have s0 := terminal 6 (by omega)
    have s1 := prepend_eq 9 (by omega) (a' := 55) rfl s0
    have s2 := prepend_eq 4 (by omega) (a' := 226) rfl s1
    exact s2.2.2.1
  · have s0 := terminal 6 (by omega)
    have s1 := prepend_eq 9 (by omega) (a' := 55) rfl s0
    have s2 := prepend_eq 4 (by omega) (a' := 226) rfl s1
    have q0 := terminal 116 (by omega)
    have q1 := prepend_eq 2 (by omega) (a' := 233) rfl q0
    have q2 := prepend_eq 1 (by omega) (a' := 349) rfl q1
    have q3 := prepend_eq 7 (by omega) (a' := 2676) rfl q2
    have q4 := prepend_eq 1 (by omega) (a' := 55 ^ 2) rfl q3
    have q5 := prepend_eq 16 (by omega) (a' := 226 ^ 2) rfl q4
    rw [s2.2.2.2, q5.2.2.2]

private lemma witness_318 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 318 ∧ Nat.gcd 318 k = 1 ∧ cfLen (318 ^ 2) (k ^ 2) = 2 * cfLen 318 k := by
  refine ⟨49, by omega, by omega, ?_, ?_⟩
  · have s0 := terminal 24 (by omega)
    have s1 := prepend_eq 2 (by omega) (a' := 49) rfl s0
    have s2 := prepend_eq 6 (by omega) (a' := 318) rfl s1
    exact s2.2.2.1
  · have s0 := terminal 24 (by omega)
    have s1 := prepend_eq 2 (by omega) (a' := 49) rfl s0
    have s2 := prepend_eq 6 (by omega) (a' := 318) rfl s1
    have q0 := terminal 8 (by omega)
    have q1 := prepend_eq 17 (by omega) (a' := 137) rfl q0
    have q2 := prepend_eq 1 (by omega) (a' := 145) rfl q1
    have q3 := prepend_eq 1 (by omega) (a' := 282) rfl q2
    have q4 := prepend_eq 8 (by omega) (a' := 49 ^ 2) rfl q3
    have q5 := prepend_eq 42 (by omega) (a' := 318 ^ 2) rfl q4
    rw [s2.2.2.2, q5.2.2.2]

private lemma witness_190 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 190 ∧ Nat.gcd 190 k = 1 ∧ cfLen (190 ^ 2) (k ^ 2) = 2 * cfLen 190 k := by
  refine ⟨17, by omega, by omega, ?_, ?_⟩
  · have s0 := terminal 2 (by omega)
    have s1 := prepend_eq 1 (by omega) (a' := 3) rfl s0
    have s2 := prepend_eq 5 (by omega) (a' := 17) rfl s1
    have s3 := prepend_eq 11 (by omega) (a' := 190) rfl s2
    exact s3.2.2.1
  · have s0 := terminal 2 (by omega)
    have s1 := prepend_eq 1 (by omega) (a' := 3) rfl s0
    have s2 := prepend_eq 5 (by omega) (a' := 17) rfl s1
    have s3 := prepend_eq 11 (by omega) (a' := 190) rfl s2
    have q0 := terminal 2 (by omega)
    have q1 := prepend_eq 1 (by omega) (a' := 3) rfl q0
    have q2 := prepend_eq 3 (by omega) (a' := 11) rfl q1
    have q3 := prepend_eq 1 (by omega) (a' := 14) rfl q2
    have q4 := prepend_eq 1 (by omega) (a' := 25) rfl q3
    have q5 := prepend_eq 10 (by omega) (a' := 264) rfl q4
    have q6 := prepend_eq 1 (by omega) (a' := 17 ^ 2) rfl q5
    have q7 := prepend_eq 124 (by omega) (a' := 190 ^ 2) rfl q6
    rw [s3.2.2.2, q7.2.2.2]

private lemma family_34 (u : ℕ) :
    1 ≤ (128 * u + 269) ∧ (128 * u + 269) ≤ (256 * u + 546) ∧
    Nat.gcd (256 * u + 546) (128 * u + 269) = 1 ∧
    cfLen ((256 * u + 546) ^ 2) ((128 * u + 269) ^ 2) = 2 * cfLen (256 * u + 546) (128 * u + 269) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 5) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 8) (by ring) s2
  have s4 := prepend_eq (16 * u + 33) (by omega) (a' := 128 * u + 269) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 256 * u + 546) (by ring) s4
  have q0 := terminal (6) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 7) (by ring) q0
  have q2 := prepend_eq (2) (by omega) (a' := 20) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 27) (by ring) q2
  have q4 := prepend_eq (4) (by omega) (a' := 128) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 128 * u + 155) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 128 * u + 283) (by ring) q5
  have q7 := prepend_eq (9) (by omega) (a' := 1280 * u + 2702) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 1408 * u + 2985) (by ring) q7
  have q9 := prepend_eq (2) (by omega) (a' := 4096 * u + 8672) (by ring) q8
  have q10 := prepend_eq (4 * u + 8) (by omega) (a' := (128 * u + 269) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (256 * u + 546) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_114 (u : ℕ) :
    1 ≤ (128 * u + 181) ∧ (128 * u + 181) ≤ (256 * u + 370) ∧
    Nat.gcd (256 * u + 370) (128 * u + 181) = 1 ∧
    cfLen ((256 * u + 370) ^ 2) ((128 * u + 181) ^ 2) = 2 * cfLen (256 * u + 370) (128 * u + 181) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 5) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 8) (by ring) s2
  have s4 := prepend_eq (16 * u + 22) (by omega) (a' := 128 * u + 181) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 256 * u + 370) (by ring) s4
  have q0 := terminal (11) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 12) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 23) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 35) (by ring) q2
  have q4 := prepend_eq (3) (by omega) (a' := 128) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 128 * u + 163) (by ring) q4
  have q6 := prepend_eq (6) (by omega) (a' := 768 * u + 1106) (by ring) q5
  have q7 := prepend_eq (2) (by omega) (a' := 1664 * u + 2375) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 2432 * u + 3481) (by ring) q7
  have q9 := prepend_eq (1) (by omega) (a' := 4096 * u + 5856) (by ring) q8
  have q10 := prepend_eq (4 * u + 5) (by omega) (a' := (128 * u + 181) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (256 * u + 370) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_130 (u : ℕ) :
    1 ≤ (128 * u + 189) ∧ (128 * u + 189) ≤ (256 * u + 386) ∧
    Nat.gcd (256 * u + 386) (128 * u + 189) = 1 ∧
    cfLen ((256 * u + 386) ^ 2) ((128 * u + 189) ^ 2) = 2 * cfLen (256 * u + 386) (128 * u + 189) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 5) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 8) (by ring) s2
  have s4 := prepend_eq (16 * u + 23) (by omega) (a' := 128 * u + 189) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 256 * u + 386) (by ring) s4
  have q0 := terminal (3) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 4) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 7) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 11) (by ring) q2
  have q4 := prepend_eq (11) (by omega) (a' := 128) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 128 * u + 139) (by ring) q4
  have q6 := prepend_eq (2) (by omega) (a' := 256 * u + 406) (by ring) q5
  have q7 := prepend_eq (2) (by omega) (a' := 640 * u + 951) (by ring) q6
  have q8 := prepend_eq (5) (by omega) (a' := 3456 * u + 5161) (by ring) q7
  have q9 := prepend_eq (1) (by omega) (a' := 4096 * u + 6112) (by ring) q8
  have q10 := prepend_eq (4 * u + 5) (by omega) (a' := (128 * u + 189) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (256 * u + 386) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_146 (u : ℕ) :
    1 ≤ (128 * u + 325) ∧ (128 * u + 325) ≤ (256 * u + 658) ∧
    Nat.gcd (256 * u + 658) (128 * u + 325) = 1 ∧
    cfLen ((256 * u + 658) ^ 2) ((128 * u + 325) ^ 2) = 2 * cfLen (256 * u + 658) (128 * u + 325) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 5) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 8) (by ring) s2
  have s4 := prepend_eq (16 * u + 40) (by omega) (a' := 128 * u + 325) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 256 * u + 658) (by ring) s4
  have q0 := terminal (2) (by omega)
  have q1 := prepend_eq (5) (by omega) (a' := 11) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 13) (by ring) q1
  have q3 := prepend_eq (8) (by omega) (a' := 115) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 128) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 128 * u + 243) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 128 * u + 371) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 256 * u + 614) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 384 * u + 985) (by ring) q7
  have q9 := prepend_eq (10) (by omega) (a' := 4096 * u + 10464) (by ring) q8
  have q10 := prepend_eq (4 * u + 10) (by omega) (a' := (128 * u + 325) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (256 * u + 658) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_210 (u : ℕ) :
    1 ≤ (128 * u + 229) ∧ (128 * u + 229) ≤ (256 * u + 466) ∧
    Nat.gcd (256 * u + 466) (128 * u + 229) = 1 ∧
    cfLen ((256 * u + 466) ^ 2) ((128 * u + 229) ^ 2) = 2 * cfLen (256 * u + 466) (128 * u + 229) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 5) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 8) (by ring) s2
  have s4 := prepend_eq (16 * u + 28) (by omega) (a' := 128 * u + 229) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 256 * u + 466) (by ring) s4
  have q0 := terminal (4) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 5) (by ring) q0
  have q2 := prepend_eq (2) (by omega) (a' := 14) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 19) (by ring) q2
  have q4 := prepend_eq (6) (by omega) (a' := 128) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 128 * u + 147) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 128 * u + 275) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 256 * u + 422) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 384 * u + 697) (by ring) q7
  have q9 := prepend_eq (10) (by omega) (a' := 4096 * u + 7392) (by ring) q8
  have q10 := prepend_eq (4 * u + 7) (by omega) (a' := (128 * u + 229) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (256 * u + 466) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_226 (u : ℕ) :
    1 ≤ (128 * u + 245) ∧ (128 * u + 245) ≤ (256 * u + 482) ∧
    Nat.gcd (256 * u + 482) (128 * u + 245) = 1 ∧
    cfLen ((256 * u + 482) ^ 2) ((128 * u + 245) ^ 2) = 2 * cfLen (256 * u + 482) (128 * u + 245) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 5) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 8) (by ring) s2
  have s4 := prepend_eq (16 * u + 29) (by omega) (a' := 128 * u + 237) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 128 * u + 245) (by ring) s4
  have s6 := prepend_eq (1) (by omega) (a' := 256 * u + 482) (by ring) s5
  have q0 := terminal (7) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 8) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 15) (by ring) q1
  have q3 := prepend_eq (8) (by omega) (a' := 128) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 128 * u + 143) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 128 * u + 271) (by ring) q4
  have q6 := prepend_eq (3) (by omega) (a' := 512 * u + 956) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 640 * u + 1227) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 1152 * u + 2183) (by ring) q7
  have q9 := prepend_eq (2) (by omega) (a' := 2944 * u + 5593) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := 4096 * u + 7776) (by ring) q9
  have q11 := prepend_eq (4 * u + 6) (by omega) (a' := 16384 * u ^ 2 + 58624 * u + 52249) (by ring) q10
  have q12 := prepend_eq (1) (by omega) (a' := (128 * u + 245) ^ 2) (by ring) q11
  have q13 := prepend_eq (3) (by omega) (a' := (256 * u + 482) ^ 2) (by ring) q12
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

private lemma family_62 (u : ℕ) :
    1 ≤ (128 * u + 291) ∧ (128 * u + 291) ≤ (256 * u + 574) ∧
    Nat.gcd (256 * u + 574) (128 * u + 291) = 1 ∧
    cfLen ((256 * u + 574) ^ 2) ((128 * u + 291) ^ 2) = 2 * cfLen (256 * u + 574) (128 * u + 291) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 8) (by ring) s1
  have s3 := prepend_eq (16 * u + 35) (by omega) (a' := 128 * u + 283) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 128 * u + 291) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 256 * u + 574) (by ring) s4
  have q0 := terminal (42) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 43) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 85) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 128) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 128 * u + 213) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 128 * u + 341) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 256 * u + 554) (by ring) q5
  have q7 := prepend_eq (2) (by omega) (a' := 640 * u + 1449) (by ring) q6
  have q8 := prepend_eq (6) (by omega) (a' := 4096 * u + 9248) (by ring) q7
  have q9 := prepend_eq (4 * u + 8) (by omega) (a' := 16384 * u ^ 2 + 70400 * u + 75433) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (128 * u + 291) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (256 * u + 574) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_190 (u : ℕ) :
    1 ≤ (128 * u + 219) ∧ (128 * u + 219) ≤ (256 * u + 446) ∧
    Nat.gcd (256 * u + 446) (128 * u + 219) = 1 ∧
    cfLen ((256 * u + 446) ^ 2) ((128 * u + 219) ^ 2) = 2 * cfLen (256 * u + 446) (128 * u + 219) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 8) (by ring) s1
  have s3 := prepend_eq (16 * u + 27) (by omega) (a' := 128 * u + 219) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 256 * u + 446) (by ring) s3
  have q0 := terminal (128) (by omega)
  have q1 := prepend_eq (u + 1) (by omega) (a' := 128 * u + 129) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 128 * u + 257) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 384 * u + 643) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 512 * u + 900) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 896 * u + 1543) (by ring) q4
  have q6 := prepend_eq (3) (by omega) (a' := 3200 * u + 5529) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 4096 * u + 7072) (by ring) q6
  have q8 := prepend_eq (4 * u + 6) (by omega) (a' := (128 * u + 219) ^ 2) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := (256 * u + 446) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma solve_34 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 256 = 34) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h290 : n = 290
  · subst h290; exact witness_290
  have heq : n = 256 * ((n - 546) / 256) + 546 := by omega
  rw [heq]
  exact ⟨128 * ((n - 546) / 256) + 269, family_34 ((n - 546) / 256)⟩

private lemma solve_114 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 256 = 114) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h114 : n = 114
  · subst h114; exact witness_114
  have heq : n = 256 * ((n - 370) / 256) + 370 := by omega
  rw [heq]
  exact ⟨128 * ((n - 370) / 256) + 181, family_114 ((n - 370) / 256)⟩

private lemma solve_130 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 256 = 130) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h130 : n = 130
  · subst h130; exact witness_130
  have heq : n = 256 * ((n - 386) / 256) + 386 := by omega
  rw [heq]
  exact ⟨128 * ((n - 386) / 256) + 189, family_130 ((n - 386) / 256)⟩

private lemma solve_146 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 256 = 146) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h146 : n = 146
  · subst h146; exact witness_146
  by_cases h402 : n = 402
  · subst h402; exact witness_402
  have heq : n = 256 * ((n - 658) / 256) + 658 := by omega
  rw [heq]
  exact ⟨128 * ((n - 658) / 256) + 325, family_146 ((n - 658) / 256)⟩

private lemma solve_210 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 256 = 210) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h210 : n = 210
  · subst h210; exact witness_210
  have heq : n = 256 * ((n - 466) / 256) + 466 := by omega
  rw [heq]
  exact ⟨128 * ((n - 466) / 256) + 229, family_210 ((n - 466) / 256)⟩

private lemma solve_226 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 256 = 226) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h226 : n = 226
  · subst h226; exact witness_226
  have heq : n = 256 * ((n - 482) / 256) + 482 := by omega
  rw [heq]
  exact ⟨128 * ((n - 482) / 256) + 245, family_226 ((n - 482) / 256)⟩

private lemma solve_62 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 256 = 62) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h318 : n = 318
  · subst h318; exact witness_318
  have heq : n = 256 * ((n - 574) / 256) + 574 := by omega
  rw [heq]
  exact ⟨128 * ((n - 574) / 256) + 291, family_62 ((n - 574) / 256)⟩

private lemma solve_190 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 256 = 190) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h190 : n = 190
  · subst h190; exact witness_190
  have heq : n = 256 * ((n - 446) / 256) + 446 := by omega
  rw [heq]
  exact ⟨128 * ((n - 446) / 256) + 219, family_190 ((n - 446) / 256)⟩

theorem main : OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H1 := by
  intro n hn hclass
  rcases hclass with ⟨w, hw, hnw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_34 hn hnw
  · exact solve_114 hn hnw
  · exact solve_130 hn hnw
  · exact solve_146 hn hnw
  · exact solve_210 hn hnw
  · exact solve_226 hn hnw
  · exact solve_62 hn hnw
  · exact solve_190 hn hnw

end OMA.P_oeis_a336344_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H1 :=
  OMA.P_oeis_a336344_R1_H2_R2_H2_R1_H1.main
