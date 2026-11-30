import OMAStatements.S_oeis_a129011

-- Reduction oeis-a129011.R1 of A129011: a(n) = floor(n^(4/3)).
-- Credit: @hafidh561
-- Churchhouse's conjecture splits at the range he verified by computer. This reduction proves,
-- inside this file, that every N with 1 <= N <= 10000 is a sum of two sequence elements
-- (bit-packed table checked by the kernel), and leaves only the tail N > 10000 as hypotheses.
-- The tail is split by parity into two different cases.

namespace OMA.R_oeis_a129011_R1

open OMA.S_oeis_a129011

private lemma a_eq (n : ℕ) : a n = Nat.nthRoot 3 (n ^ 4) := by
  unfold OMA.S_oeis_a129011.a
  have hpow : (n : ℝ) ^ ((4 : ℝ) / 3) = (((n ^ 4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := by
    rw [show ((4 : ℝ) / 3) = (4 : ℝ) * ((3 : ℝ)⁻¹) by norm_num]
    rw [Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rw [hpow]
  set k := Nat.nthRoot 3 (n ^ 4)
  have hbase : (0 : ℝ) ≤ (((n ^ 4 : ℕ) : ℝ)) := Nat.cast_nonneg _
  have hnn : (0 : ℝ) ≤ (((n ^ 4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hbase _
  have hcube : ((((n ^ 4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3:ℕ) = ((n ^ 4 : ℕ) : ℝ) := by
    have h := Real.rpow_inv_natCast_pow (x := ((n ^ 4 : ℕ) : ℝ)) hbase (by norm_num : (3:ℕ) ≠ 0)
    simpa using h
  rw [Nat.floor_eq_iff hnn]
  constructor
  · have hk : k ^ 3 ≤ n ^ 4 := (Nat.pow_nthRoot_le_iff (n := 3) (a := n ^ 4)).mpr (Or.inl (by norm_num))
    have hkR : ((k : ℝ)) ^ 3 ≤ ((n ^ 4 : ℕ) : ℝ) := by exact_mod_cast hk
    have hkB : ((k : ℝ)) ^ 3 ≤ ((((n ^ 4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 := hcube.symm ▸ hkR
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg k) hnn (by norm_num : (3:ℕ) ≠ 0)).mp hkB
  · have hlt : n ^ 4 < (k + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by norm_num : (3:ℕ) ≠ 0) (n ^ 4)
    have hltR : ((n ^ 4 : ℕ) : ℝ) < (((k + 1 : ℕ)) : ℝ) ^ 3 := by exact_mod_cast hlt
    have hk1 : ((k:ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hltR' : ((n ^ 4 : ℕ) : ℝ) < ((k:ℝ) + 1) ^ 3 := hk1.symm ▸ hltR
    have hltB : ((((n ^ 4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 < ((k:ℝ) + 1) ^ 3 := hcube.symm ▸ hltR'
    exact (pow_lt_pow_iff_left₀ hnn (by positivity) (by norm_num : (3:ℕ) ≠ 0)).mp hltB

private lemma vals_testBit_aux (l : List ℕ) (acc t : ℕ) :
    (l.foldl (fun acc j => acc ||| (1 <<< Nat.nthRoot 3 (j ^ 4))) acc).testBit t = true ↔
      acc.testBit t = true ∨ ∃ j ∈ l, Nat.nthRoot 3 (j ^ 4) = t := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    have bit : (1 <<< Nat.nthRoot 3 (x ^ 4)).testBit t = decide (Nat.nthRoot 3 (x ^ 4) = t) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    rw [Nat.testBit_lor, Bool.or_eq_true_iff, bit, decide_eq_true_eq]
    constructor
    · rintro ((hacc | hx) | ⟨j, hj, h⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨x, by simp, hx⟩
      · exact Or.inr ⟨j, by simp [hj], h⟩
    · rintro (hacc | ⟨j, hj, h⟩)
      · exact Or.inl (Or.inl hacc)
      · rw [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨j, hj, h⟩

private lemma vals_testBit (l : List ℕ) (t : ℕ) :
    (l.foldl (fun acc j => acc ||| (1 <<< Nat.nthRoot 3 (j ^ 4))) 0).testBit t = true ↔
      ∃ j ∈ l, Nat.nthRoot 3 (j ^ 4) = t := by
  have h := vals_testBit_aux l 0 t
  simpa using h

private lemma cover_testBit_aux (S : ℕ) (l : List ℕ) (acc N : ℕ) :
    (l.foldl (fun acc i => acc ||| (S <<< Nat.nthRoot 3 (i ^ 4))) acc).testBit N = true ↔
      acc.testBit N = true ∨ ∃ i ∈ l, N ≥ Nat.nthRoot 3 (i ^ 4) ∧ S.testBit (N - Nat.nthRoot 3 (i ^ 4)) = true := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    have bit : (S <<< Nat.nthRoot 3 (x ^ 4)).testBit N =
        (decide (N ≥ Nat.nthRoot 3 (x ^ 4)) && S.testBit (N - Nat.nthRoot 3 (x ^ 4))) := by
      rw [Nat.testBit_shiftLeft]
    rw [Nat.testBit_lor, Bool.or_eq_true_iff, bit, Bool.and_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ((hacc | ⟨hge, hb⟩) | ⟨i, hi, hge, hb⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨x, by simp, hge, hb⟩
      · exact Or.inr ⟨i, by simp [hi], hge, hb⟩
    · rintro (hacc | ⟨i, hi, hge, hb⟩)
      · exact Or.inl (Or.inl hacc)
      · rw [List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact Or.inl (Or.inr ⟨hge, hb⟩)
        · exact Or.inr ⟨i, hi, hge, hb⟩

private lemma cover_testBit (S : ℕ) (l : List ℕ) (N : ℕ) :
    (l.foldl (fun acc i => acc ||| (S <<< Nat.nthRoot 3 (i ^ 4))) 0).testBit N = true ↔
      ∃ i ∈ l, N ≥ Nat.nthRoot 3 (i ^ 4) ∧ S.testBit (N - Nat.nthRoot 3 (i ^ 4)) = true := by
  have h := cover_testBit_aux S l 0 N
  simpa using h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem finite (N : ℕ) (h1 : 1 ≤ N) (h2 : N ≤ 10000) : ∃ m n, a m + a n = N := by
  let S : ℕ := (List.range 1001).foldl (fun acc j => acc ||| (1 <<< Nat.nthRoot 3 (j ^ 4))) 0
  let C : ℕ := (List.range 1001).foldl (fun acc i => acc ||| (S <<< Nat.nthRoot 3 (i ^ 4))) 0
  have hC : ∀ k : Fin 10001, C.testBit (k:ℕ) = true := by
    decide +kernel
  have hbits : ∀ t, t ≤ 10000 → (S.testBit t = true ↔ ∃ j ∈ List.range 1001, Nat.nthRoot 3 (j ^ 4) = t) := by
    intro t ht
    exact vals_testBit (List.range 1001) t
  have hCbit : C.testBit N = true := hC ⟨N, by omega⟩
  have hCf : ((List.range 1001).foldl (fun acc i => acc ||| (S <<< Nat.nthRoot 3 (i ^ 4))) 0).testBit N = true := hCbit
  rw [cover_testBit S (List.range 1001) N] at hCf
  obtain ⟨i, hi, hile, hsi⟩ := hCf
  have ht : N - Nat.nthRoot 3 (i ^ 4) ≤ 10000 := by omega
  obtain ⟨j, hj, hjeq⟩ := (hbits _ ht).mp hsi
  refine ⟨i, j, ?_⟩
  rw [a_eq i, a_eq j]
  omega

def H1 : Prop := ∀ N : ℕ, 10000 < N → N % 2 = 1 → ∃ m n : ℕ, a m + a n = N

def H2 : Prop := ∀ N : ℕ, 10000 < N → N % 2 = 0 → ∃ m n : ℕ, a m + a n = N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129011.main := by
  intro h1 h2 N hN
  by_cases h : N ≤ 10000
  · exact finite N hN h
  · have hgt : 10000 < N := Nat.lt_of_not_le h
    have hlt2 : N % 2 < 2 := Nat.mod_lt N (by norm_num)
    rcases Nat.eq_zero_or_pos (N % 2) with h0 | hp
    · exact h2 N hgt h0
    · exact h1 N hgt (by omega)

end OMA.R_oeis_a129011_R1
