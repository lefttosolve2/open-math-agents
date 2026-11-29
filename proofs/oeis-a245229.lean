import OMAStatements.S_oeis_a245229
import Mathlib

-- Problem: OEIS A245229, primes that are the sum of 7 positive cubes and no fewer.
-- Upstream: formal-conjectures statements/oeis-a245229.lean:0 (declaration OMA.S_oeis_a245229.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Assume (as in the entry) that 8042 is the last term of A018890. Then every term of A245229 is
at most 8042. For `n < 21^3` a sum of `k` positive cubes uses cubes of `1..20` only, so
`sumCubes k n` is the bit `n` of the bitset `B k` (`B 0 = 1`, `B (k+1) = OR of B k <<< x^3`,
`x = 1..20`). A single kernel computation shows that the bits `n ≤ 8042` that are set in `B 7` and
in none of `B 0, ..., B 6` are exactly the 121 numbers of `Tlist`; the primes among them (by
`norm_num`) are the 22 terms shown. -/

namespace A245229Aux

open OMA.S_oeis_a245229

def orShift (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => orShift b i ||| (b <<< ((i + 1) ^ 3))

def B : ℕ → ℕ
  | 0 => 1
  | k + 1 => orShift (B k) 20

theorem orShift_bit (b : ℕ) (i n : ℕ) : (orShift b i).testBit n = true ↔
    ∃ x, 1 ≤ x ∧ x ≤ i ∧ x ^ 3 ≤ n ∧ b.testBit (n - x ^ 3) = true := by
  induction i with
  | zero =>
    simp only [orShift, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro x h1 h2
    omega
  | succ i ih =>
    rw [orShift, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_iff]
    constructor
    · rintro (⟨x, h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
      · exact ⟨x, h1, by omega, h3, h4⟩
      · exact ⟨i + 1, by omega, le_refl _, h1, h2⟩
    · rintro ⟨x, h1, h2, h3, h4⟩
      rcases Nat.lt_or_ge x (i + 1) with hx | hx
      · exact Or.inl ⟨x, h1, by omega, h3, h4⟩
      · have hxe : x = i + 1 := by omega
        subst hxe
        exact Or.inr ⟨h3, h4⟩

theorem sumCubes_zero (n : ℕ) : sumCubes 0 n ↔ n = 0 := by
  constructor
  · rintro ⟨L, hL, -, hs⟩
    cases L with
    | nil => simpa using hs.symm
    | cons x L => simp at hL
  · rintro rfl
    exact ⟨[], rfl, by simp, rfl⟩

theorem sumCubes_succ (k n : ℕ) : sumCubes (k + 1) n ↔
    ∃ x, 1 ≤ x ∧ x ^ 3 ≤ n ∧ sumCubes k (n - x ^ 3) := by
  constructor
  · rintro ⟨L, hL, hpos, hs⟩
    cases L with
    | nil => simp at hL
    | cons x L =>
      simp only [List.length_cons] at hL
      simp only [List.map_cons, List.sum_cons] at hs
      refine ⟨x, hpos x (by simp), by omega, L, by omega, fun y hy => hpos y (by simp [hy]), ?_⟩
      omega
  · rintro ⟨x, hx, hxn, L, hL, hpos, hs⟩
    refine ⟨x :: L, by simp [hL], ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hpos y hy
    · simp only [List.map_cons, List.sum_cons]
      omega

theorem B_bit (k : ℕ) : ∀ n : ℕ, n < 9261 → ((B k).testBit n = true ↔ sumCubes k n) := by
  induction k with
  | zero =>
    intro n _
    rw [B, sumCubes_zero, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k ih =>
    intro n hn
    rw [B, orShift_bit, sumCubes_succ]
    constructor
    · rintro ⟨x, h1, -, h3, h4⟩
      exact ⟨x, h1, h3, (ih _ (by omega)).1 h4⟩
    · rintro ⟨x, h1, h3, h4⟩
      have hx : x ≤ 20 := by
        by_contra hx
        push Not at hx
        have h21 : 21 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx 3
        norm_num at h21
        omega
      exact ⟨x, h1, hx, h3, (ih _ (by omega)).2 h4⟩

theorem inA_iff (n : ℕ) (hn : n < 9261) : inA018890 n ↔
    (B 7).testBit n = true ∧ ∀ j < 7, (B j).testBit n = false := by
  unfold inA018890
  constructor
  · rintro ⟨h7, hj⟩
    refine ⟨(B_bit 7 n hn).2 h7, fun j hj7 => ?_⟩
    have h := hj j hj7
    rw [← B_bit j n hn] at h
    simpa using h
  · rintro ⟨h7, hj⟩
    refine ⟨(B_bit 7 n hn).1 h7, fun j hj7 h => ?_⟩
    have h' := (B_bit j n hn).2 h
    rw [hj j hj7] at h'
    exact absurd h' (by decide)

def Mlow : ℕ := B 0 ||| B 1 ||| B 2 ||| B 3 ||| B 4 ||| B 5 ||| B 6

def M : ℕ := (B 7 &&& (2 ^ 8043 - 1)) ^^^ ((B 7 &&& (2 ^ 8043 - 1)) &&& Mlow)

def Tlist : List ℕ := [7, 14, 21, 42, 47, 49, 61, 77, 85, 87, 103, 106, 111, 112, 113, 122, 140, 148, 159, 166, 174, 178, 185, 204, 211, 223, 229, 230, 237, 276, 292, 295, 300, 302, 311, 327, 329, 337, 340, 356, 363, 390, 393, 401, 412, 419, 427, 438, 446, 453, 465, 491, 510, 518, 553, 616, 634, 635, 644, 670, 671, 679, 735, 787, 806, 833, 850, 852, 894, 913, 950, 958, 976, 1021, 1122, 1148, 1174, 1175, 1210, 1236, 1239, 1300, 1337, 1452, 1453, 1454, 1489, 1580, 1634, 1671, 1679, 1697, 1912, 1938, 1957, 1965, 2039, 2110, 2166, 2183, 2299, 2426, 2660, 3020, 3172, 3452, 3659, 3685, 3964, 4306, 4369, 4388, 4703, 4775, 4882, 4982, 5279, 5305, 5306, 5818, 8042]

def TT : ℕ := Tlist.foldl (fun acc t => acc ||| 2 ^ t) 0

theorem hM : M = TT := by decide +kernel

theorem fold_bit (L : List ℕ) (a n : ℕ) :
    (L.foldl (fun acc t => acc ||| 2 ^ t) a).testBit n = true ↔
      a.testBit n = true ∨ n ∈ L := by
  induction L generalizing a with
  | nil => simp
  | cons t L ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons,
      Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h

theorem M_bit (n : ℕ) : M.testBit n = true ↔
    n < 8043 ∧ (B 7).testBit n = true ∧ Mlow.testBit n = false := by
  simp only [M, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  cases (B 7).testBit n <;> cases Mlow.testBit n <;> simp

theorem Mlow_bit (n : ℕ) : Mlow.testBit n = false ↔ ∀ j < 7, (B j).testBit n = false := by
  simp only [Mlow, Nat.testBit_or, Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ j hj
    interval_cases j <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h 0 (by norm_num), h 1 (by norm_num)⟩, h 2 (by norm_num)⟩, h 3 (by norm_num)⟩,
      h 4 (by norm_num)⟩, h 5 (by norm_num)⟩, h 6 (by norm_num)⟩

theorem inA_iff_T (n : ℕ) (hn : n ≤ 8042) : inA018890 n ↔ n ∈ Tlist := by
  rw [inA_iff n (by omega), ← Mlow_bit]
  have h1 := M_bit n
  rw [hM, TT, fold_bit, Nat.zero_testBit] at h1
  simp only [Bool.false_eq_true, false_or] at h1
  rw [h1]
  constructor
  · intro h
    exact ⟨by omega, h.1, h.2⟩
  · intro h
    exact ⟨h.2.1, h.2.2⟩

set_option maxHeartbeats 0 in
theorem solve : (inA018890 8042 ∧ ∀ n, inA018890 n → n ≤ 8042) →
    {p : ℕ | p.Prime ∧ inA018890 p} = shown := by
  rintro ⟨-, hmax⟩
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hA⟩
    have hT := (inA_iff_T p (hmax p hA)).1 hA
    simp only [Tlist, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (norm_num at hp; done)
      | (simp [shown]; done)
  · intro hs
    simp only [shown, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by norm_num, (inA_iff_T _ (by norm_num)).2 (by decide +kernel)⟩

end A245229Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a245229.main := A245229Aux.solve
