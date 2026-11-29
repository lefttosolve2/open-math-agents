import OMAStatements.S_oeis_a245229
import Mathlib

/-!
Proof of the conditional claim in A245229.

The sums of exactly j positive cubes with bases at most 20 are computed as a bitset R j
(R 0 = 1, R (j+1) = OR over c = 1..20 of R j shifted by c^3); for n <= 8042 every base is at
most 20 since 21^3 > 8042, so bit n of R j says exactly whether n is a sum of j positive cubes. A kernel computation over
n <= 8042 shows that every n that needs exactly 7 cubes is either a shown term or has a small
factor. Under the hypothesis every term of A018890 is at most 8042, which gives the claim.
-/

namespace OMA.A245229Proof

open OMA.S_oeis_a245229

/-- Adding one positive cube with base 1..20, as a step on bitsets: bit n of `F r` is set
iff bit n - c^3 of r is set for some 1 ≤ c ≤ 20 with c^3 ≤ n. -/
def F (r : ℕ) : ℕ := (List.range 20).foldr (fun i acc => acc ||| (r <<< ((i + 1) ^ 3))) 0

/-- Bitset of the sums of j positive cubes with bases at most 20. -/
def R : ℕ → ℕ
  | 0 => 1
  | j + 1 => F (R j)

lemma foldr_testBit (r n : ℕ) (l : List ℕ) :
    (l.foldr (fun i acc => acc ||| (r <<< ((i + 1) ^ 3))) 0).testBit n = true ↔
      ∃ i ∈ l, (i + 1) ^ 3 ≤ n ∧ r.testBit (n - (i + 1) ^ 3) = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Or.inr hi, h⟩
      · exact ⟨a, Or.inl rfl, h⟩
    · rintro ⟨i, hi | hi, h⟩
      · subst hi; exact Or.inr h
      · exact Or.inl ⟨i, hi, h⟩

lemma F_testBit (r n : ℕ) :
    (F r).testBit n = true ↔ ∃ c, 1 ≤ c ∧ c ≤ 20 ∧ c ^ 3 ≤ n ∧ r.testBit (n - c ^ 3) = true := by
  unfold F
  rw [foldr_testBit]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by omega, h⟩
  · rintro ⟨c, h1, h2, h⟩
    refine ⟨c - 1, List.mem_range.2 (by omega), ?_⟩
    rw [Nat.sub_add_cancel h1]; exact h

/-- Sums of exactly j positive cubes with bases at most 20. -/
def small (j n : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = j ∧ (∀ x ∈ L, 0 < x ∧ x ≤ 20) ∧ (L.map (fun x => x ^ 3)).sum = n

lemma R_testBit (j n : ℕ) : (R j).testBit n = true ↔ small j n := by
  induction j generalizing n with
  | zero =>
    simp only [R, Nat.testBit_one_eq_true_iff_self_eq_zero, small]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp, rfl⟩
    · rintro ⟨L, hl, -, hs⟩
      rw [List.length_eq_zero_iff] at hl; subst hl; simpa using hs.symm
  | succ j ih =>
    simp only [R, F_testBit, ih, small]
    constructor
    · rintro ⟨c, h1, h2, h3, L, hl, hb, hs⟩
      refine ⟨c :: L, by simp [hl], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by omega, h2⟩
        · exact hb x hx
      · simp only [List.map_cons, List.sum_cons, hs]; omega
    · rintro ⟨L, hl, hb, hs⟩
      cases L with
      | nil => simp at hl
      | cons c L =>
        have hc := hb c (by simp)
        simp only [List.map_cons, List.sum_cons] at hs
        refine ⟨c, hc.1, hc.2, by omega, L, by simpa using hl,
          fun x hx => hb x (by simp [hx]), by omega⟩

lemma small_iff (j n : ℕ) (hn : n ≤ 8042) : small j n ↔ sumCubes j n := by
  constructor
  · rintro ⟨L, hl, hb, hs⟩
    exact ⟨L, hl, fun x hx => (hb x hx).1, hs⟩
  · rintro ⟨L, hl, hpos, hs⟩
    refine ⟨L, hl, fun x hx => ⟨hpos x hx, ?_⟩, hs⟩
    have : x ^ 3 ≤ n := by
      rw [← hs]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)
    by_contra hc
    push Not at hc
    have : 21 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hc 3
    omega

lemma bit_iff (j n : ℕ) (hn : n ≤ 8042) : (R j).testBit n = true ↔ sumCubes j n := by
  rw [R_testBit, small_iff j n hn]

/-- n needs exactly 7 positive cubes (computed). -/
def needs7 (n : ℕ) : Bool := !((List.range 7).any (fun j => (R j).testBit n)) && (R 7).testBit n

def shownList : List ℕ :=
  [7, 47, 61, 103, 113, 211, 223, 229, 311, 337, 401, 419, 491, 787, 1021, 1453, 1489,
    1697, 2039, 3659, 4703, 5279]

/-- n has a divisor d with 2 ≤ d < n and d < 90. -/
def smallFactor (n : ℕ) : Bool := (List.range 90).any (fun d => 2 ≤ d && d < n && n % d == 0)

lemma table : (List.range 8043).all (fun n => !needs7 n || shownList.contains n || smallFactor n)
    = true := by
  decide +kernel

lemma shown_needs7 : shownList.all needs7 = true := by
  decide +kernel

lemma needs7_iff (n : ℕ) (hn : n ≤ 8042) : needs7 n = true ↔ inA018890 n := by
  simp only [needs7, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    bit_iff 7 n hn, inA018890]
  constructor
  · rintro ⟨h, h7⟩
    refine ⟨h7, fun j hj hs => ?_⟩
    have := h j hj
    rw [(bit_iff j n hn).2 hs] at this
    exact this rfl
  · rintro ⟨h7, h⟩
    refine ⟨fun j hj hb => h j hj ((bit_iff j n hn).1 hb), h7⟩

end OMA.A245229Proof

open OMA.S_oeis_a245229 OMA.A245229Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a245229.main := by
  rintro ⟨-, hlast⟩
  ext p
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, hin⟩
    have hle := hlast p hin
    have h7 := (needs7_iff p hle).2 hin
    have ht := List.all_eq_true.1 table p (List.mem_range.2 (by omega))
    simp only [h7, Bool.not_true, Bool.false_or, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · have : p ∈ shownList := by simpa using ht
      simp only [shownList, List.mem_cons, List.not_mem_nil, or_false] at this
      simp only [shown, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact this
    · exfalso
      obtain ⟨d, -, hd⟩ := List.any_eq_true.1 ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
      obtain ⟨⟨h2, hdp⟩, hmod⟩ := hd
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
  · intro hp
    have hmem : p ∈ shownList := by
      simp only [shown, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      simp only [shownList, List.mem_cons, List.not_mem_nil, or_false]
      exact hp
    have hle : p ≤ 8042 := by
      simp only [shownList, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    refine ⟨?_, (needs7_iff p hle).1 (List.all_eq_true.1 shown_needs7 p hmem)⟩
    simp only [shown, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h <;> subst h <;> norm_num
