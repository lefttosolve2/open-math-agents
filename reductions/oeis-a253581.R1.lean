import OMAStatements.S_oeis_a253581

/-!
# A253581 via first arrivals in a binary block
Source: https://oeis.org/A253581 and https://oeis.org/A252867
Credit: @treybeathard-jpg

A value strictly between H and 2H, for H = 2^k, is early if H itself
has not appeared yet. We also admit ordinary arrivals from below H when
the older term contains two or more bits. The two questions concern the order of arrivals
and the union of the preceding two terms, respectively. Neither asserts
that a prescribed mask occurs as an intersection. Both are open here.

The early case uses greedy minimality. If the older
of the previous terms shared its high bit with the new value, H alone
would have been a smaller admissible choice. For a low bit of the new
value the younger term is excluded, so coverage forces the older term.
-/

namespace OMA.R_oeis_a253581_R1

open OMA.S_oeis_a253581

private lemma read_term (n : ℕ) : c n = (terms n).getD 2 0 := by
  have len (r : ℕ) : (terms r).length = r+3 := by
    induction r with
    | zero => rfl
    | succ r ih => simp only [terms, List.length_cons, ih]
  unfold c
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_reverse' (i := n) (j := 2) (by rw [len])]

private lemma high_off (n k m : ℕ) (hm : 0 < m) (hmk : m < 2^k)
    (hy : c (n+3) = 2^k + m) (arrival : 2^k ∉ terms n ∨ (c (n+1) < 2^k ∧ ∀ d : ℕ, c (n+1) ≠ 2^d)) :
    (c (n+1)).testBit k = false ∧ (2^k+m) &&& c (n+2) = 0 := by
  let S : Set ℕ := {v | v ∉ terms n ∧ v &&& c (n+1) ≠ 0 ∧ v &&& c (n+2) = 0}
  have he : sInf S = 2^k+m := by
    rw [read_term] at hy
    unfold S
    rw [read_term (n+1), read_term (n+2)]
    exact hy
  have hs : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at he
    omega
  have hmem : 2^k+m ∈ S := he ▸ Nat.sInf_mem hs
  have sep : (2^k+m) &&& c (n+2) = 0 := hmem.2.2
  refine ⟨?_, sep⟩
  rcases arrival with unused | low
  case inr => exact Nat.testBit_lt_two_pow low.1
  have high : (2^k + m).testBit k = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hmk]; rfl
  have hz : (c (n+2)).testBit k = false := by
    have e := congrArg (fun t : ℕ => t.testBit k) sep
    simpa only [Nat.testBit_and, high, Bool.true_and, Nat.zero_testBit] using e
  cases h : (c (n+1)).testBit k with
  | false => rfl
  | true =>
    have hne : 2^k &&& c (n+1) ≠ 0 := by
      intro e
      have e' := congrArg (fun t : ℕ => t.testBit k) e
      simp [h] at e'
    have heq : 2^k &&& c (n+2) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases e : k = i
      · subst i; simp [hz]
      · simp [Nat.testBit_two_pow_of_ne e]
    have le := Nat.sInf_le (s := S) (m := 2^k) ⟨unused, hne, heq⟩
    omega

/-- Every positive offset occurs in some dyadic block either before its
initial power of two or upon arrival from a smaller, nonsingleton label
two places back. The prefix through n+2 is stored newest first. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ∃ n k : ℕ,
    m < 2^k ∧ c (n+3) = 2^k + m ∧
    (2^k ∉ terms n ∨ (c (n+1) < 2^k ∧ ∀ d : ℕ, c (n+1) ≠ 2^d))

/-- Before either kind of arrival, the two preceding terms cover the
entire low block of bit positions, including positions absent from the arrival. -/
def H2 : Prop := ∀ n k : ℕ, 2^k < c (n+3) → c (n+3) < 2^(k+1) →
    (2^k ∉ terms n ∨ (c (n+1) < 2^k ∧ ∀ d : ℕ, c (n+1) ≠ 2^d)) →
    ∀ j < k,
      (c (n+1)).testBit j = true ∨ (c (n+2)).testBit j = true

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253581.main := by
  intro order cover m
  by_cases hm : m = 0
  · subst m
    refine ⟨0, ?_⟩
    simp only [a, Nat.land_eq, show c 0 = 0 by rfl, Nat.zero_and]
  obtain ⟨n,k,hsmall,hy,hfresh⟩ := order m (by omega)
  obtain ⟨off,sep⟩ := high_off n k m (by omega) hsmall hy hfresh
  have both := cover n k (by omega) (by rw [pow_succ]; omega) hfresh
  refine ⟨n+1, ?_⟩
  change c (n+1) &&& c (n+3) = m
  rw [hy]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  rcases lt_trichotomy j k with lt | eq | gt
  · rw [Nat.testBit_two_pow_add_gt lt]
    rcases both j lt with hx | hz
    · simp [hx]
    · have e := congrArg (fun t : ℕ => t.testBit j) sep
      have z : m.testBit j = false := by
        simpa only [Nat.testBit_and, Nat.testBit_two_pow_add_gt lt, hz,
          Bool.and_true, Nat.zero_testBit] using e
      simp [z]
  · subst j; simp [off, Nat.testBit_lt_two_pow hsmall]
  · have tiny : 2^k + m < 2^j := by
      have le : 2^(k+1) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) gt
      rw [pow_succ] at le
      omega
    simp [Nat.testBit_lt_two_pow tiny,
      Nat.testBit_lt_two_pow (show m < 2^j by omega)]

end OMA.R_oeis_a253581_R1
