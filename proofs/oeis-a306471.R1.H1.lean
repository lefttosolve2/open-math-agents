import OMAReductions.R_oeis_a306471_R1

-- Target and representation predicate from the merged A306471 statement and R1 reduction.
-- Source: open-math-agents, Apache-2.0.
open OMA.S_oeis_a306471

namespace A306471Prefix

private abbrev Tuple := ℕ × ℕ × ℕ × ℕ

private theorem le_term (v k : ℕ) : v ≤ (v + k).choose (k + 1) := by
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    rw [Nat.succ_add, Nat.choose_succ_succ]
    change v ≤ (v + k).choose k.succ at ih
    have := Nat.choose_pos (show k ≤ v + k by omega)
    omega

private theorem finite_reps (n : ℕ) :
    {t : Tuple | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (Set.finite_Iic ((n, n, n, n) : Tuple)).subset
  rintro ⟨w, x, y, z⟩ h
  change (2*w+1).choose 2 + (x+2).choose 3 + (y+3).choose 4 + (z+4).choose 5 = n at h
  change w ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have hw := le_term (2*w) 1
  have hx := le_term x 2
  have hy := le_term y 3
  have hz := le_term z 4
  norm_num1 at hw hx hy hz
  omega

private def spread (f : ℕ → ℕ) (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: l => (b <<< f i) ||| spread f b l

private theorem spread_sound {f : ℕ → ℕ} {b n : ℕ} {l : List ℕ}
    (h : (spread f b l).testBit n = true) :
    ∃ i ∈ l, ∃ m, b.testBit m = true ∧ m + f i = n := by
  induction l with
  | nil => simp [spread] at h
  | cons i l ih =>
    simp only [spread, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hi, hb⟩ | hl
    · exact ⟨i, List.mem_cons_self, n - f i, hb, by omega⟩
    · obtain ⟨j, hj, m, hm, he⟩ := ih hl
      exact ⟨j, List.mem_cons_of_mem _ hj, m, hm, he⟩

private def wTerm (w : ℕ) := Nat.fast_choose (2*w+1) 2
private def xTerm (x : ℕ) := Nat.fast_choose (x+2) 3
private def yTerm (y : ℕ) := Nat.fast_choose (y+3) 4
private def zTerm (z : ℕ) := Nat.fast_choose (z+4) 5

private def wMask := spread wTerm 1 (List.range 71)
private def wxMask := spread xTerm wMask (List.range 39)
private def wxyMask := spread yTerm wxMask (List.range 21)
private def parityMask (r : ℕ) :=
  spread (fun i ↦ zTerm (2*i+r)) wxyMask (List.range (8-r))

private theorem represented {r n : ℕ} (h : (parityMask r).testBit n = true) :
    ∃ w x y i, P n w x y (2*i+r) := by
  obtain ⟨i, _, s, hs, he⟩ := spread_sound h
  obtain ⟨y, _, t, ht, hy⟩ := spread_sound hs
  obtain ⟨x, _, u, hu, hx⟩ := spread_sound ht
  obtain ⟨w, _, v, hv, hw⟩ := spread_sound hu
  have hv0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hv
  refine ⟨w, x, y, i, ?_⟩
  unfold P
  rw [Nat.choose_eq_fast_choose]
  change wTerm w + xTerm x + yTerm y + zTerm (2*i+r) = n
  change s + zTerm (2*i+r) = n at he
  omega

-- The four exceptional bits are handled separately, including the unused index zero.
private def extra : ℕ := 2^0 ||| 2^18 ||| 2^55 ||| 2^524

private theorem coverage :
    ((parityMask 0 &&& parityMask 1) ||| extra) % 2^10001 = 2^10001 - 1 := by
  simp only [extra, ← Nat.one_shiftLeft]
  decide +kernel

end A306471Prefix

open A306471Prefix

theorem OMA.solution : OMA.R_oeis_a306471_R1.H1 := by
  intro n hn hcap
  apply (Set.one_lt_ncard (finite_reps n)).2
  by_cases h18 : n = 18
  · subst n
    refine ⟨(1,0,3,0), ?_, (1,2,2,2), ?_, by decide⟩ <;> rfl
  by_cases h55 : n = 55
  · subst n
    refine ⟨(0,4,4,0), ?_, (2,2,4,2), ?_, by decide⟩ <;> rfl
  by_cases h524 : n = 524
  · subst n
    refine ⟨(1,4,9,2), ?_, (8,3,6,6), ?_, by decide⟩ <;> rfl
  have hbits := congrArg (fun b : ℕ ↦ b.testBit n) coverage
  have hn0 : 0 ≠ n := by omega
  have hlim : n < 10001 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hlim,
    decide_true, Bool.true_and, extra, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow,
    hn0, Ne.symm h18, Ne.symm h55, Ne.symm h524, decide_false,
    Bool.or_self, Bool.or_false, Bool.and_eq_true] at hbits
  obtain ⟨w, x, y, i, hi⟩ := represented hbits.1
  obtain ⟨w', x', y', j, hj⟩ := represented hbits.2
  refine ⟨(w,x,y,2*i+0), hi, (w',x',y',2*j+1), hj, ?_⟩
  intro heq
  have he := congrArg (fun t : Tuple ↦ t.2.2.2) heq
  change 2*i+0 = 2*j+1 at he
  omega
