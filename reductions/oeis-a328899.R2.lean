import OMAStatements.S_oeis_a328899
import Mathlib

/-! Consecutive record indices can be certified by disjoint finite gaps.
The first new gap uses the exact scores at 660 and 840. The earlier record
indices are due to Chai Wah Wu. -/

namespace OMA.R_oeis_a328899_R2
open OMA.S_oeis_a328899
open scoped Classical

def H1 : Prop := IsRecord 660 ∧ Nat.count IsRecord 660 = 22

def H2 : Prop := ∀ k, 660 < k → k < 840 → (repunit k).primeFactors.card ≤ 63

def H3 : Prop := ∀ pair ∈ ([(840,1260),(1260,1680),(1680,1980),(1980,2520),(2520,3360),(3360,3780),(3780,3960),(3960,4620),(4620,5040),(5040,6300),(6300,7560),(7560,9240),(9240,10080)] : List (ℕ × ℕ)),
  (repunit pair.1).primeFactors.card < (repunit pair.2).primeFactors.card ∧
    ∀ k, pair.1 < k → k < pair.2 → (repunit k).primeFactors.card ≤ (repunit pair.1).primeFactors.card

def H4 : Prop := (repunit 660).primeFactors.card = 63 ∧ (repunit 840).primeFactors.card = 73

theorem next_record {b e r : ℕ} (hb : IsRecord b) (hc : Nat.count IsRecord b = r)
    (hbe : b < e) (rise : (repunit b).primeFactors.card < (repunit e).primeFactors.card)
    (gap : ∀ k, b < k → k < e → (repunit k).primeFactors.card ≤ (repunit b).primeFactors.card) :
    IsRecord e ∧ Nat.count IsRecord e = r+1 := by
  classical
  constructor
  · refine ⟨by omega,fun j hj hje => ?_⟩
    rcases lt_trichotomy j b with h | h | h
    · exact lt_trans (hb.2 j hj h) rise
    · simpa [h] using rise
    · exact lt_of_le_of_lt (gap j h hje) rise
  · have hn : ∀ k, b < k → k < e → ¬ IsRecord k := by
      intro k hbk hke hk
      exact (not_lt_of_ge (gap k hbk hke)) (hk.2 b hb.1 hbk)
    have aux : ∀ k, b+1 ≤ k → k ≤ e → Nat.count IsRecord k = r+1 := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hlo hhi
        by_cases he : k = b
        · subst k
          exact (Nat.count_succ_eq_succ_count hb).trans (by rw [hc])
        · exact (Nat.count_succ_eq_count (hn k (by omega) (by omega))).trans (ih (by omega) (by omega))
    exact aux e (by omega) le_rfl

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a328899.main := by
  classical
  intro first gap later scores
  have r24 := next_record first.1 first.2 (e := 840) (by decide)
    (by rw [scores.1,scores.2]; decide)
    (fun k h₁ h₂ => by rw [scores.1]; exact gap k h₁ h₂)
  have g25 := later (840,1260) (by decide)
  have r25 := next_record r24.1 r24.2 (e := 1260) (by decide) g25.1 g25.2
  have g26 := later (1260,1680) (by decide)
  have r26 := next_record r25.1 r25.2 (e := 1680) (by decide) g26.1 g26.2
  have g27 := later (1680,1980) (by decide)
  have r27 := next_record r26.1 r26.2 (e := 1980) (by decide) g27.1 g27.2
  have g28 := later (1980,2520) (by decide)
  have r28 := next_record r27.1 r27.2 (e := 2520) (by decide) g28.1 g28.2
  have g29 := later (2520,3360) (by decide)
  have r29 := next_record r28.1 r28.2 (e := 3360) (by decide) g29.1 g29.2
  have g30 := later (3360,3780) (by decide)
  have r30 := next_record r29.1 r29.2 (e := 3780) (by decide) g30.1 g30.2
  have g31 := later (3780,3960) (by decide)
  have r31 := next_record r30.1 r30.2 (e := 3960) (by decide) g31.1 g31.2
  have g32 := later (3960,4620) (by decide)
  have r32 := next_record r31.1 r31.2 (e := 4620) (by decide) g32.1 g32.2
  have g33 := later (4620,5040) (by decide)
  have r33 := next_record r32.1 r32.2 (e := 5040) (by decide) g33.1 g33.2
  have g34 := later (5040,6300) (by decide)
  have r34 := next_record r33.1 r33.2 (e := 6300) (by decide) g34.1 g34.2
  have g35 := later (6300,7560) (by decide)
  have r35 := next_record r34.1 r34.2 (e := 7560) (by decide) g35.1 g35.2
  have g36 := later (7560,9240) (by decide)
  have r36 := next_record r35.1 r35.2 (e := 9240) (by decide) g36.1 g36.2
  have g37 := later (9240,10080) (by decide)
  have r37 := next_record r36.1 r36.2 (e := 10080) (by decide) g37.1 g37.2
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have he := Nat.nth_count r24.1
    rw [r24.2] at he
    exact he
  · have he := Nat.nth_count r25.1
    rw [r25.2] at he
    exact he
  · have he := Nat.nth_count r26.1
    rw [r26.2] at he
    exact he
  · have he := Nat.nth_count r27.1
    rw [r27.2] at he
    exact he
  · have he := Nat.nth_count r28.1
    rw [r28.2] at he
    exact he
  · have he := Nat.nth_count r29.1
    rw [r29.2] at he
    exact he
  · have he := Nat.nth_count r30.1
    rw [r30.2] at he
    exact he
  · have he := Nat.nth_count r31.1
    rw [r31.2] at he
    exact he
  · have he := Nat.nth_count r32.1
    rw [r32.2] at he
    exact he
  · have he := Nat.nth_count r33.1
    rw [r33.2] at he
    exact he
  · have he := Nat.nth_count r34.1
    rw [r34.2] at he
    exact he
  · have he := Nat.nth_count r35.1
    rw [r35.2] at he
    exact he
  · have he := Nat.nth_count r36.1
    rw [r36.2] at he
    exact he
  · have he := Nat.nth_count r37.1
    rw [r37.2] at he
    exact he

end OMA.R_oeis_a328899_R2
