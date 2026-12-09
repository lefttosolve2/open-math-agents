import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA.A380494Low

open OMA.S_oeis_a380494
open OMA.R_oeis_a380494_R1_H2_R1_H1_R1

private def known : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 14, 18, 20, 15, 21, 28, 11,
   27, 30, 32, 36, 40, 25, 48, 13, 35, 45, 50, 42, 49, 56, 60, 63, 70, 64,
   22, 55, 33, 77, 75, 26, 54, 80, 72, 90, 100, 34, 88, 17, 81, 110, 39, 52,
   96, 112, 65, 84, 78, 128, 108, 120, 44, 99, 19, 66]

private def hist : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => known[n + 1]! :: hist n

private def smallT (p : ℕ) : ℕ :=
  if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else
  if p = 7 then 6 else if p = 11 then 19 else if p = 13 then 27 else
  if p = 17 then 51 else if p = 19 then 66 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sInf_eq_of_min {s : Set ℕ} {m : ℕ} (hm : m ∈ s)
    (hmin : ∀ x ∈ s, m ≤ x) : sInf s = m := by
  apply le_antisymm
  · exact Nat.sInf_le hm
  · exact hmin _ (Nat.sInf_mem ⟨m, hm⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem next_hist (n : ℕ) (hn : n < 67) :
    OMA.S_oeis_a380494.next (hist n) = known[n + 1]! := by
  interval_cases n <;> all_goals
    rw [OMA.S_oeis_a380494.next]
    apply sInf_eq_of_min
    · norm_num [hist, known, Nat.digits, Nat.digitsAux]
    · intro x hx
      norm_num [hist, known, Nat.digits, Nat.digitsAux] at hx ⊢
      omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem terms_hist : ∀ n, n ≤ 67 →
    OMA.S_oeis_a380494.terms n = hist n := by
  intro n
  induction n with
  | zero =>
      intro _
      rfl
  | succ n ih =>
      intro hn
      have hn' : n < 67 := by omega
      rw [OMA.S_oeis_a380494.terms, ih (by omega), next_hist n hn']
      rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem a_2_from_hist : OMA.S_oeis_a380494.a 2 = 2 := by
  rw [OMA.S_oeis_a380494.a, if_neg (by norm_num : 2 ≠ 0), terms_hist 2 (by norm_num)]
  norm_num [hist, known]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem a_3_from_hist : OMA.S_oeis_a380494.a 3 = 3 := by
  rw [OMA.S_oeis_a380494.a, if_neg (by norm_num : 3 ≠ 0), terms_hist 3 (by norm_num)]
  norm_num [hist, known]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem a_5_from_hist : OMA.S_oeis_a380494.a 5 = 5 := by
  rw [OMA.S_oeis_a380494.a, if_neg (by norm_num : 5 ≠ 0), terms_hist 5 (by norm_num)]
  norm_num [hist, known]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem a_7_from_hist : OMA.S_oeis_a380494.a 7 = 7 := by
  rw [OMA.S_oeis_a380494.a, if_neg (by norm_num : 7 ≠ 0), terms_hist 7 (by norm_num)]
  norm_num [hist, known]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem a_20_from_hist : OMA.S_oeis_a380494.a 20 = 11 := by
  rw [OMA.S_oeis_a380494.a, if_neg (by norm_num : 20 ≠ 0), terms_hist 20 (by norm_num)]
  norm_num [hist, known]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem a_28_from_hist : OMA.S_oeis_a380494.a 28 = 13 := by
  rw [OMA.S_oeis_a380494.a, if_neg (by norm_num : 28 ≠ 0), terms_hist 28 (by norm_num)]
  norm_num [hist, known]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem a_52_from_hist : OMA.S_oeis_a380494.a 52 = 17 := by
  rw [OMA.S_oeis_a380494.a, if_neg (by norm_num : 52 ≠ 0), terms_hist 52 (by norm_num)]
  norm_num [hist, known]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem a_67_from_hist : OMA.S_oeis_a380494.a 67 = 19 := by
  rw [OMA.S_oeis_a380494.a, if_neg (by norm_num : 67 ≠ 0), terms_hist 67 (by norm_num)]
  norm_num [hist, known]

end OMA.A380494Low

open OMA.A380494Low
open OMA.S_oeis_a380494
open OMA.R_oeis_a380494_R1_H2_R1_H1_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a380494_R1_H2_R1_H1_R1.H1 := by
  dsimp [OMA.R_oeis_a380494_R1_H2_R1_H1_R1.H1]
  refine ⟨?_, ?_⟩
  · intro p hp hprime
    change OMA.S_oeis_a380494.a (smallT p + 1) = p
    interval_cases p <;>
      norm_num [smallT, a_2_from_hist, a_3_from_hist, a_5_from_hist,
        a_7_from_hist, a_20_from_hist, a_28_from_hist, a_52_from_hist,
        a_67_from_hist] at *
  · intro p q hp hq hpq hq19
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hpBound : p ≤ 18 := by omega
    have hqBound : q ≤ 19 := by omega
    interval_cases p <;> interval_cases q <;> norm_num [smallT] at *
