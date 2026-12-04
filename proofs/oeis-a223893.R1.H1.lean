import OMAReductions.R_oeis_a223893_R1

-- Step oeis-a223893.R1.H1: hypothesis H1 of reduction oeis-a223893.R1
-- Credit: @walterreade

namespace OeisA223893R1H1

private def aTab : List ℕ := [0, 0, 0, 0, 0, 0, 0, 7, 3, 2, 3, 11, 5, 13, 3, 2, 3, 17, 5, 19, 3, 2, 3, 23, 5, 2, 3, 3, 5, 29, 7, 31, 3, 2, 3, 3, 5, 37, 7, 2, 3, 41, 5, 43, 3, 2, 3, 47, 5, 2, 3, 3, 5, 53, 7, 2, 3, 3, 5, 59, 7, 61, 3, 2, 3, 3, 5, 67, 7, 2, 3, 71, 5, 73, 3, 2, 3, 3, 5, 79, 7, 2, 3, 83, 5, 2, 3, 3, 5, 89, 7, 2, 3, 3, 5, 3, 7, 97, 19, 2, 3, 101, 5, 103, 3, 2, 3, 107, 5, 109, 3, 2, 3, 113, 5, 2, 3, 3, 5, 3, 7, 3, 13, 3, 11, 3, 13, 127, 19, 2, 3, 131, 5, 2, 3, 3, 5, 137, 7, 139, 3, 2, 3, 3, 5, 3, 7, 3, 11, 149, 11, 151, 3, 2, 3, 3, 5, 157, 7, 2, 3, 3, 5, 163, 7, 2, 3, 167, 5, 2, 3, 3, 5, 173, 7, 2, 3, 3, 5, 179, 7, 181, 3, 2, 3, 3, 5, 3, 7, 3, 11, 191, 11, 193, 3, 2, 3, 197, 5, 199, 3]
private def bTab : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 7, 0, 7, 0, 11, 13, 13, 0, 13, 0, 17, 19, 19, 0, 19, 23, 23, 5, 23, 0, 23, 0, 29, 31, 31, 13, 31, 0, 31, 37, 37, 0, 37, 0, 41, 43, 43, 0, 43, 47, 47, 5, 47, 0, 47, 53, 53, 7, 53, 0, 53, 0, 59, 61, 61, 19, 61, 0, 61, 67, 67, 0, 67, 0, 71, 73, 73, 7, 73, 0, 73, 79, 79, 0, 79, 83, 83, 5, 83, 0, 83, 89, 89, 7, 89, 13, 89, 0, 79, 97, 97, 0, 97, 0, 101, 103, 103, 0, 103, 0, 107, 109, 109, 0, 109, 113, 113, 5, 113, 7, 113, 5, 109, 7, 113, 13, 113, 0, 109, 127, 127, 0, 127, 131, 131, 5, 131, 0, 131, 0, 137, 139, 139, 13, 139, 5, 139, 5, 137, 0, 139, 0, 149, 151, 151, 13, 151, 0, 151, 157, 157, 7, 157, 0, 157, 163, 163, 0, 163, 167, 167, 5, 167, 0, 167, 173, 173, 7, 173, 0, 173, 0, 179, 181, 181, 19, 181, 5, 181, 5, 179, 0, 181, 0, 191, 193, 193, 0, 193, 0, 197]
private def cTab : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79, 0, 0, 0, 0, 0, 83, 0, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 109, 0, 109, 0, 113, 0, 113, 0, 109, 0, 0, 0, 0, 0, 0, 0, 0, 0, 127, 0, 0, 0, 0, 0, 0, 0, 127, 0, 137, 0, 139, 0, 0, 0, 0, 0, 0, 0, 139, 0, 0, 0, 0, 0, 151, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 167, 0, 0, 0, 0, 0, 0, 0, 163, 0, 179, 0, 181, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def checkOne (n : ℕ) : Bool :=
  if n ≤ 6 then true else
  let a := aTab.getD n 0
  let b := bTab.getD n 0
  let c := cTab.getD n 0
  if b == 0 then
    decide a.Prime && (a == n)
  else if c == 0 then
    decide a.Prime && decide b.Prime && (a < b) && (a + b == n)
  else
    decide a.Prime && decide b.Prime && decide c.Prime && (a < b) && (b < c) && (a + b + c == n)

private lemma checkAll : (List.range 201).all checkOne = true := by
  decide +kernel

end OeisA223893R1H1

theorem OMA.solution : OMA.R_oeis_a223893_R1.H1 := by
  intro n hle hgt
  have h1 := List.all_eq_true.mp OeisA223893R1H1.checkAll n (List.mem_range.mpr (by omega))
  simp only [OeisA223893R1H1.checkOne, show ¬ (n ≤ 6) by omega, ite_false] at h1
  set a := OeisA223893R1H1.aTab.getD n 0
  set b := OeisA223893R1H1.bTab.getD n 0
  set c := OeisA223893R1H1.cTab.getD n 0
  by_cases hb : b = 0
  · simp only [hb, beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h1
    refine ⟨{a}, by simp, ?_, by simp [h1.2]⟩
    intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact h1.1
  · simp only [show (b == 0) = false from beq_false_of_ne hb, Bool.false_eq_true, ite_false] at h1
    by_cases hc : c = 0
    · simp only [hc, beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h1
      rcases h1 with ⟨⟨⟨hap, hbp⟩, hab⟩, hsum⟩
      have hne : a ≠ b := by omega
      refine ⟨{a, b}, ?_, ?_, ?_⟩
      · rw [Finset.card_pair hne]; omega
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      · rw [Finset.sum_pair hne]; exact hsum
    · simp only [show (c == 0) = false from beq_false_of_ne hc, Bool.false_eq_true, ite_false,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      rcases h1 with ⟨⟨⟨⟨⟨hap, hbp⟩, hcp⟩, hab⟩, hbc⟩, hsum⟩
      have hab' : a ≠ b := by omega
      have hac' : a ≠ c := by omega
      have hbc' : b ≠ c := by omega
      refine ⟨{a, b, c}, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hbc']
        simp [hab', hac']
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · rw [Finset.sum_insert, Finset.sum_pair hbc']
        · omega
        · simp [hab', hac']
