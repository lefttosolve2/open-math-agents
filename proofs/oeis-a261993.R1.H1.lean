import OMAReductions.R_oeis_a261993_R1

-- Step oeis-a261993.R1.H1: hypothesis H1 of reduction oeis-a261993.R1
-- Credit: @EN1AK

namespace OMA

open OMA.S_oeis_a261993
open scoped BigOperators

@[simp] theorem nth_prime_five' : Nat.nth Nat.Prime 5 = 13 :=
  Nat.nth_count (show Nat.Prime 13 by decide)
@[simp] theorem nth_prime_six' : Nat.nth Nat.Prime 6 = 17 :=
  Nat.nth_count (show Nat.Prime 17 by decide)
@[simp] theorem nth_prime_seven' : Nat.nth Nat.Prime 7 = 19 :=
  Nat.nth_count (show Nat.Prime 19 by decide)
@[simp] theorem nth_prime_eight' : Nat.nth Nat.Prime 8 = 23 :=
  Nat.nth_count (show Nat.Prime 23 by decide)
@[simp] theorem nth_prime_nine' : Nat.nth Nat.Prime 9 = 29 :=
  Nat.nth_count (show Nat.Prime 29 by decide)
@[simp] theorem nth_prime_ten' : Nat.nth Nat.Prime 10 = 31 :=
  Nat.nth_count (show Nat.Prime 31 by decide)
@[simp] theorem nth_prime_eleven' : Nat.nth Nat.Prime 11 = 37 :=
  Nat.nth_count (show Nat.Prime 37 by decide)
@[simp] theorem nth_prime_twelve' : Nat.nth Nat.Prime 12 = 41 :=
  Nat.nth_count (show Nat.Prime 41 by decide)
@[simp] theorem nth_prime_thirteen' : Nat.nth Nat.Prime 13 = 43 :=
  Nat.nth_count (show Nat.Prime 43 by decide)
@[simp] theorem nth_prime_fourteen' : Nat.nth Nat.Prime 14 = 47 :=
  Nat.nth_count (show Nat.Prime 47 by decide)
@[simp] theorem nth_prime_fifteen' : Nat.nth Nat.Prime 15 = 53 :=
  Nat.nth_count (show Nat.Prime 53 by decide)
@[simp] theorem nth_prime_sixteen' : Nat.nth Nat.Prime 16 = 59 :=
  Nat.nth_count (show Nat.Prime 59 by decide)
@[simp] theorem nth_prime_seventeen' : Nat.nth Nat.Prime 17 = 61 :=
  Nat.nth_count (show Nat.Prime 61 by decide)

theorem sum_Icc_one_eq_two_add_one (b : ℕ) (hb : 2 ≤ b) :
    (∑ i ∈ Finset.Icc 1 b, (1 : ℚ) / ((prime i : ℚ) - 1)) =
      (∑ i ∈ Finset.Icc 2 b, (1 : ℚ) / ((prime i : ℚ) - 1)) + 1 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num [Finset.sum_Icc_succ_top, prime]
  | succ b hb ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    ring

end OMA

open OMA OMA.S_oeis_a261993

theorem OMA.solution : OMA.R_oeis_a261993_R1.H1 := by
  intro n hn p hp
  rcases p with ⟨a, b⟩
  have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp hmem.1).1
  have han : a ≤ n := (Finset.mem_Icc.mp hmem.1).2
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hmem.2).1
  have hbn : b ≤ n := (Finset.mem_Icc.mp hmem.2).2
  have hab : a ≤ b := (Finset.mem_filter.mp hp).2
  by_cases ha : a = 1
  · subst a
    by_cases hb : b = 1
    · subst b
      refine ⟨(1, 1), ?_, rfl⟩
      norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · have hb2 : 2 ≤ b := by omega
      refine ⟨(2, b), ?_, ?_⟩
      · norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · rw [sum_Icc_one_eq_two_add_one b hb2, Int.fract_add_one]
  · have ha2 : 2 ≤ a := by omega
    by_cases h55 : a = 5 ∧ b = 5
    · rcases h55 with ⟨rfl, rfl⟩
      refine ⟨(2, 6), ?_, ?_⟩
      · norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · rw [show (∑ i ∈ Finset.Icc 2 6, (1 : ℚ) / ((prime i : ℚ) - 1)) =
          (∑ i ∈ Finset.Icc 5 5, (1 : ℚ) / ((prime i : ℚ) - 1)) + 1 by
            norm_num [Finset.sum_Icc_succ_top, prime], Int.fract_add_one]
    · by_cases h1818 : a = 18 ∧ b = 18
      · rcases h1818 with ⟨rfl, rfl⟩
        refine ⟨(2, 5), ?_, ?_⟩
        · norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          omega
        · rw [show (∑ i ∈ Finset.Icc 2 5, (1 : ℚ) / ((prime i : ℚ) - 1)) =
            (∑ i ∈ Finset.Icc 18 18, (1 : ℚ) / ((prime i : ℚ) - 1)) + 1 by
              norm_num [Finset.sum_Icc_succ_top, prime], Int.fract_add_one]
      · by_cases h618 : a = 6 ∧ b = 18
        · rcases h618 with ⟨rfl, rfl⟩
          refine ⟨(2, 17), ?_, ?_⟩
          · norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            omega
          · rw [show (∑ i ∈ Finset.Icc 2 17, (1 : ℚ) / ((prime i : ℚ) - 1)) =
              (∑ i ∈ Finset.Icc 6 18, (1 : ℚ) / ((prime i : ℚ) - 1)) + 1 by
                norm_num [Finset.sum_Icc_succ_top, prime], Int.fract_add_one]
        · refine ⟨(a, b), ?_, rfl⟩
          apply Finset.mem_filter.mpr
          refine ⟨(Finset.mem_filter.mp hp).1, Or.inr ⟨ha2, hab, ?_, ?_, ?_⟩⟩
          · intro h
            exact h55 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          · intro h
            exact h1818 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          · intro h
            exact h618 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
