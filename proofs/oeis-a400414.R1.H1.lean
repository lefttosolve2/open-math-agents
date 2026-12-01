import OMAReductions.R_oeis_a400414_R1

namespace A8A400414

open OMA.S_oeis_a400414

lemma sInf_eq (b q : ℕ) (hq : q.Prime) (hb : b < q) (h : ∀ r, b < r → r < q → ¬ r.Prime) :
    sInf {x : ℕ | x.Prime ∧ b < x} = q := by
  apply le_antisymm
  · exact Nat.sInf_le (show q ∈ {x : ℕ | x.Prime ∧ b < x} from ⟨hq, hb⟩)
  · apply le_csInf (show ({x : ℕ | x.Prime ∧ b < x} : Set ℕ).Nonempty from ⟨q, hq, hb⟩)
    rintro x ⟨hx, hbx⟩
    by_contra hc
    push Not at hc
    exact h x hbx hc hx

lemma adv (p b q : ℕ)
    (hbound : (if Odd (Nat.count Nat.Prime p + 1) then 2 * p else p / 2) = b) (hq : q.Prime)
    (hb : b < q) (h : ∀ r, b < r → r < q → ¬ r.Prime) : advance p = q := by
  show sInf {x : ℕ | x.Prime ∧ (if Odd (Nat.count Nat.Prime p + 1) then 2 * p else p / 2) < x} = q
  rw [hbound]
  exact sInf_eq b q hq hb h

lemma a11 : advance 11 = 23 :=
  adv 11 22 23 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; omega)

lemma a23 : advance 23 = 47 :=
  adv 23 46 47 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; omega)

lemma a47 : advance 47 = 97 :=
  adv 47 94 97 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

lemma a97 : advance 97 = 197 :=
  adv 97 194 197 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

lemma a197 : advance 197 = 397 :=
  adv 197 394 397 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

lemma a397 : advance 397 = 199 :=
  adv 397 198 199 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; omega)

lemma a199 : advance 199 = 101 :=
  adv 199 99 101 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

lemma a101 : advance 101 = 53 :=
  adv 101 50 53 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

lemma a53 : advance 53 = 29 :=
  adv 53 26 29 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

lemma a29 : advance 29 = 17 :=
  adv 29 14 17 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

lemma a17 : advance 17 = 37 :=
  adv 17 34 37 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

lemma a37 : advance 37 = 19 :=
  adv 37 18 19 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; omega)

lemma a19 : advance 19 = 11 :=
  adv 19 9 11 (by decide +kernel) (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

end A8A400414

open OMA.S_oeis_a400414 A8A400414

theorem OMA.solution : OMA.R_oeis_a400414_R1.H1 := by
  constructor
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, a11, a23, a47, a97,
      a197, a397, a199, a101, a53, a29, a17, a37, a19]
  · have hr : Finset.range 13 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
    rw [hr]
    simp only [Finset.image_insert, Finset.image_singleton, Function.iterate_succ_apply',
      Function.iterate_zero_apply, a11, a23, a47, a97, a197, a397, a199, a101, a53, a29, a17,
      a37, a19]
    decide
