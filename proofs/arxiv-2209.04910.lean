import OMAStatements.S_arxiv_2209_04910
import Mathlib

-- Via cube roots of unity: a root x gives w = (3x - 1)/2 with w² + w + 1 = 0, an element of
-- order 3, so 3 ∣ q - 1. Conversely, if 3 ∣ q - 1 = |Fˣ|, Cauchy gives w of order 3, and
-- x = (2w + 1)/3 is a root; the roots are then exactly x and -x, which differ as char F ≠ 2.

namespace OMA.Proof_arxiv_2209_04910

theorem main_proof : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F % 2 = 1 →
      (Fintype.card F % 3 = 2 → ∀ x : F, 3 * x ^ 2 + 1 ≠ 0) ∧
      (Fintype.card F % 3 = 1 →
        (Finset.univ.filter (fun x : F => 3 * x ^ 2 + 1 = 0)).card = 2) := by
  intro F _ _ _ hodd
  have hchar : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_iff_char_two.1 h
    omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  refine ⟨fun hq x hx => ?_, fun hq => ?_⟩
  · have h3 : (3 : F) ≠ 0 := by
      intro h3
      rw [h3] at hx
      simp at hx
    set w : F := (3 * x - 1) / 2 with hw
    have hw2 : w ^ 2 + w + 1 = 0 := by
      rw [hw]
      field_simp
      linear_combination 3 * hx
    have hw1 : w ≠ 1 := by
      intro h
      rw [h] at hw2
      apply h3
      linear_combination hw2
    have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw2
    have hord : orderOf w = 3 := by
      haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime hw3 hw1
    have hw0 : w ≠ 0 := by
      intro h
      rw [h] at hw3
      simp at hw3
    have hdvd : orderOf w ∣ Fintype.card F - 1 :=
      orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one w hw0)
    rw [hord] at hdvd
    omega
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hdvd : 3 ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units]
      omega
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
    set w : F := (u : F) with hw
    have hw3 : w ^ 3 = 1 := by
      have := pow_orderOf_eq_one u
      rw [hu] at this
      rw [hw, ← Units.val_pow_eq_pow_val, this, Units.val_one]
    have hw1 : w ≠ 1 := by
      intro h
      have : u = 1 := Units.val_eq_one.1 h
      rw [this, orderOf_one] at hu
      omega
    have hw2 : w ^ 2 + w + 1 = 0 := by
      have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hw1
      · exact h
    have h3 : (3 : F) ≠ 0 := by
      intro h3
      apply hw1
      have : (w - 1) ^ 2 = 0 := by linear_combination hw2 - w * h3
      exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)
    set x : F := (2 * w + 1) / 3 with hx
    have hxr : 3 * x ^ 2 + 1 = 0 := by
      rw [hx]
      field_simp
      linear_combination 4 * hw2
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hxr
      simp at hxr
    have hxn : x ≠ -x := by
      intro h
      apply hx0
      have : 2 * x = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h2
      · exact h'
    have hset : Finset.univ.filter (fun y : F => 3 * y ^ 2 + 1 = 0) = {x, -x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hy
        have : y ^ 2 = x ^ 2 := by
          have : 3 * (y ^ 2 - x ^ 2) = 0 := by linear_combination hy - hxr
          rcases mul_eq_zero.1 this with h' | h'
          · exact absurd h' h3
          · exact sub_eq_zero.1 h'
        exact sq_eq_sq_iff_eq_or_eq_neg.1 this
      · rintro (h | h)
        · rw [h]; exact hxr
        · rw [h]; linear_combination hxr
    rw [hset, Finset.card_pair hxn]

end OMA.Proof_arxiv_2209_04910

open OMA.Proof_arxiv_2209_04910 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main := main_proof
