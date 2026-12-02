import OMAStatements.S_mo_202788
import Mathlib

theorem OMA.pow8 {F : Type} [Field F] (x : F) (h8 : x ^ 8 = x) (t : ℕ) : x ^ (8 ^ t) = x := by
  induction t with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, h8]

theorem OMA.solution : type_of% @OMA.S_mo_202788.main := by
  intro F _ _ q hq
  have h0 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
  rw [hq] at h0
  push_cast at h0
  have h2 : (2 : F) = 0 := pow_eq_zero_iff'.mp h0 |>.1
  have hadd : ∀ x y : F, (x + y) ^ 4 + (x + y) ^ 2 + (x + y)
      = (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y) := by
    intro x y
    linear_combination (2*x^3*y+3*x^2*y^2+2*x*y^3+x*y) * h2
  refine ⟨hadd, ?_⟩
  intro h3
  apply Function.Injective.bijective_of_finite
  have hker : ∀ x : F, x ^ 4 + x ^ 2 + x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hc : x ^ 3 + x + 1 = 0 := by
      have : x * (x ^ 3 + x + 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hne
      · exact h
    have h7 : x ^ 7 = 1 := by
      linear_combination (x^4+x^2+x+1)*hc - (x^5+x^4+x^3+x^2+x+1)*h2
    have h8 : x ^ 8 = x := by linear_combination x * h7
    have hp : x ^ (2 ^ q) = x := by rw [← hq]; exact FiniteField.pow_card x
    obtain ⟨t, ht | ht⟩ : ∃ t, q = 3 * t + 1 ∨ q = 3 * t + 2 := by
      refine ⟨q / 3, ?_⟩; omega
    · have e : (2:ℕ) ^ q = 8 ^ t * 2 := by rw [ht, pow_succ, pow_mul]; norm_num
      rw [e, pow_mul, OMA.pow8 x h8 t] at hp
      have hx1 : x = 1 := by
        have : x * (x - 1) = 0 := by linear_combination hp
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hne
        · linear_combination h
      subst hx1
      have : (1:F) = 0 := by linear_combination hc - h2
      exact one_ne_zero this
    · have e : (2:ℕ) ^ q = 8 ^ t * 4 := by rw [ht, pow_add, pow_mul]; norm_num
      rw [e, pow_mul, OMA.pow8 x h8 t] at hp
      have : x * (x ^ 3 - 1) = 0 := by linear_combination hp
      rcases mul_eq_zero.mp this with h | h
      · exact hne h
      · exact hne (by linear_combination hc - h - h2)
  intro a b hab
  have : (a - b) ^ 4 + (a - b) ^ 2 + (a - b) = 0 := by
    have := hadd (a - b) b
    simp only [sub_add_cancel] at this
    simp only at hab
    linear_combination hab - this
  exact sub_eq_zero.mp (hker _ this)
