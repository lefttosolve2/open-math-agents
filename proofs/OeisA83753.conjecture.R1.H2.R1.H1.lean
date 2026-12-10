import OMAReductions.R_OeisA83753_conjecture_R1_H2_R1

-- Step OeisA83753.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA83753.conjecture.R1.H2.R1
-- Credit: @para1lel
-- H1 := ∀ x e : ℕ, 1 < x → x ≤ 40 → (e = 6 ∨ e = 8 ∨ e = 9) →     Odd (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

open OeisA83753

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem bounded_composite_powers :
    ∀ x : Fin 41, 1 < x.val →
      ∀ e : Fin 10, (e.val = 6 ∨ e.val = 8 ∨ e.val = 9) →
      (Nat.digits 10 (x.val ^ e.val)).length % 2 = 1 →
      ¬ IsDecimalPalindrome (x.val ^ e.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H2_R1.H1 := by
  intro x e hx hxMax he hOdd
  have heMax : e < 10 := by omega
  have hParity : (Nat.digits 10 (x ^ e)).length % 2 = 1 := by
    obtain ⟨k, hk⟩ := hOdd
    omega
  exact bounded_composite_powers ⟨x, Nat.lt_succ_of_le hxMax⟩ hx ⟨e, heMax⟩ he hParity

