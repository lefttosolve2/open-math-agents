import OMAReductions.R_OeisA83753_conjecture_R1_H2_R1

-- Step OeisA83753.conjecture.R1.H2.R1.H2: hypothesis H2 of reduction OeisA83753.conjecture.R1.H2.R1
-- Credit: @para1lel
-- H2 := ∀ x e : ℕ, 40 < x → x ≤ 100 → (e = 6 ∨ e = 8 ∨ e = 9) →     Odd (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

open OeisA83753

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem bounded_composite_powers :
    ∀ i : Fin 60, ∀ e : Fin 10, (e.val = 6 ∨ e.val = 8 ∨ e.val = 9) →
      (Nat.digits 10 ((i.val + 41) ^ e.val)).length % 2 = 1 →
      ¬ IsDecimalPalindrome ((i.val + 41) ^ e.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H2_R1.H2 := by
  intro x e hx hxMax he hOdd
  have hi : x - 41 < 60 := by omega
  have heMax : e < 10 := by omega
  have hBase : x - 41 + 41 = x := by omega
  have hParity : (Nat.digits 10 (x ^ e)).length % 2 = 1 := by
    obtain ⟨k, hk⟩ := hOdd
    omega
  have h := bounded_composite_powers ⟨x - 41, hi⟩ ⟨e, heMax⟩ he
  change ((Nat.digits 10 ((x - 41 + 41) ^ e)).length % 2 = 1 →
    ¬ IsDecimalPalindrome ((x - 41 + 41) ^ e)) at h
  rw [hBase] at h
  exact h hParity

