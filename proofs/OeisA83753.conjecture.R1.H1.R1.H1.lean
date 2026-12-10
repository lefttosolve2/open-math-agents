import OMAReductions.R_OeisA83753_conjecture_R1_H1_R1

open OeisA83753

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem bounded_prime_powers :
    ∀ (x : Fin 16) (p : Fin 20),
      1 < x.val → p.val.Prime → 5 ≤ p.val →
      (Nat.digits 10 (x.val ^ p.val)).length % 2 = 1 →
      ¬ IsDecimalPalindrome (x.val ^ p.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H1_R1.H1 := by
  intro x p hx hxMax hp hpMin hpMax hOdd
  have hParity : (Nat.digits 10 (x ^ p)).length % 2 = 1 := by
    obtain ⟨k, hk⟩ := hOdd
    omega
  exact bounded_prime_powers ⟨x, Nat.lt_succ_of_le hxMax⟩ ⟨p, Nat.lt_succ_of_le hpMax⟩
    hx hp hpMin hParity
