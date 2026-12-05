import OMAReductions.R_oeis_a362001_R1
import Mathlib

-- Step oeis-a362001.R1.H1: the 23 cases are checked by the kernel with a fuel-bounded digit function proved equal to Nat.digits.

namespace OMAHelp_dig
def dig (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else x % b :: dig b f (x / b)
lemma dig_eq (b : ℕ) (hb : 1 < b) : ∀ f x, x < b ^ f → dig b f x = Nat.digits b x := by
  intro f
  induction f with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    subst this; simp [dig]
  | succ f ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [dig]
    · rw [Nat.digits_def' hb (Nat.pos_of_ne_zero h0)]
      simp only [dig, if_neg h0]
      rw [ih (x / b) (by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hx; exact hx)]
end OMAHelp_dig

open OMAHelp_dig in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a362001_R1.H1 := by
  have key : ∀ i < 23, (328 + i) ^ 2 < 10 ^ 7 ∧ 2 ^ (328 + i) < 10 ^ 110 ∧ (dig 10 7 ((328 + i) ^ 2)).Sublist (dig 10 110 (2 ^ (328 + i))) := by decide +kernel
  intro k hk
  simp only [Finset.mem_Icc] at hk
  obtain ⟨a, b, c⟩ := key (k - 328) (by omega)
  rw [show 328 + (k - 328) = k by omega] at a b c
  rw [← dig_eq 10 (by norm_num) 7 _ a, ← dig_eq 10 (by norm_num) 110 _ b]; exact c
