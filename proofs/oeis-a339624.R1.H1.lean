import OMAReductions.R_oeis_a339624_R1
import Mathlib

-- Step oeis-a339624.R1.H1: all n ^ k in the box are checked by the kernel with a fuel-bounded digit function proved equal to Nat.digits.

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
theorem OMA.solution : OMA.R_oeis_a339624_R1.H1 := by
  have key : ∀ n < 26, ∀ k < 13, n ^ k < 10 ^ 20 ∧ (2 ≤ n → 5 ≤ k → (dig 10 20 (n ^ k)).reverse ≠ dig 10 20 (n ^ k)) := by decide +kernel
  intro n hn k hk
  simp only [Finset.mem_Icc] at hn hk
  obtain ⟨a, b⟩ := key n (by omega) k (by omega)
  unfold OMA.S_oeis_a339624.Pal; rw [← dig_eq 10 (by norm_num) 20 _ a]; exact b hn.1 hk.1
