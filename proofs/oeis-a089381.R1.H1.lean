import OMAReductions.R_oeis_a089381_R1
import Mathlib

-- Step oeis-a089381.R1.H1: each k <= 30 reaches a 2-cycle within three steps; the iterates are computed by the kernel with a fuel-bounded digit reversal proved equal to rev.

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
namespace OMAHelp_dig
open OMA.S_oeis_a089381
def PC (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else m + Nat.ofDigits 10 (dig 10 20 m).reverse
lemma P_eq (m : ℕ) (h : m < 10 ^ 20) : P m = PC m := by
  unfold P PC rev
  rw [dig_eq 10 (by norm_num) 20 m h]
lemma iter_eq : ∀ n x, (∀ j < n, PC^[j] x < 10 ^ 20) → P^[n] x = PC^[n] x := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x (fun j hj => h j (by omega))]
    exact P_eq _ (h n (by omega))
def II : List ℕ := [0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 2, 0, 1, 3, 3, 0, 1, 1, 1, 0, 1, 2, 1, 3, 1, 1, 1, 2]
end OMAHelp_dig

open OMAHelp_dig OMA.S_oeis_a089381 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a089381_R1.H1 := by
  have key : ∀ k < 31, 1 ≤ k → (∀ j < II.getD k 0 + 2, PC^[j] k < 10 ^ 20) ∧ PC^[II.getD k 0 + 2] k = PC^[II.getD k 0] k := by decide +kernel
  intro k h1 h2
  obtain ⟨a, b⟩ := key k (by omega) h1
  refine ⟨II.getD k 0, 2, by norm_num, ?_⟩
  rw [iter_eq _ _ a, iter_eq _ _ (fun j hj => a j (by omega)), b]
