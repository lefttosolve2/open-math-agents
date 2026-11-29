import OMAStatements.S_oeis_a376452
import Mathlib

namespace OMA.S_oeis_a376452

def red : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => red k (r % q (k + 1))

lemma last_eq (k r : ℕ) : (digits (k + 1) r).getLastD 0 = red k r := by
  induction k generalizing r with
  | zero => simp [digits, red, q]
  | succ k ih =>
    have h := ih (r % q (k + 1))
    rw [digits] at h ⊢
    rw [digits]
    simpa [red, List.getLastD_cons] using h

lemma q_mono {i j : ℕ} (h : i ≤ j) : q i ≤ q j :=
  Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)

lemma red_stable (j r : ℕ) (hr : r < q (j + 1)) : ∀ k, j ≤ k → red k r = red j r := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have : r < q (k + 1) := lt_of_lt_of_le hr (q_mono (by omega))
    rw [red, Nat.mod_eq_of_lt this, ih]

lemma eval_step (K k r r' : ℕ) (hk : k + 1 ≤ K) (h1 : r < q (k + 2))
    (h2 : r % q (k + 1) = r') : red K r = red k r' := by
  rw [red_stable (k + 1) r h1 K hk, red, h2]

lemma eval_base (K r : ℕ) (h : r < 2) : red K r = r := by
  rw [red_stable 0 r (by simpa [q] using h) K (Nat.zero_le _)]
  rfl

lemma lastDigit_eq (n : ℕ) : lastDigit n = red n n := last_eq n n

lemma v0 : lastDigit 104080799 = 1 := by
  rw [lastDigit_eq, eval_step _ 20400 _ 10197 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 198 _ 97 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 16 _ 7 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 2 _ 1 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_base _ _ (by norm_num)]

lemma v1 : lastDigit 104080800 = 0 := by
  rw [lastDigit_eq, eval_step _ 20400 _ 10198 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 198 _ 98 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 16 _ 8 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 2 _ 2 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 0 _ 0 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_base _ _ (by norm_num)]

lemma v2 : lastDigit 104080801 = 0 := by
  rw [lastDigit_eq, eval_step _ 20400 _ 10199 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 198 _ 99 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 16 _ 9 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 3 _ 0 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_base _ _ (by norm_num)]

lemma v3 : lastDigit 104080802 = 0 := by
  rw [lastDigit_eq, eval_step _ 20400 _ 10200 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 198 _ 100 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 17 _ 0 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_base _ _ (by norm_num)]

lemma v4 : lastDigit 104080803 = 0 := by
  rw [lastDigit_eq, eval_step _ 20400 _ 10201 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_step _ 199 _ 0 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_base _ _ (by norm_num)]

lemma v5 : lastDigit 104080804 = 0 := by
  rw [lastDigit_eq, eval_step _ 20401 _ 0 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_base _ _ (by norm_num)]

lemma v6 : lastDigit 104080805 = 1 := by
  rw [lastDigit_eq, eval_step _ 20401 _ 1 (by norm_num) (by norm_num [q]) (by norm_num [q]),
    eval_base _ _ (by norm_num)]

lemma gap6 (p : ℕ → Prop) [DecidablePred p] (x : ℕ) (hx : p x) (h1 : ¬ p (x + 1))
    (h2 : ¬ p (x + 2)) (h3 : ¬ p (x + 3)) (h4 : ¬ p (x + 4)) (h5 : ¬ p (x + 5))
    (hy : p (x + 6)) :
    Nat.nth p (Nat.count p x) = x ∧ Nat.nth p (Nat.count p x + 1) = x + 6 := by
  refine ⟨Nat.nth_count hx, ?_⟩
  have hc : Nat.count p (x + 6) = Nat.count p x + 1 := by
    rw [show x + 6 = x + 5 + 1 from rfl, Nat.count_succ, if_neg h5,
      show x + 5 = x + 4 + 1 from rfl, Nat.count_succ, if_neg h4,
      show x + 4 = x + 3 + 1 from rfl, Nat.count_succ, if_neg h3,
      show x + 3 = x + 2 + 1 from rfl, Nat.count_succ, if_neg h2,
      show x + 2 = x + 1 + 1 from rfl, Nat.count_succ, if_neg h1,
      Nat.count_succ, if_pos hx]
  rw [← hc]
  exact Nat.nth_count hy

lemma exists_gap (x : ℕ) (hx : lastDigit x ≠ 0) (h1 : lastDigit (x + 1) = 0)
    (h2 : lastDigit (x + 2) = 0) (h3 : lastDigit (x + 3) = 0) (h4 : lastDigit (x + 4) = 0)
    (h5 : lastDigit (x + 5) = 0) (hy : lastDigit (x + 6) ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (6 : ℤ) = (b (n + 1) : ℤ) - (b n : ℤ) := by
  obtain ⟨e1, e2⟩ := gap6 (fun m => lastDigit m ≠ 0) x hx (not_not.mpr h1) (not_not.mpr h2)
    (not_not.mpr h3) (not_not.mpr h4) (not_not.mpr h5) hy
  refine ⟨Nat.count (fun m => lastDigit m ≠ 0) x + 1, Nat.le_add_left _ _, ?_⟩
  have f1 : b (Nat.count (fun m => lastDigit m ≠ 0) x + 1) = x := e1
  have f2 : b (Nat.count (fun m => lastDigit m ≠ 0) x + 1 + 1) = x + 6 := e2
  rw [f1, f2]
  push_cast
  ring

lemma w0 : lastDigit 104080799 ≠ 0 := by rw [v0]; exact one_ne_zero

lemma w6 : lastDigit (104080799 + 6) ≠ 0 := by
  rw [show (104080799 + 6 : ℕ) = 104080805 from rfl, v6]; exact one_ne_zero

end OMA.S_oeis_a376452

open OMA.S_oeis_a376452 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376452.main) := by
  intro h
  have h6 : (6 : ℤ) ∈ {d : ℤ | ∃ n : ℕ, 1 ≤ n ∧ d = (b (n + 1) : ℤ) - (b n : ℤ)} :=
    exists_gap 104080799 w0 v1 v2 v3 v4 v5 w6
  rw [h] at h6
  norm_num at h6
