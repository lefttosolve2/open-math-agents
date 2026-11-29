import OMAStatements.S_oeis_a376452

/-!
# Disproof of OEIS A376452 conjecture

The conjecture asserts that `{b (n + 1) - b n : n ≥ 1} = {2, 3, 4, 5}`, where `b n` is the `n`-th
natural number whose greedy quarter-square representation (A376450) does not end in 0.

We disprove this by showing that `104080799` and `104080805` are consecutive elements of the
sequence `b`: `lastDigit 104080799 = 1`, `lastDigit m = 0` for `104080800 ≤ m ≤ 104080804`, and
`lastDigit 104080805 = 1`. Hence `6` lies in the set of consecutive differences, contradicting
equality with `{2, 3, 4, 5}`.
-/

namespace OMA.S_oeis_a376452.Disproof

private lemma getLastD_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (hl : l ≠ []) (d : α) :
    (a :: l).getLastD d = l.getLastD d := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

private lemma digits_ne_nil {k r : ℕ} (hk : 1 ≤ k) : digits k r ≠ [] := by
  cases k with
  | zero => omega
  | succ k => simp [digits]

private lemma q_mono {a b : ℕ} (h : a ≤ b) : q a ≤ q b := by
  unfold q
  gcongr

private lemma digits_step {k r : ℕ} (hk : 1 ≤ k) :
    (digits (k + 1) r).getLastD 0 = (digits k (r % q k)).getLastD 0 := by
  simp only [digits]
  exact getLastD_cons_of_ne_nil _ (digits_ne_nil hk) 0

private lemma digits_skip {m k r : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hr : r < q m) :
    (digits k r).getLastD 0 = (digits m r).getLastD 0 := by
  induction hmk with
  | refl => rfl
  | @step k hmk ih =>
    rw [digits_step (le_trans hm hmk)]
    have hrk : r < q k := lt_of_lt_of_le hr (q_mono hmk)
    rw [Nat.mod_eq_of_lt hrk, ih]

private lemma digits_one (r : ℕ) : (digits 1 r).getLastD 0 = r := by
  simp [digits, q]

private lemma digits_zero {k : ℕ} (hk : 1 ≤ k) : (digits k 0).getLastD 0 = 0 := by
  rw [digits_skip (m := 1) le_rfl hk (by norm_num [q]), digits_one]

private lemma digits_reduce {k j r r' : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k)
    (hlt : r < q (j + 1)) (hmod : r % q j = r') :
    (digits k r).getLastD 0 = (digits j r').getLastD 0 := by
  rw [digits_skip (m := j + 1) (by omega) hjk hlt, digits_step hj, hmod]

private lemma lastDigit_104080799 : lastDigit 104080799 = 1 := by
  unfold lastDigit
  rw [digits_reduce (j := 20401) (r' := 10197) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 199) (r' := 97) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 17) (r' := 7) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 3) (r' := 1) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_skip (m := 1) le_rfl (by omega) (by norm_num [q]), digits_one]

private lemma lastDigit_104080800 : lastDigit 104080800 = 0 := by
  unfold lastDigit
  rw [digits_reduce (j := 20401) (r' := 10198) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 199) (r' := 98) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 17) (r' := 8) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 3) (r' := 2) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 1) (r' := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_one 0

private lemma lastDigit_104080801 : lastDigit 104080801 = 0 := by
  unfold lastDigit
  rw [digits_reduce (j := 20401) (r' := 10199) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 199) (r' := 99) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 17) (r' := 9) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 4) (r' := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_zero (by omega)

private lemma lastDigit_104080802 : lastDigit 104080802 = 0 := by
  unfold lastDigit
  rw [digits_reduce (j := 20401) (r' := 10200) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 199) (r' := 100) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 18) (r' := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_zero (by omega)

private lemma lastDigit_104080803 : lastDigit 104080803 = 0 := by
  unfold lastDigit
  rw [digits_reduce (j := 20401) (r' := 10201) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_reduce (j := 200) (r' := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_zero (by omega)

private lemma lastDigit_104080804 : lastDigit 104080804 = 0 := by
  unfold lastDigit
  rw [digits_reduce (j := 20402) (r' := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_zero (by omega)

private lemma lastDigit_104080805 : lastDigit 104080805 = 1 := by
  unfold lastDigit
  rw [digits_reduce (j := 20402) (r' := 1) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [digits_skip (m := 1) le_rfl (by omega) (by norm_num [q]), digits_one]

private lemma not_main :
    ¬ ({d : ℤ | ∃ n : ℕ, 1 ≤ n ∧ d = (b (n + 1) : ℤ) - (b n : ℤ)} = ({2, 3, 4, 5} : Set ℤ)) := by
  classical
  intro hmain
  let P : ℕ → Prop := fun m => lastDigit m ≠ 0
  have h799 : P 104080799 := by simp [P, lastDigit_104080799]
  have h800 : ¬ P 104080800 := by simp [P, lastDigit_104080800]
  have h801 : ¬ P 104080801 := by simp [P, lastDigit_104080801]
  have h802 : ¬ P 104080802 := by simp [P, lastDigit_104080802]
  have h803 : ¬ P 104080803 := by simp [P, lastDigit_104080803]
  have h804 : ¬ P 104080804 := by simp [P, lastDigit_104080804]
  have h805 : P 104080805 := by simp [P, lastDigit_104080805]
  let c : ℕ := Nat.count P 104080799
  have hcount : Nat.count P 104080805 = c + 1 := by
    have h1 : Nat.count P 104080800 = c + 1 := by
      simpa [c, h799] using Nat.count_succ P 104080799
    have h2 : Nat.count P 104080801 = c + 1 := by
      simpa [h1, h800] using Nat.count_succ P 104080800
    have h3 : Nat.count P 104080802 = c + 1 := by
      simpa [h2, h801] using Nat.count_succ P 104080801
    have h4 : Nat.count P 104080803 = c + 1 := by
      simpa [h3, h802] using Nat.count_succ P 104080802
    have h5 : Nat.count P 104080804 = c + 1 := by
      simpa [h4, h803] using Nat.count_succ P 104080803
    simpa [h5, h804] using Nat.count_succ P 104080804
  have hbn : b (c + 1) = 104080799 := by
    change Nat.nth P ((c + 1) - 1) = 104080799
    simpa [c] using Nat.nth_count h799
  have hbn1 : b (c + 1 + 1) = 104080805 := by
    change Nat.nth P ((c + 1 + 1) - 1) = 104080805
    simpa [hcount] using Nat.nth_count h805
  have hmem : (6 : ℤ) ∈ {d : ℤ | ∃ n : ℕ, 1 ≤ n ∧ d = (b (n + 1) : ℤ) - (b n : ℤ)} := by
    refine ⟨c + 1, Nat.succ_pos c, ?_⟩
    rw [hbn, hbn1]
    norm_num
  rw [hmain] at hmem
  norm_num at hmem

end OMA.S_oeis_a376452.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376452.main) :=
  OMA.S_oeis_a376452.Disproof.not_main
