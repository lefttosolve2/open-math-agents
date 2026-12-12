import OMAReductions.R_oeis_a067182_R1_H1_R1_H2_R2

-- Credit: @billylubanski
open OMA.S_oeis_a067182

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a067182.R1.lean#L9-L12 (via LTS Wiki)
private theorem peel (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  cases x with
  | zero => simp [digitSum]
  | succ x => unfold digitSum; rw [Nat.digits_add_two_add_one 8 x, List.sum_cons]

-- Return an out-of-range upper bound when the fuel runs out.
private def scan : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x =>
    if x = 0 then 0 else x%10 + (x/10)%10 + (x/100)%10 + (x/1000)%10 + scan k (x/10000)

private def cert : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, n, x, y =>
    (decide (50 ≤ x % 100) || decide (scan 320 x ≤ n + 92)) && cert k (n+1) y (x+y)

private lemma scan_upper (k x : ℕ) : digitSum x ≤ scan k x := by
  induction k generalizing x with
  | zero =>
    change digitSum x ≤ x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hz : x = 0
      · simp [hz,digitSum]
      rw [peel]
      have := ih (x/10) (by omega)
      omega
  | succ k ih =>
    by_cases hx : x = 0
    · simp [hx, digitSum, scan]
    rw [scan, if_neg hx, peel x, peel (x/10), peel (x/10/10), peel (x/10/10/10)]
    norm_num only [Nat.div_div_eq_div_mul]
    have := ih (x/10000)
    omega

private lemma check_sound (k m : ℕ)
    (h : cert k m (Nat.fib m) (Nat.fib (m+1)) = true) :
    ∀ n, m ≤ n → n < m+k → Nat.fib n % 100 < 50 → digitSum (Nat.fib n) ≤ n+92 := by
  induction k generalizing m with
  | zero => intros; omega
  | succ k ih =>
    rw [cert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      ← Nat.fib_add_two] at h
    intro n hl hu hm
    by_cases he : m = n
    · subst n
      exact (scan_upper _ _).trans (h.1.resolve_left (by omega))
    · exact ih (m+1) h.2 n (by omega) (by omega) hm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem checked : cert 6000 0 0 1 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a067182_R1_H1_R1_H2_R2.H3 := by
  intro n hn hs
  exact check_sound 6000 0 checked n (Nat.zero_le _) hn hs
