import OMAReductions.R_OeisA218585_conjecture_1_R2
import Mathlib

-- Step OeisA218585.conjecture_1.R2.H1: hypothesis H1 of reduction OeisA218585.conjecture_1.R2

/-!
# OeisA218585.conjecture_1.R2.H1

Finite check: for each `2 ≤ n ≤ 100`, `n ≠ 8`, a listed `x` in `[1, n / 2]` makes
`x ^ 2 + x * (n - x) + (n - x) ^ 2` prime (trial division in the kernel), so the sum defining
`OeisA218585.a n` has a positive term.
-/

namespace A218585W

def W : List ℕ := [0, 0, 1, 1, 1, 2, 1, 1, 0, 1, 3, 2, 5, 1, 3, 1, 1, 5, 1, 3, 3, 1, 1, 2, 7, 1, 3, 5, 1, 2, 7, 3, 3, 7, 1, 3, 7, 4, 5, 1, 3, 3, 1, 4, 5, 4, 3, 5, 5, 4, 9, 1, 3, 2, 5, 1, 9, 4, 1, 3, 1, 3, 5, 1, 7, 2, 5, 1, 9, 5, 1, 2, 1, 3, 11, 2, 1, 2, 1, 1, 11, 1, 7, 6, 5, 7, 5, 4, 3, 12, 1, 1, 9, 2, 3, 2, 5, 3, 3, 4, 1]

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def chk (n : ℕ) : Bool :=
  decide (1 ≤ W.getD n 0) && decide (W.getD n 0 ≤ n / 2) &&
    ptest (W.getD n 0 ^ 2 + W.getD n 0 * (n - W.getD n 0) + (n - W.getD n 0) ^ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_all : ∀ n < 101, 2 ≤ n → n ≠ 8 → chk n = true := by
  decide +kernel

lemma pos_of (n x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ n / 2)
    (hp : Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2)) : 0 < OeisA218585.a n := by
  unfold OeisA218585.a
  have hmem : x ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨hx1, hx2⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem)
  show 0 < (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0)
  rw [if_pos hp]
  norm_num

end A218585W

open A218585W in
theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro n h2 h100 h8
  have h := chk_all n (by omega) h2 h8
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2'⟩, hp⟩ := h
  exact pos_of n _ h1 h2' ((ptest_iff _).mp hp)
