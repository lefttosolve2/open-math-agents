import OMAReductions.R_oeis_a004642_R2
import Mathlib

/-!
A search by repeated division by 3 looks for a zero among the lowest 30 ternary digits of
2 ^ n; a hit is a member of the digit list. The kernel runs the search for every n from 16 to
1457.
-/

namespace A004642Bounded

/-- Some digit of `q` in base `b`, among the lowest `f` ones, equals `d`. -/
private def hd (b d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q => (decide (q ≠ 0) && (q % b == d)) || hd b d f (q / b)

private theorem hd_sound (b d : ℕ) (hb : 2 ≤ b) :
    ∀ f q : ℕ, hd b d f q = true → d ∈ Nat.digits b q := by
  intro f
  induction f with
  | zero => intro q h; simp [hd] at h
  | succ f ih =>
    intro q h
    simp only [hd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · rcases h with ⟨h0, _⟩ | h
      · exact absurd rfl h0
      · simpa using ih _ h
    · rw [Nat.digits_def' (by omega) hpos, List.mem_cons]
      rcases h with ⟨_, h⟩ | h
      · exact Or.inl h.symm
      · exact Or.inr (ih _ h)

private def chkAll : ℕ → Bool
  | 0 => true
  | n + 1 => (decide (n ≤ 15) || hd 3 0 30 (2 ^ n)) && chkAll n

private theorem chkAll_spec : ∀ N : ℕ, chkAll N = true →
    ∀ n : ℕ, 15 < n → n < N → hd 3 0 30 (2 ^ n) = true := by
  intro N
  induction N with
  | zero => intro _ n _ h; omega
  | succ N ih =>
    intro h n lo hn
    simp only [chkAll, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with lt | rfl
    · exact ih h.2 n lo lt
    · rcases h.1 with h0 | h0
      · omega
      · exact h0

private theorem all_ok : chkAll 1458 = true := by decide +kernel

end A004642Bounded

theorem OMA.solution : OMA.R_oeis_a004642_R2.H1 := by
  intro n lo hi
  exact A004642Bounded.hd_sound 3 0 (by norm_num) 30 _
    (A004642Bounded.chkAll_spec 1458 A004642Bounded.all_ok n lo (by omega))
