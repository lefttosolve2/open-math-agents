import OMAReductions.R_oeis_a121111_R1
import Mathlib

namespace DigCore

/-- Fuel-bounded base-`b` digits (structural recursion, kernel friendly). -/
def dg (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % b :: dg b f (n / b)

theorem dg_eq (b : ℕ) (hb : 2 ≤ b) : ∀ f n, n < b ^ f → dg b f n = Nat.digits b n := by
  intro f
  induction f with
  | zero =>
    intro n h
    have : n = 0 := by simpa using h
    subst this; simp [dg]
  | succ f ih =>
    intro n h
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · rw [dg, if_neg h0, Nat.digits_def' (by omega) (Nat.pos_of_ne_zero h0)]
      congr 1
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc n < b ^ (f + 1) := h
        _ = b ^ f * b := pow_succ b f

end DigCore

namespace OMAFaddatA121111

open DigCore

def dp' (x : ℕ) : ℕ := (dg 10 20 x).prod

def chk : ℕ → ℕ → Bool
  | 0, x => decide (x < 10)
  | k + 1, x => decide (x < 10 ^ 20) && chk k (dp' x)

theorem chk_sound : ∀ k x, chk k x = true → OMA.S_oeis_a121111.dp^[k] x < 10 := by
  intro k
  induction k with
  | zero => intro x h; simpa [chk] using h
  | succ k ih =>
    intro x h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply]
    have e : OMA.S_oeis_a121111.dp x = dp' x := by
      unfold OMA.S_oeis_a121111.dp dp'
      rw [dg_eq 10 (by norm_num) 20 x h.1]
    rw [e]
    exact ih _ h.2

set_option maxRecDepth 100000 in
theorem table : (List.range 301).all (fun n => chk 11 n) = true := by decide +kernel

end OMAFaddatA121111

theorem OMA.solution : OMA.R_oeis_a121111_R1.H1 := by
  intro n hn _ _
  exact OMAFaddatA121111.chk_sound 11 n
    (List.all_eq_true.mp OMAFaddatA121111.table n (List.mem_range.mpr (by omega)))
