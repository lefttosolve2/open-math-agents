import OMAReductions.R_oeis_a077402_R1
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

namespace OMAFaddatA077402

open DigCore OMA.S_oeis_a077402

def st (x : ℕ) : ℕ := x + Nat.ofDigits 3 (dg 3 80 x).reverse

def ok (x : ℕ) : Bool := decide (x < 3 ^ 80) && ((dg 3 80 x).reverse != dg 3 80 x)

def walk : ℕ → ℕ → Bool
  | 0, x => ok x
  | k + 1, x => ok x && walk k (st x)

theorem ok_sound (x : ℕ) (h : ok x = true) : ¬ isPalBase3 x ∧ revAdd3 x = st x := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  have e := dg_eq 3 (by norm_num) 80 x h.1
  rw [e] at h
  refine ⟨fun hp => h.2 hp, ?_⟩
  unfold revAdd3 st
  rw [e]

theorem walk_sound : ∀ K x, walk K x = true → ∀ k ≤ K, ¬ isPalBase3 (revAdd3^[k] x) := by
  intro K
  induction K with
  | zero =>
    intro x h k hk
    have : k = 0 := by omega
    subst this
    exact (ok_sound x h).1
  | succ K ih =>
    intro x h k hk
    simp only [walk, Bool.and_eq_true] at h
    rcases k with _ | k
    · exact (ok_sound x h.1).1
    · rw [Function.iterate_succ_apply, (ok_sound x h.1).2]
      exact ih _ h.2 k (by omega)

set_option maxRecDepth 100000 in
theorem table : walk 50 103 = true := by decide +kernel

end OMAFaddatA077402

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  intro k hk
  exact OMAFaddatA077402.walk_sound 50 103 OMAFaddatA077402.table k hk
