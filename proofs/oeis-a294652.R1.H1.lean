import OMAReductions.R_oeis_a294652_R1

namespace DigitSumWindow

def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 10 + ds f (n / 10)

theorem ds_spec : ∀ f n : ℕ, n < 10 ^ f → (Nat.digits 10 n).sum = ds f n := by
  intro f
  induction f with
  | zero =>
    intro n h
    have : n = 0 := by simpa using h
    subst this
    simp [ds]
  | succ f ih =>
    intro n h
    unfold ds
    split
    · rename_i z
      simp [z]
    · rename_i z
      rw [Nat.digits_def' (by omega : 1 < 10) (Nat.pos_of_ne_zero z), List.sum_cons,
        ih (n / 10) (by rw [pow_succ] at h; omega)]

def ok (k : ℕ) : Bool := decide (4 ^ k - 1 < 10 ^ 302) && decide (ds 302 (4 ^ k - 1) < 3 * k)

set_option maxRecDepth 100000 in
theorem table : ∀ i < 14, ok (447 + i) = true := by decide +kernel

end DigitSumWindow

theorem OMA.solution : OMA.R_oeis_a294652_R1.H1 := by
  intro k h1 h2
  have h := DigitSumWindow.table (k - 447) (by omega)
  rw [show 447 + (k - 447) = k by omega] at h
  unfold DigitSumWindow.ok at h
  rw [Bool.and_eq_true] at h
  have a := of_decide_eq_true h.1
  have b := of_decide_eq_true h.2
  unfold OMA.S_oeis_a294652.digsum
  rw [DigitSumWindow.ds_spec 302 _ a]
  exact b
