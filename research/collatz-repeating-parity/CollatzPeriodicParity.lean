import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

namespace CollatzPeriodicParity

theorem block_identity (a d c : ℤ) (x : ℕ → ℤ)
    (m : ℕ) (step : ∀ j < m, d * x (j + 1) = a * x j + c) :
    d ^ m * ((d - a) * x m - c) = a ^ m * ((d - a) * x 0 - c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have scaled :
        d * ((d - a) * x (m + 1) - c) = a * ((d - a) * x m - c) := by
      calc
        _ = (d - a) * (d * x (m + 1)) - d * c := by ring
        _ = (d - a) * (a * x m + c) - d * c := by rw [step m (Nat.lt_succ_self m)]
        _ = _ := by ring
    calc
      _ = d ^ m * (d * ((d - a) * x (m + 1) - c)) := by rw [pow_succ, mul_assoc]
      _ = a * (d ^ m * ((d - a) * x m - c)) := by rw [scaled]; ring
      _ = _ := by rw [ih (fun j hj => step j (Nat.lt_trans hj (Nat.lt_succ_self m))), pow_succ]; ring

theorem block_divisibility (a d c : ℤ) (x : ℕ → ℤ)
    (m : ℕ) (step : ∀ j < m, d * x (j + 1) = a * x j + c)
    (coprime : IsCoprime (d ^ m) (a ^ m)) :
    d ^ m ∣ (d - a) * x 0 - c := by
  apply coprime.dvd_of_dvd_mul_left
  rw [← block_identity a d c x m step]
  exact dvd_mul_right _ _

#print axioms block_identity
#print axioms block_divisibility

end CollatzPeriodicParity
