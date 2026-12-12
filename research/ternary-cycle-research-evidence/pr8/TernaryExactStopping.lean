import Lean.Elab.Tactic.Omega

namespace TernaryExactStopping

inductive ZeroRun : Nat → Nat → Nat → Prop
  | nil (x : Nat) : ZeroRun 0 x x
  | cons (k a last : Nat) : ZeroRun k (4*a) last → ZeroRun (k+1) (3*a) last

theorem zero_run (k u : Nat) : ZeroRun k (3^k*u) (4^k*u) := by
  induction k generalizing u with
  | zero => simpa using ZeroRun.nil u
  | succ k ih =>
    have tail : ZeroRun k (4*(3^k*u)) (4^k*(4*u)) := by
      simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using ih (4*u)
    simpa [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
      using ZeroRun.cons k (3^k*u) (4^k*(4*u)) tail

theorem four_power_mod_three (k : Nat) : 4^k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem three_power_mod_seven_ne_zero (k : Nat) : 3^k % 7 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

theorem class_witness : ∀ r c : Fin 7, r.val ≠ 0 →
    ∃ u : Fin 21, u.val % 3 = 1 ∧ (r.val*u.val) % 7 = c.val := by
  decide

theorem exact_stopping_in_each_class (k : Nat) (c : Fin 7) (hk : 0 < k) :
    ∃ x last : Nat, 2 ≤ x ∧ x % 7 = c.val ∧ ZeroRun k x last ∧ last % 3 = 1 := by
  let r : Fin 7 := ⟨3^k % 7, Nat.mod_lt _ (by decide)⟩
  obtain ⟨u, hu, hc⟩ := class_witness r c (three_power_mod_seven_ne_zero k)
  refine ⟨3^k*u.val, 4^k*u.val, ?_, ?_, zero_run k u.val, ?_⟩
  · have up : 1 ≤ u.val := by omega
    have kp : 3 ≤ 3^k := by
      cases k with
      | zero => omega
      | succ j =>
        rw [Nat.pow_succ]
        have hp : 0 < 3^j := Nat.pow_pos (by decide)
        omega
    exact Nat.le_trans (by omega : 2 ≤ 3^k)
      (Nat.le_trans (by simp : 3^k ≤ 3^k*1) (Nat.mul_le_mul_left _ up))
  · rw [Nat.mul_mod]
    simpa [r, Nat.mul_mod] using hc
  · rw [Nat.mul_mod, four_power_mod_three, hu]

#print axioms exact_stopping_in_each_class
end TernaryExactStopping
