import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H2 := by
  intro p c hp hcarry
  rcases hcarry with ⟨j, _, hj⟩
  by_contra hno
  push_neg at hno
  have hbound : ∀ m : ℕ, 2 * (c % p ^ m) < p ^ m := by
    intro m
    induction m with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      have hpm : 0 < p ^ m := pow_pos hp.pos m
      have hsplit : c % p ^ (m + 1) = p ^ m * ((c / p ^ m) % p) + c % p ^ m := by
        set q := c / p ^ m
        set rem := c % p ^ m
        have h1 : c = p ^ m * q + rem := (Nat.div_add_mod c (p ^ m)).symm
        have h2 : q = p * (q / p) + q % p := (Nat.div_add_mod q p).symm
        have h3 : c = p ^ (m + 1) * (q / p) + (p ^ m * (q % p) + rem) := by
          calc c = p ^ m * q + rem := h1
            _ = p ^ m * (p * (q / p) + q % p) + rem := congrArg (fun x => p ^ m * x + rem) h2
            _ = p ^ m * p * (q / p) + (p ^ m * (q % p) + rem) := by ring
            _ = p ^ (m + 1) * (q / p) + (p ^ m * (q % p) + rem) := by rw [← pow_succ]
        have hrem_lt : rem < p ^ m := Nat.mod_lt c hpm
        have hq_lt : q % p < p := Nat.mod_lt q hp.pos
        have hlt : p ^ m * (q % p) + rem < p ^ (m + 1) := by
          rw [pow_succ]
          have : q % p + 1 ≤ p := hq_lt
          nlinarith
        rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hdig : 2 * ((c / p ^ m) % p) < p := hno m
      have hpow : p ^ (m + 1) = p ^ m * p := pow_succ p m
      nlinarith
  exact absurd hj (not_le.mpr (hbound j))
