import OMAStatements.S_mse_3021103
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3021103.main := by
  intro a h0 h1 h2 hrec
  have key : ∀ n, a n ≤ 2 ^ n ∧ (2 ≤ n → a n < 2 ^ n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | k
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · show a (k + 3) ≤ 2 ^ (k + 3) ∧ (2 ≤ k + 3 → a (k + 3) < 2 ^ (k + 3))
        have e : a (k + 3) = a (k + 2) + a (k + 1) + 2 * a k := hrec (k + 3) (by omega)
        have i2 := (ih (k + 2) (by omega)).2 (by omega)
        have i1 := (ih (k + 1) (by omega)).1
        have i0 := (ih k (by omega)).1
        have p : 2 ^ (k + 3) = 2 ^ (k + 2) + 2 ^ (k + 1) + 2 * 2 ^ k := by ring
        have hlt : a (k + 3) < 2 ^ (k + 3) := by
          rw [e, p]
          first | omega | linarith
        exact ⟨hlt.le, fun _ => hlt⟩
  intro n hn
  exact (key n).2 hn
