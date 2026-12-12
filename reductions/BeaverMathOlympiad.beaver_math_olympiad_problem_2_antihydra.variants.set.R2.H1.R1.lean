import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2
import Mathlib

/-! Count predecessors of terms congruent to two modulo four. -/
-- Source: reductions/BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R2.lean

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2_H1_R1

/-- Control visits to residue seven by visits to residue four. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ n, Even (a n) →
      Nat.count (fun i => a i % 8 = 7) n ≤ 2 * Nat.count (fun i => a i % 8 = 4) n

/-- Control visits to residue four by visits to residue zero. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ n, Even (a n) →
      Nat.count (fun i => a i % 8 = 4) n ≤ 2 * Nat.count (fun i => a i % 8 = 0) n

private lemma update (x : ℕ) :
    2 * (if x % 4 = 2 then 1 else 0) + (if x % 8 = 4 then 1 else 0) +
      2 * (if x % 8 = 0 then 1 else 0) + (if (3 * x / 2) % 4 = 2 then 1 else 0) =
    2 * (if Even x then 1 else 0) + (if x % 8 = 7 then 1 else 0) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 8 ∧ x = 8 * q + r :=
    ⟨x / 8, x % 8, Nat.mod_lt _ (by decide), by omega⟩
  have h2 : (8 * q + r) % 2 = r % 2 := by omega
  have h4 : (8 * q + r) % 4 = r % 4 := by omega
  have h8 : (8 * q + r) % 8 = r := by omega
  have hs : (3 * (8 * q + r) / 2) % 4 = (3 * r / 2) % 4 := by
    have e1 : 3 * (8 * q + r) = 3 * r + 2 * (4 * (3 * q)) := by ring
    rw [e1, Nat.add_mul_div_left (3 * r) (4 * (3 * q)) (by decide : 0 < 2),
      Nat.add_mul_mod_self_left]
  simp only [Nat.even_iff, h2, h4, h8, hs]
  interval_cases r <;> decide

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2.H1 := by
  intro h1 h2 a h0 step n hn
  have aux (m : ℕ) :
      3 * Nat.count (fun i => a i % 4 = 2) m + Nat.count (fun i => a i % 8 = 4) m +
        2 * Nat.count (fun i => a i % 8 = 0) m + (if a m % 4 = 2 then 1 else 0) =
      2 * Nat.count (fun i => Even (a i)) m + Nat.count (fun i => a i % 8 = 7) m := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      simp only [Nat.count_succ, step m]
      have h := update (a m)
      omega
  have h7 := h1 a h0 step n hn
  have h4 := h2 a h0 step n hn
  have h := aux n
  omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2_H1_R1
