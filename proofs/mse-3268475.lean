import OMAStatements.S_mse_3268475
import Mathlib

/-!
# Remainder formula for a finite Collatz trajectory (MSE 3268475)

Proves `2^exponents.sum * m = 3^exponents.length * n + correction exponents` by list
induction on `exponents` and deduces the congruence modulo `n`.
-/

private lemma main_eq : ∀ (exponents : List ℕ) (n m : ℕ),
    OMA.S_mse_3268475.follows exponents n m →
    2 ^ exponents.sum * m = 3 ^ exponents.length * n + OMA.S_mse_3268475.correction exponents := by
  intro exponents
  induction exponents with
  | nil =>
    intro n m h
    unfold OMA.S_mse_3268475.follows at h
    subst h
    simp [OMA.S_mse_3268475.correction]
  | cons e es ih =>
    intro n m h
    obtain ⟨n', hn', hfol⟩ := h
    have hih := ih n' m hfol
    simp only [List.sum_cons, List.length_cons, OMA.S_mse_3268475.correction, pow_add, pow_succ]
    calc 2 ^ e * 2 ^ es.sum * m
        = 2 ^ e * (2 ^ es.sum * m) := by ring
      _ = 2 ^ e * (3 ^ es.length * n' + OMA.S_mse_3268475.correction es) := by rw [hih]
      _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * OMA.S_mse_3268475.correction es := by ring
      _ = 3 ^ es.length * (3 * n + 1) + 2 ^ e * OMA.S_mse_3268475.correction es := by rw [hn']
      _ = 3 ^ es.length * 3 * n + (3 ^ es.length + 2 ^ e * OMA.S_mse_3268475.correction es) := by ring

theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  intro exponents n m h
  have heq := main_eq exponents n m h
  refine ⟨heq, ?_⟩
  rw [heq]
  simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left]
