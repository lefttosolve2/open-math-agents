import OMAStatements.S_mo_153059
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ => by simp, fun _ _ _ _ _ => funext (·.elim0), fun x hx => ⟨Fin.elim0, by simp at hx ⊢; omega⟩⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have k : ∀ c : Fin (n + 1) → ℤ, ∑ i, c i * 3 ^ (i : ℕ) + ∑ i : Fin (n + 1), (3 : ℤ) ^ (i : ℕ) =
        c 0 + 1 + 3 * (∑ i : Fin n, c i.succ * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) := by
      intro c; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_succ, mul_add, Finset.mul_sum]; ring
    have m : ∀ c : Fin (n + 1) → ℤ, (∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)) → (c 0 = -1 ∨ c 0 = 0 ∨ c 0 = 1) ∧
        0 ≤ ∑ i : Fin n, c i.succ * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ) ∧
        ∑ i : Fin n, c i.succ * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ) < 3 ^ n :=
      fun c hc => ⟨hc 0, Set.mem_Ico.1 (@h1 (fun i => c i.succ) fun i => hc i.succ)⟩
    refine ⟨fun c hc => ?_, fun c hc d hd h => ?_, fun x hx => ?_⟩
    · have := m c hc; simp only [Set.mem_Ico, k, pow_succ]; omega
    · have := m c hc; have := m d hd; simp only [k] at h
      have e := h2 (fun i => hc i.succ) (fun i => hd i.succ) (by simp only; omega)
      exact funext fun i => Fin.cases (by omega) (congrFun e) i
    · simp only [Set.mem_Ico, pow_succ] at hx
      obtain ⟨d, hd, e⟩ := @h3 (x / 3) (by simp; omega)
      refine ⟨Fin.cons (x % 3 - 1) d, fun i => Fin.cases ?_ hd i, ?_⟩
      · simp only [k, Fin.cons_zero, Fin.cons_succ] at e ⊢; rw [e]; omega
      · simp; omega
