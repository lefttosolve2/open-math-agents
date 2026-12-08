import OMAStatements.S_mse_117932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_117932.main := by
  obtain ⟨s, hs0, hs1, hss⟩ : ∃ s : ℕ → ℤ, s 0 = 0 ∧ s 1 = 1 ∧ ∀ n, s (n + 2) = 4 * s (n + 1) - s n :=
    ⟨fun n => (Nat.rec (motive := fun _ => ℤ × ℤ) (0, 1) (fun _ p => (p.2, 4 * p.2 - p.1)) n).1,
      rfl, rfl, fun n => rfl⟩
  have inv : ∀ n, s (n + 1) ^ 2 - 4 * s (n + 1) * s n + s n ^ 2 = 1 := by
    intro n
    induction n with
    | zero =>
      rw [hs0, hs1]
      norm_num
    | succ k ih =>
      rw [hss]
      linear_combination ih
  have mono : ∀ n, 0 ≤ s n ∧ s n < s (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hs0, hs1]
      norm_num
    | succ k ih =>
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      rw [hss]
      linarith [ih.1, ih.2]
  have hmono : StrictMono s := strictMono_nat_of_lt_succ (fun n => (mono n).2)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (s (n + 1), -s n)) ?_ ?_
  · intro m n h
    simp only [Prod.mk.injEq] at h
    exact hmono.injective (neg_inj.mp h.2)
  · intro n
    show s (n + 1) ^ 2 + 4 * s (n + 1) * (-s n) + (-s n) ^ 2 = 1
    linear_combination inv n
