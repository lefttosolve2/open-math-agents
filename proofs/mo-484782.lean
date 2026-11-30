import OMAStatements.S_mo_484782
import Mathlib

open OMA.S_mo_484782 in
theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  intro n g
  have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i => Fin.castSucc_ne_last i
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have h1 : Equiv.swap i.castSucc (Fin.last n) = Equiv.swap j.castSucc (Fin.last n) :=
      mul_right_cancel h
    have h2 := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e (Fin.last n)) h1
    simp only [Equiv.swap_apply_right] at h2
    exact Fin.castSucc_injective n h2
  · intro i
    refine ⟨?_, ?_⟩
    · intro h
      have h1 : Equiv.swap i.castSucc (Fin.last n) = 1 := by
        have : Equiv.swap i.castSucc (Fin.last n) * g = 1 * g := by
          rw [one_mul]; exact h
        exact mul_right_cancel this
      have h2 := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e (Fin.last n)) h1
      simp only [Equiv.swap_apply_right, Equiv.Perm.one_apply] at h2
      exact hne i h2
    · simp only [neighbor]
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · simp only [lap, parity, neighbor]
    have : ∀ i : Fin n, ((Equiv.Perm.sign g : ℤˣ) : ℤ) -
        ((Equiv.Perm.sign (Equiv.swap i.castSucc (Fin.last n) * g) : ℤˣ) : ℤ) =
        2 * ((Equiv.Perm.sign g : ℤˣ) : ℤ) := by
      intro i
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (hne i)]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
    ring
