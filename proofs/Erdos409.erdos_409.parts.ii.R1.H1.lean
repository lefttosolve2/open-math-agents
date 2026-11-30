import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1
import Mathlib

-- Step Erdos409.erdos_409.parts.ii.R1.H1: hypothesis H1 of reduction Erdos409.erdos_409.parts.ii.R1
-- Credit: @shenxicao
-- A backward chain phi(a (k+1)) + 1 = a k with a 0 < a 1 is strictly increasing: a (k+2) < 2 is
-- impossible, and for a (k+2) >= 2, phi(m) + 1 = m forces m prime and then a k = a (k+1).
-- Since phi^[k] sends a k to a 0, the injective chain gives infinitely many preimages of a 0.

open scoped Nat

theorem OMA.solution : OMA.R_Erdos409_erdos_409_parts_ii_R1.H1 := by
  rintro ⟨a, h0, h01, hrec⟩
  have hstep : ∀ k, a k < a (k + 1) := by
    intro k
    induction k with
    | zero => exact h01
    | succ k ih =>
      have e1 := hrec (k + 1)
      have e0 := hrec k
      set m := a (k + 1 + 1) with hm
      rcases Nat.lt_or_ge m 2 with hlt | hge
      · interval_cases m <;> simp at e1 <;> rw [← e1] at e0 ih <;> simp at e0 <;> omega
      · have hlt : φ m < m := Nat.totient_lt m (by omega)
        by_contra hcon
        have heq : φ m = m - 1 := by omega
        have hp : m.Prime := (Nat.totient_eq_iff_prime (by omega)).mp heq
        have hak : a (k + 1) = m := by omega
        rw [hak, Nat.totient_prime hp] at e0
        omega
  have hmono : StrictMono a := strictMono_nat_of_lt_succ hstep
  have hiter : ∀ k, (φ · + 1)^[k] (a k) = a 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hrec k, ih]
  exact ⟨a 0, h0, Set.infinite_of_injective_forall_mem hmono.injective (fun k => ⟨k, hiter k⟩)⟩
