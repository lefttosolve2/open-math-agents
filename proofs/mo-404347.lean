import OMAStatements.S_mo_404347
import Mathlib

open OMA.S_mo_404347

private theorem T : ∀ (n : ℕ) (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra (K n) (K (n+1))]
    [∀ n, FiniteDimensional (K n) (K (n+1))] [∀ n, Algebra.IsSeparable (K n) (K (n+1))]
    (α : K n), ∃ a, Compatible K a ∧ a n = α := by
  intro n
  induction n with
  | zero =>
    intro K _ _ _ _ β
    let g : ∀ k, K k := fun k => Nat.rec (motive := fun k => K k) β
      (fun k x => Classical.choose (Algebra.trace_surjective (K k) (K (k+1)) x)) k
    refine ⟨g, fun k => ?_, rfl⟩
    exact Classical.choose_spec (Algebra.trace_surjective (K k) (K (k+1)) (g k))
  | succ n ih =>
    intro K _ _ _ _ α
    obtain ⟨a', ha', hn⟩ := ih (fun k => K (k+1)) α
    refine ⟨fun k => match k with
      | 0 => Algebra.trace (K 0) (K 1) (a' 0)
      | k+1 => a' k, fun k => ?_, hn⟩
    cases k with
    | zero => rfl
    | succ k => exact ha' k

theorem OMA.solution : type_of% @OMA.S_mo_404347.main := by
  intro K _ _ _ _ n α π
  exact ⟨T n K α, fun k => T n K (π ^ k * α)⟩
