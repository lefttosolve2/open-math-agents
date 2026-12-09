import Mathlib

theorem main (T : Type → Type) [Monad T] [LawfulMonad T] (A : Type) (s : A → T A) :
    ((fun a => (pure a : T A)) = s ∧ (∀ a, s a >>= s = s a)) ↔ s = (fun a => (pure a : T A)) := by sorry