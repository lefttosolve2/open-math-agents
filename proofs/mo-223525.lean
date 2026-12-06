import OMAStatements.S_mo_223525
import Mathlib

namespace P223525
open OMA.S_mo_223525

/-- Kripke truth on the frame of natural numbers, where world i sees every j < i. -/
def truth (V : ℕ → ℕ → Prop) : Formula → ℕ → Prop
  | .atom n, i => V i n
  | .falsum, _ => False
  | .imp p q, i => truth V p i → truth V q i
  | .conj p q, i => truth V p i ∧ truth V q i
  | .box p, i => ∀ j < i, truth V p j

theorem taut (V : ℕ → ℕ → Prop) (i : ℕ) :
    ∀ p : Formula, propositionalValue (fun φ => truth V φ i) p ↔ truth V p i := by
  intro p
  induction p with
  | atom n => simp [propositionalValue, truth]
  | falsum => simp [propositionalValue, truth]
  | imp p q hp hq => simp only [propositionalValue, truth, hp, hq]
  | conj p q hp hq => simp only [propositionalValue, truth, hp, hq]
  | box p _ => simp [propositionalValue]

theorem sound (b : Bool) (p : Formula) (h : Derivable b p) :
    ∀ (V : ℕ → ℕ → Prop) (i : ℕ), truth V p i := by
  induction h with
  | tautology p hp => intro V i; exact (taut V i p).1 (hp _)
  | distribution p q =>
    intro V i h1 h2 j hj
    exact h1 j hj (h2 j hj)
  | loeb p =>
    intro V i h j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      exact h j hj (fun k hk => ih k hk (lt_trans hk hj))
  | modusPonens _ _ ih1 ih2 => intro V i; exact ih1 V i (ih2 V i)
  | necessitation _ ih => intro V i j _; exact ih V j
  | coNecessitation _ _ ih => intro V i; exact ih V (i + 1) i (Nat.lt_succ_self i)

end P223525

open OMA.S_mo_223525 in
theorem OMA.solution : type_of% @OMA.S_mo_223525.main := by
  intro Γ hΓ
  have hv := P223525.sound _ _ hΓ (fun _ _ => False)
  simp only [Formula.equiv, Formula.neg, P223525.truth] at hv
  have g0 : ¬ P223525.truth (fun _ _ => False) Γ 0 := by
    intro h
    have h0 := (hv 0).1 h
    exact h0 (fun j hj => absurd hj (Nat.not_lt_zero _))
  have g1 : P223525.truth (fun _ _ => False) Γ 1 := by
    apply (hv 1).2
    intro hb
    exact g0 (hb 0 Nat.zero_lt_one)
  constructor
  · intro hd
    exact g0 (P223525.sound _ _ hd _ 0)
  · intro hd
    exact P223525.sound _ _ hd (fun _ _ => False) 1 g1
