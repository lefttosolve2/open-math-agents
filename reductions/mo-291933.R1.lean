import OMAStatements.S_mo_291933

-- Reduction mo-291933.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_291933_R1

open OMA.S_mo_291933

def H1 : Prop := (∀ (A B : Container.{u}) (t : ∀ X : Type u, Eval A X → Eval B X),
      Natural t ↔ ∃! w : Wire A B, ∀ X v, run w (X := X) v = t X v)

def H2 : Prop := (∀ (A B : Container.{u}) (f g : Wire A B), Same f g ↔ f = g)

def H3 : Prop := (∀ (A : Container.{u}) (X : Type u) (v : Eval A X), run (wid A) v = v)

def H4 : Prop := (∀ (A B C : Container.{u}) (f : Wire A B) (g : Wire B C) (X : Type u) (v : Eval A X),
      run (seq f g) v = run g (run f v)) ∧ (∀ (A B C D : Container.{u}) (f : Wire A B) (g : Wire C D)
      (X : Type u) (v : Eval (tensor A C) X),
      unpack B D X (run (par f g) v) = act B (run g) (run f (unpack A C X v))) ∧ (∀ (A : Container.{u}) (η : Wire I A) (μ : Wire (tensor A A) A),
      (Same (seq (par η (wid A)) μ) (left A) ∧
       Same (seq (par (wid A) η) μ) (right A) ∧
       Same (seq (par μ (wid A)) μ) (seq (assoc A A A) (seq (par (wid A) μ) μ))) ↔
      MonadLaws A η μ) ∧ (∀ (A : Container.{u}) (ε : Wire A I) (δ : Wire A (tensor A A)),
      (Same (seq δ (par ε (wid A))) (leftInv A) ∧
       Same (seq δ (par (wid A) ε)) (rightInv A) ∧
       Same (seq δ (seq (par δ (wid A)) (assoc A A A))) (seq δ (par (wid A) δ))) ↔
      ComonadLaws A ε δ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_291933.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_291933_R1
