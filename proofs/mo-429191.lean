import OMAStatements.S_mo_429191

-- Problem: mo-429191, the sieves on an object of a small category form a small type
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Proof: a sieve is determined by its set of arrows, a subset of the small type of all
-- arrows into X.

open CategoryTheory

universe v u

def OMAAux429191_F {C : Type u} [Category.{v} C] (X : C) (S : Sieve X) :
    Set (Σ Y : C, (Y ⟶ X)) :=
  {p | S.arrows p.2}

theorem OMAAux429191_inj {C : Type u} [Category.{v} C] (X : C) :
    Function.Injective (OMAAux429191_F X) := by
  intro S T h
  apply Sieve.arrows_ext
  funext Y
  apply Set.ext
  intro f
  exact Set.ext_iff.mp h ⟨Y, f⟩

theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by
  intro C _ _ X
  exact small_of_injective (OMAAux429191_inj X)
