import Mathlib

/-! Source: https://mathoverflow.net/questions/418590 -/

namespace OMA.S_mo_418590

open Topology

abbrev Objects := ULift.{0} Bool

instance : TopologicalSpace Objects := ⊤

structure Arrow where
  source : Objects
  target : Objects

def parity (a : Arrow) : Bool := Bool.xor a.source.down a.target.down

instance : TopologicalSpace Arrow := TopologicalSpace.induced parity inferInstance

def identities (x : Objects) : Arrow := ⟨x, x⟩
def inversion (a : Arrow) : Arrow := ⟨a.target, a.source⟩

abbrev Composable := {p : Arrow × Arrow // p.1.target = p.2.source}

def multiplication (p : Composable) : Arrow :=
  ⟨p.val.1.source, p.val.2.target⟩

/-- The pair groupoid on two indiscrete objects can have continuous structure maps and no continuous isomorphisms to a chosen representative. -/
theorem main : (∀ x y : Objects, Inseparable x y) ∧
  Continuous Arrow.source ∧ Continuous Arrow.target ∧
  Continuous identities ∧ Continuous inversion ∧ Continuous multiplication ∧
  ¬ ∃ (r : Objects) (η : Objects → Arrow), Continuous η ∧
    ∀ x, (η x).source = r ∧ (η x).target = x := by sorry

end OMA.S_mo_418590
