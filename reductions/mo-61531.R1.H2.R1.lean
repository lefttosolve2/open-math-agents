import OMAReductions.R_mo_61531_R1
import Mathlib

/-!
# Step `mo-61531.R1.H2.R1`: membership versus hardness for the planar bipartite case

`H2` of that reduction is `IsNPComplete` for the language of **planar cubic bipartite** graphs with a
paired-factor structure. Since

    IsNPComplete L  ≡  InNP L ∧ ∀ K, InNP K → ∃ reduce, PolyTime id reduce ∧ ∀ x, x ∈ K ↔ reduce x ∈ L,

the conclusion is a conjunction and splits into the two standard halves of an NP-completeness proof:

* `H1` — **membership**: `InNP L`, a polynomial-time verifier. Planarity and bipartiteness are polynomial-time
  checkable and the paired-factor witness is polynomial-size, so this is the easy half;
* `H2` — **hardness**: every `K ∈ NP` many-one reduces to `L`. This is where the reduction gadget must additionally
  enforce planarity and bipartiteness, which is strictly more than the cubic case requires — non-planar gadgets
  must be redrawn, and the bipartition constraint rules out odd cycles.

Neither half implies the other: an NP-hard language outside NP satisfies `H2` and fails `H1`; a language in `P`
satisfies `H1` and fails `H2` unless `P = NP`.

This reduces `H2` of the parent, **orthogonal** to the earlier file reducing its `H1` (the general cubic case),
whose hardness gadget does not have to preserve planarity or bipartiteness.
-/

-- Reduction mo-61531.R1.H2.R1 of step mo-61531.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_61531_R1_H2_R1

open OMA.S_mo_61531

/-- Membership half: the planar cubic bipartite paired-factor language is in NP. -/
def H1 : Prop :=
  InNP {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧
    Regular G 3 ∧ Planar G ∧ Bipartite G ∧ PairedFactors G}

/-- Hardness half: every NP language many-one reduces to it. -/
def H2 : Prop :=
  ∀ K : Set (List Bool), InNP K →
    ∃ reduce : List Bool → List Bool, PolyTime id reduce ∧
      ∀ x, (x ∈ K ↔ reduce x ∈ {y | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        y = graphCode G ∧ Regular G 3 ∧ Planar G ∧ Bipartite G ∧ PairedFactors G})

theorem main : H1 → H2 → OMA.R_mo_61531_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_61531_R1_H2_R1
