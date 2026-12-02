import Mathlib

open Set Topology ContinuousMap
open scoped ContinuousMap
namespace OMA.S_mo_180171

/-- List of spanning simplices. Vertices are natural numbers; repetitions and
redundant faces are permitted. Only nonempty geometric simplices are tested. -/
abbrev Code := List (List ℕ)

def faces (K : Code) : Finset (Finset ℕ) :=
  ((K.toFinset.biUnion fun s => s.toFinset.powerset).erase ∅)

def supportSpace (S : Finset (Finset ℕ)) : Set (ℕ → ℝ) :=
  {z | ∃ s ∈ S, (∀ i, 0 ≤ z i) ∧ (∀ i ∉ s, z i = 0) ∧ ∑ i ∈ s, z i = 1}

abbrev Realization (K : Code) := ↥(supportSpace (faces K))

def isSimplicial (E B : Code) (f : ℕ → ℕ) : Prop :=
  ∀ s ∈ faces E, s.image f ∈ faces B

def simplexFiber (E : Code) (f : ℕ → ℕ) (s : Finset ℕ) : Set (ℕ → ℝ) :=
  supportSpace ((faces E).filter fun t => t.image f ⊆ s)

def incl (E : Code) (f : ℕ → ℕ) {s t : Finset ℕ} (h : s ⊆ t) :
    C(↥(simplexFiber E f s), ↥(simplexFiber E f t)) where
  toFun x := ⟨x.val, by
    obtain ⟨u,hu,hh⟩ := x.property
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hu
    exact ⟨u,Finset.mem_filter.mpr ⟨hm,hs.trans h⟩,hh⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def accepts (E B : Code) : Prop :=
  ∃ (f : ℕ → ℕ) (F : Code), isSimplicial E B f ∧
    (∀ s ∈ faces B, Nonempty (↥(simplexFiber E f s) ≃ₕ Realization F)) ∧
    (∀ s ∈ faces B, ∀ t ∈ faces B, ∀ h : s ⊆ t,
      ∃ e : ↥(simplexFiber E f s) ≃ₕ ↥(simplexFiber E f t), e.toFun = incl E f h)

/-- Adjoin an isolated vertex labelled 0, shifting the original labels up. -/
def withPoint (K : Code) : Code := [0] :: K.map (List.map Nat.succ)

def twoPoints : Code := [[0],[1]]

/-- There is no total algorithm deciding the question on finite complexes,
even with the base fixed to two isolated vertices. -/
theorem main : ¬ ComputablePred (fun E : Code => accepts E twoPoints) ∧
    ¬ ComputablePred (fun p : Code × Code => accepts p.1 p.2) := by
  sorry
end OMA.S_mo_180171
