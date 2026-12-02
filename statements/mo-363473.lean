import Mathlib

/-! # Is the existence of undecidable propositions decidable?
https://mathoverflow.net/questions/363473

Abstract arithmetized proof of the negative answer. The two Boolean algebras
are the Lindenbaum algebras of sentences and of formulas with a free number
variable n. Order is provable implication. In the open context codes index
sentences (with a default sentence for malformed codes); `hasProof t` denotes
∃ m, Proof(m,t). The uniform proof operations express proof checking for
modus ponens and for instances of the tautology false → P_n.
-/
namespace OMA.S_mo_363473

structure Coding (B A T : Type) [BooleanAlgebra B] [BooleanAlgebra A] where
  box : B → B
  necessitate : ∀ {p}, p = ⊤ → box p = ⊤
  distribute : ∀ p q, box (p ⇨ q) ≤ box p ⇨ box q
  introspect : ∀ p, box p ≤ box (box p)
  goedel_fixed_point : ∃ g, g = (box g)ᶜ
  weaken : B → A
  allCodes : A → B
  quantify : GaloisConnection weaken allCodes
  indexVar : T
  falseCode : T
  impCode : T → T → T
  negCode : T → T
  hasProof : T → A
  closed_false : hasProof falseCode = weaken (box ⊥)
  proof_mp : ∀ s t, hasProof (impCode s t) ⊓ hasProof s ≤ hasProof t
  proof_exfalso : hasProof (impCode falseCode indexVar) = ⊤

/-- D is the negation of internal syntactic completeness. -/
def D {B A T} [BooleanAlgebra B] [BooleanAlgebra A] (c : Coding B A T) : B :=
  (c.allCodes (c.hasProof c.indexVar ⊔ c.hasProof (c.negCode c.indexVar)))ᶜ

theorem main : ∀ {B A T : Type} [BooleanAlgebra B] [Nontrivial B] [BooleanAlgebra A]
    (c : Coding B A T), D c ≠ ⊤ := by sorry

end OMA.S_mo_363473
