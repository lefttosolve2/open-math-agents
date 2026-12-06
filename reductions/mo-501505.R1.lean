import OMAStatements.S_mo_501505

-- Reduction mo-501505.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_501505_R1

open OMA.S_mo_501505

def H1 : Prop := ∀ {G H : Type*} [Group G] [Group H] (φ ψ : G →* H)
    (η θ : Pseudofunctor.StrongTrans (groupFunctor φ) (groupFunctor ψ)), (∀ x : G, (η.app (base G)).as * φ x = ψ x * (η.app (base G)).as)

def H2 : Prop := ∀ {G H : Type*} [Group G] [Group H] (φ ψ : G →* H)
    (η θ : Pseudofunctor.StrongTrans (groupFunctor φ) (groupFunctor ψ)), (∀ x : G, (θ.app (base G)).as * φ x = ψ x * (θ.app (base G)).as)

def H3 : Prop := ∀ {G H : Type*} [Group G] [Group H] (φ ψ : G →* H)
    (η θ : Pseudofunctor.StrongTrans (groupFunctor φ) (groupFunctor ψ)), Subsingleton (Pseudofunctor.StrongTrans.Modification η θ)

def H4 : Prop := ∀ {G H : Type*} [Group G] [Group H] (φ ψ : G →* H)
    (η θ : Pseudofunctor.StrongTrans (groupFunctor φ) (groupFunctor ψ)), (Nonempty (Pseudofunctor.StrongTrans.Modification η θ) ↔
      (η.app (base G)).as = (θ.app (base G)).as)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_501505.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_501505_R1
