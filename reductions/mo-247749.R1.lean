import OMAStatements.S_mo_247749

-- Reduction mo-247749.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_247749_R1

open OMA.S_mo_247749

def H1 : Prop := (∀ (G : Type*) (X : Type*) [Group G] [Fintype G] [MulAction G X] [DecidableEq X]
      (seed : Finset X) (next : X → Finset X),
      (∀ (g : G) x, x ∈ seed → g • x ∈ seed) →
      (∀ (g : G) x y, y ∈ next x → g • y ∈ next (g • x)) →
      ∀ n, Nat.card (Classes G (fun x => x ∈ seed) (fun x y => y ∈ next x) n) =
        orbitCount G seed next n)

def H2 : Prop := (∀ n, Nat.card (Classes (Equiv.Perm (Fin (n + 1)))
      (X := Graph (Fin (n + 1))) Loop GraphStep n) =
      orbitCount (Equiv.Perm (Fin (n + 1))) (graphSeed (Fin (n + 1))) graphNext n)

def H3 : Prop := (∀ (V : Type*) [DecidableEq V] n (M : Graph V), Reach Loop GraphStep n M →
      ∃ f : V → Fin (n + 1), Set.InjOn f {v | Incident M v} ∧
        Reach Loop GraphStep n (relabel f M))

def H4 : Prop := (∀ (V : Type*) [Fintype V] [DecidableEq V] (M H : Graph V),
      (∃ f : V → V, Set.InjOn f {v | Incident M v} ∧ relabel f M = H) ↔
        ∃ g : Equiv.Perm V, g • M = H)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_247749.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_247749_R1
