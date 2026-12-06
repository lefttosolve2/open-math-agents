import OMAStatements.S_mo_338785

-- Reduction mo-338785.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_338785_R1

open OMA.S_mo_338785

def H1 : Prop := (∀ (T Ω : Type) (X : T → Ω → ℝ),
        Function.Surjective (fun (ω : Ω) (t : T) => X t ω) →
        ∀ S S' : Set T, F X S ⊓ F X S' = F X (S ∩ S'))

def H2 : Prop := (F (fun (_ : Bool) (x : ℝ) => x) {true} ⊓ F (fun (_ : Bool) (x : ℝ) => x) {false} ≠
        F (fun (_ : Bool) (x : ℝ) => x) ({true} ∩ {false}))

def H3 : Prop := ((⨅ n : ℕ, F (fun (k : ℕ) (x : ℕ → ℝ) => x k) (Set.Ici n)) ≠
        F (fun (k : ℕ) (x : ℕ → ℝ) => x k) (⋂ n : ℕ, Set.Ici n))

def H4 : Prop := (∀ S : Set ℕ, (⨅ n : ℕ, F (fun (k : ℕ) (x : ℕ → ℝ) => x k) (Set.Ici n)) ≠
        F (fun (k : ℕ) (x : ℕ → ℝ) => x k) S)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_338785.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_338785_R1
