import OMAStatements.S_mo_503433

-- Reduction mo-503433.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_503433_R1

open OMA.S_mo_503433

def H1 : Prop := ∀ (K : Set (ℕ → Bool)), IsClosed K → K.Infinite →
    Topology.IsEmbedding (@record K)

def H2 : Prop := ∀ (K : Set (ℕ → Bool)), IsCompact (closure (range (@record K)))

def H3 : Prop := ∀ (K : Set (ℕ → Bool)), T2Space (Compacts K → Compacts S)

def H4 : Prop := ∀ (K : Set (ℕ → Bool)), Continuous (fun p : (S ≃ₜ S) × (Compacts K → Compacts S) => move p.1 p.2) ∧ (∀ h : S ≃ₜ S, MapsTo (move h) (closure (range (@record K))) (closure (range (@record K)))) ∧ (∀ (h : S ≃ₜ S) (f : E K), move h (record f) = record ⟨(⟨h,h.continuous⟩ : C(S,S)).comp f.1, h.isEmbedding.comp f.2⟩)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_503433.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_503433_R1
