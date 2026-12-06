import OMAStatements.S_mo_110769

-- Reduction mo-110769.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_110769_R1

open OMA.S_mo_110769

def H1 : Prop := (∃ build : (n m g : ℕ) → Option (Fin m → Equiv.Perm (Fin n)), ∀ n m g,
      ((build n m g).isSome ↔ ∃ r : Fin m → Equiv.Perm (Fin n),
        balanced (fun i a => (r i a).val) g) ∧
      ∀ r, build n m g = some r → balanced (fun i a => (r i a).val) g)

def H2 : Prop := (∀ r : Fin 1024 → Fin 32 ≃ Fin 32, violation r 1 2 ∧ violation r 29 1)

def H3 : Prop := (∀ b t m : ℕ, 0 < m → 2*m ≤ b.choose t →
      ∀ (r : Fin m → Option (Fin b × Bool) ≃ Fin (2*b+1)) (g : ℝ),
      balanced (fun i a => (r i a).val) g → c t * Real.sqrt m / (4*4^t) ≤ g)

def H4 : Prop := (∀ r : Fin 840 → Option (Fin 31) ≃ Fin 32,
      ∃ S : Finset (Option (Fin 31)), none ∈ S ∧ 4 ≤ S.card ∧ S.card ≤ 7 ∧
        ∃ a ∈ S, ∃ d ∈ S, 1 < |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S d|) ∧ (∀ n : ℕ, balanced (@opposite n) 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_110769.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_110769_R1
