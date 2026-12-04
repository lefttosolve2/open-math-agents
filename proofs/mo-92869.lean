import OMAStatements.S_mo_92869
import Mathlib

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ hvt hsc
  classical
  obtain ⟨φ⟩ := hsc
  have hreg : ∀ v w, G.degree w = G.degree v := by
    intro v w
    obtain ⟨e, he⟩ := hvt v w
    rw [← he]
    exact e.degree_eq v
  have hkey : ∀ v, 2 * G.degree v + 1 = Fintype.card V := by
    intro v
    have h1 : Gᶜ.degree (φ v) = G.degree v := φ.degree_eq v
    have h2 : Gᶜ.degree (φ v) = Fintype.card V - 1 - G.degree (φ v) := by
      convert G.degree_compl (φ v)
    have h3 := hreg v (φ v)
    have h4 := G.degree_lt_card_verts v
    omega
  refine ⟨?_, hkey⟩
  by_cases h0 : Fintype.card V = 0
  · exact Or.inl h0
  · right
    obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
    have hs := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v, G.degree v = Fintype.card V * G.degree v0 := by
      rw [Finset.sum_congr rfl (fun w _ => hreg v0 w)]
      simp
    have hk := hkey v0
    rw [hsum] at hs
    have hd : G.degree v0 % 2 = 0 := by
      rcases Nat.even_or_odd (G.degree v0) with ⟨t, ht⟩ | ⟨t, ht⟩
      · omega
      · exfalso
        rw [← hk, ht] at hs
        have : (2 * (2 * t + 1) + 1) * (2 * t + 1) % 2 = 1 := by
          simp [Nat.mul_mod, Nat.add_mod]
        omega
    omega
