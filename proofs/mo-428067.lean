import OMAStatements.S_mo_428067
import Mathlib

-- Problem: MO 428067, power neighbours in a finite group of prime exponent.
-- Upstream: formal-conjectures statements/mo-428067.lean:0 (declaration OMA.S_mo_428067.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Every `b ≠ 1` has order `p`. The identity lies in every cyclic subgroup, so all of `G`
neighbours `1`. For `a ≠ 1`: if `a ∈ ⟨b⟩` then `b ≠ 1` and `⟨a⟩ ≤ ⟨b⟩` are both of order `p`, so
`⟨a⟩ = ⟨b⟩` and `b ∈ ⟨a⟩`; hence the neighbours of `a` are exactly `⟨a⟩`, which has `p` elements. -/

namespace MO428067Aux

open OMA.S_mo_428067

theorem solve : ∀ (G : Type) [Group G] [Finite G] (p : ℕ),
    Nat.Prime p → (∀ g : G, g ^ p = 1) → ∀ a : G,
    (a = 1 → (powerNeighbors a).ncard = Nat.card G) ∧
    (a ≠ 1 → (powerNeighbors a).ncard = p) := by
  intro G _ _ p hp hexp a
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro ha
    subst ha
    have e : powerNeighbors (1 : G) = Set.univ := by
      ext b
      simp only [powerNeighbors, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact Or.inr (Subgroup.one_mem _)
    rw [e, Set.ncard_univ]
  · intro ha
    have hoa : orderOf a = p := orderOf_eq_prime (hexp a) ha
    have e : powerNeighbors a = (Subgroup.zpowers a : Set G) := by
      ext b
      simp only [powerNeighbors, Set.mem_setOf_eq, SetLike.mem_coe]
      constructor
      · rintro (h | h)
        · exact h
        · have hb : b ≠ 1 := by
            rintro rfl
            rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at h
            exact ha h
          have hob : orderOf b = p := orderOf_eq_prime (hexp b) hb
          have hle : Subgroup.zpowers a ≤ Subgroup.zpowers b := Subgroup.zpowers_le.mpr h
          have hcard : Nat.card (Subgroup.zpowers b) ≤ Nat.card (Subgroup.zpowers a) := by
            rw [Nat.card_zpowers, Nat.card_zpowers, hoa, hob]
          have heq := Subgroup.eq_of_le_of_card_ge hle hcard
          rw [heq]
          exact Subgroup.mem_zpowers b
      · intro h
        exact Or.inl h
    rw [e, ← Nat.card_coe_set_eq, ← hoa, ← Nat.card_zpowers a]
    rfl

end MO428067Aux

theorem OMA.solution : type_of% @OMA.S_mo_428067.main := MO428067Aux.solve
