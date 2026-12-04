import OMAStatements.S_mo_428596
import Mathlib

-- Problem: Cayley graph of the quaternion group for two generators of order four
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Let z = x y. The four powers of z form one side, the other four elements the other side. A finite
-- check over the group shows that g and h are adjacent exactly when they lie on different sides,
-- and that each side has four elements.

namespace MO428596

abbrev Q := QuaternionGroup 2

def S (x y g : Q) : Prop := g = 1 ∨ g = x * y ∨ g = (x * y) ^ 2 ∨ g = (x * y) ^ 3

instance (x y : Q) : DecidablePred (S x y) := fun g => by unfold S; infer_instance

def R (x y g h : Q) : Prop :=
  g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹

instance (x y g h : Q) : Decidable (R x y g h) := by unfold R; infer_instance

set_option maxRecDepth 1000000 in
lemma adj_iff : ∀ x y : Q, (x ^ 2 ≠ 1 ∧ y ^ 2 ≠ 1 ∧ y ≠ x ∧ y ≠ x⁻¹) → ∀ g h : Q,
    ((g ≠ h ∧ (R x y g h ∨ R x y h g)) ↔
      ((S x y g ∧ ¬ S x y h) ∨ (¬ S x y g ∧ S x y h))) := by
  decide

set_option maxRecDepth 1000000 in
lemma card_S : ∀ x y : Q, (x ^ 2 ≠ 1 ∧ y ^ 2 ≠ 1 ∧ y ≠ x ∧ y ≠ x⁻¹) →
    Fintype.card {g : Q // S x y g} = 4 := by
  decide

set_option maxRecDepth 1000000 in
lemma card_nS : ∀ x y : Q, (x ^ 2 ≠ 1 ∧ y ^ 2 ≠ 1 ∧ y ≠ x ∧ y ≠ x⁻¹) →
    Fintype.card {g : Q // ¬ S x y g} = 4 := by
  decide

lemma sq_ne_one (x : Q) (h : orderOf x = 4) : x ^ 2 ≠ 1 := by
  intro h2
  have h3 := orderOf_dvd_of_pow_eq_one h2
  rw [h] at h3
  omega

end MO428596

open MO428596 OMA.S_mo_428596 in
theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy h3 h4
  have hx2 := sq_ne_one x hx
  have hy2 := sq_ne_one y hy
  let e1 : {g : Q // S x y g} ≃ Fin 4 := Fintype.equivFinOfCardEq (card_S x y ⟨hx2, hy2, h3, h4⟩)
  let e2 : {g : Q // ¬ S x y g} ≃ Fin 4 := Fintype.equivFinOfCardEq (card_nS x y ⟨hx2, hy2, h3, h4⟩)
  let e : Q ≃ Fin 4 ⊕ Fin 4 := (Equiv.sumCompl (S x y)).symm.trans (Equiv.sumCongr e1 e2)
  have hpos : ∀ k : Q, S x y k → ∃ i, e k = Sum.inl i := by
    intro k hk
    exact ⟨e1 ⟨k, hk⟩, by simp [e, Equiv.sumCompl_symm_apply_of_pos hk]⟩
  have hneg : ∀ k : Q, ¬ S x y k → ∃ i, e k = Sum.inr i := by
    intro k hk
    exact ⟨e2 ⟨k, hk⟩, by simp [e, Equiv.sumCompl_symm_apply_of_neg hk]⟩
  refine ⟨⟨e, ?_⟩⟩
  intro g h
  have key := adj_iff x y ⟨hx2, hy2, h3, h4⟩ g h
  have hadj : (cayley x y).Adj g h ↔ (g ≠ h ∧ (R x y g h ∨ R x y h g)) := by
    unfold cayley
    rw [SimpleGraph.fromRel_adj]
    rfl
  rw [hadj, key]
  by_cases hg : S x y g <;> by_cases hh : S x y h
  · obtain ⟨i, hi⟩ := hpos g hg
    obtain ⟨j, hj⟩ := hpos h hh
    rw [hi, hj]; simp [completeBipartiteGraph, hg, hh]
  · obtain ⟨i, hi⟩ := hpos g hg
    obtain ⟨j, hj⟩ := hneg h hh
    rw [hi, hj]; simp [completeBipartiteGraph, hg, hh]
  · obtain ⟨i, hi⟩ := hneg g hg
    obtain ⟨j, hj⟩ := hpos h hh
    rw [hi, hj]; simp [completeBipartiteGraph, hg, hh]
  · obtain ⟨i, hi⟩ := hneg g hg
    obtain ⟨j, hj⟩ := hneg h hh
    rw [hi, hj]; simp [completeBipartiteGraph, hg, hh]
