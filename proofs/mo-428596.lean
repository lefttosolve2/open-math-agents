import OMAStatements.S_mo_428596
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

-- With z = xy, the Cayley graph joins g and h exactly when one of them lies in ⟨z⟩ = {1, z, z², z³}
-- and the other does not (checked by decide over Q₈); both parts have 4 elements, so the graph is
-- K_{4,4}.

namespace OMA.P428596

open OMA.S_mo_428596

/-- The part `⟨xy⟩`. -/
def P (x y g : QuaternionGroup 2) : Prop :=
  g = 1 ∨ g = x * y ∨ g = (x * y) ^ 2 ∨ g = (x * y) ^ 3

instance (x y : QuaternionGroup 2) : DecidablePred (P x y) := fun g => by
  unfold P; infer_instance

set_option maxRecDepth 100000 in
theorem key : ∀ x y : QuaternionGroup 2, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    ∀ g h : QuaternionGroup 2,
      (g ≠ h ∧ ((g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹) ∨
        (h⁻¹ * g = x ∨ h⁻¹ * g = x⁻¹ ∨ h⁻¹ * g = y ∨ h⁻¹ * g = y⁻¹))) ↔ (P x y g ↔ ¬ P x y h) := by
  unfold P; decide

set_option maxRecDepth 100000 in
theorem card_pos : ∀ x y : QuaternionGroup 2, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    (Finset.univ.filter (P x y)).card = 4 ∧ (Finset.univ.filter (fun g => ¬ P x y g)).card = 4 := by
  unfold P; decide

theorem iso_of_parts {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Prop) [DecidablePred p]
    (h1 : (Finset.univ.filter p).card = 4) (h2 : (Finset.univ.filter (fun v => ¬ p v)).card = 4)
    (hadj : ∀ g h, G.Adj g h ↔ (p g ↔ ¬ p h)) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  have e1 : {v // p v} ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact h1)
  have e2 : {v // ¬ p v} ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact h2)
  let e : V ≃ Fin 4 ⊕ Fin 4 := (Equiv.sumCompl p).symm.trans (Equiv.sumCongr e1 e2)
  refine ⟨⟨e, fun {g h} => ?_⟩⟩
  rw [hadj]
  by_cases hg : p g <;> by_cases hh : p h <;>
    simp [e, Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, hg, hh,
      completeBipartiteGraph]

end OMA.P428596

open OMA.S_mo_428596 OMA.P428596 in
theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy hyx hyx'
  have sq : ∀ z : QuaternionGroup 2, orderOf z = 4 → z ^ 2 ≠ 1 := by
    intro z hz h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hz] at this
    norm_num at this
  obtain ⟨c1, c2⟩ := card_pos x y (sq x hx) (sq y hy) hyx hyx'
  refine iso_of_parts (cayley x y) (P x y) c1 c2 fun g h => ?_
  rw [← key x y (sq x hx) (sq y hy) hyx hyx' g h]
  simp only [cayley, SimpleGraph.fromRel_adj]
