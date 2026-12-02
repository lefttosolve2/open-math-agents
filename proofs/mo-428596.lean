import OMAStatements.S_mo_428596
import Mathlib

namespace OMA.W206Q8

theorem key : ∀ x y : QuaternionGroup 2, x * x ≠ 1 → y * y ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    (Finset.univ.filter (fun g => g = 1 ∨ g = x * x ∨ g = x * y ∨ g = y * x)).card = 4 ∧
    ∀ g h : QuaternionGroup 2,
      (g ≠ h ∧ ((g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹) ∨
        (h⁻¹ * g = x ∨ h⁻¹ * g = x⁻¹ ∨ h⁻¹ * g = y ∨ h⁻¹ * g = y⁻¹))) ↔
      ((g = 1 ∨ g = x * x ∨ g = x * y ∨ g = y * x) ↔
        ¬ (h = 1 ∨ h = x * x ∨ h = x * y ∨ h = y * x)) := by
  decide


theorem bip {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P : V → Prop)
    [DecidablePred P] (hc : (Finset.univ.filter P).card = 4) (hV : Fintype.card V = 8)
    (hadj : ∀ u v, G.Adj u v ↔ (P u ↔ ¬ P v)) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  have h1 : Fintype.card {v // P v} = 4 := by
    rw [Fintype.card_subtype]; exact hc
  have h2 : Fintype.card {v // ¬ P v} = 4 := by
    rw [Fintype.card_subtype_compl, hV, h1]
  let e1 := Fintype.equivFinOfCardEq h1
  let e2 := Fintype.equivFinOfCardEq h2
  let e : V ≃ Fin 4 ⊕ Fin 4 := (Equiv.sumCompl P).symm.trans (Equiv.sumCongr e1 e2)
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  rw [hadj]
  by_cases hu : P u <;> by_cases hv : P v <;>
    simp [e, hu, hv, Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg]

end OMA.W206Q8

theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy hyx hyx'
  have hx2 : x * x ≠ 1 := by
    intro h
    have : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact h)
    rw [hx] at this; norm_num at this
  have hy2 : y * y ≠ 1 := by
    intro h
    have : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact h)
    rw [hy] at this; norm_num at this
  obtain ⟨hc, hadj⟩ := OMA.W206Q8.key x y hx2 hy2 hyx hyx'
  apply OMA.W206Q8.bip _ _ hc (by rw [QuaternionGroup.card]) 
  intro u v
  rw [OMA.S_mo_428596.cayley, SimpleGraph.fromRel_adj]
  exact hadj u v
