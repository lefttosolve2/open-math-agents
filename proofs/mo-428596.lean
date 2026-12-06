import OMAStatements.S_mo_428596
import Mathlib

namespace OMA.P_mo_428596

/-- A graph in which adjacency means "exactly one endpoint lies in `A`", with `|A| = |Aᶜ| = 4`,
is `K_{4,4}`. -/
lemma iso_of_bip {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V)
    (hA : A.card = 4) (hAc : Aᶜ.card = 4) (hadj : ∀ g h, G.Adj g h ↔ (g ∈ A ↔ h ∉ A)) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  have c1 : Fintype.card {v // v ∈ A} = 4 := by simp [hA]
  have c2 : Fintype.card {v // v ∉ A} = 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, ← Finset.card_compl, hAc]
  let e : V ≃ Fin 4 ⊕ Fin 4 :=
    (Equiv.sumCompl (fun v => v ∈ A)).symm.trans
      (Equiv.sumCongr (Fintype.equivFinOfCardEq c1) (Fintype.equivFinOfCardEq c2))
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rw [hadj]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    simp [e, Equiv.sumCompl, ha, hb, completeBipartiteGraph]

/-- The finite check on `Q₈`: with `A = {1, xy, x², x³y}`. -/
lemma core : ∀ x y : QuaternionGroup 2, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    (Finset.univ.filter (fun g => g = 1 ∨ g = x * y ∨ g = x * x ∨ g = x * x * x * y)).card = 4 ∧
    (Finset.univ.filter (fun g => g = 1 ∨ g = x * y ∨ g = x * x ∨ g = x * x * x * y))ᶜ.card = 4 ∧
    ∀ g h : QuaternionGroup 2,
      (g ≠ h ∧ ((g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹) ∨
        (h⁻¹ * g = x ∨ h⁻¹ * g = x⁻¹ ∨ h⁻¹ * g = y ∨ h⁻¹ * g = y⁻¹))) ↔
      ((g = 1 ∨ g = x * y ∨ g = x * x ∨ g = x * x * x * y) ↔
        ¬ (h = 1 ∨ h = x * y ∨ h = x * x ∨ h = x * x * x * y)) := by
  decide +kernel

end OMA.P_mo_428596

open OMA.P_mo_428596 in
theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy hyx hyx'
  have h2 : ∀ z : QuaternionGroup 2, orderOf z = 4 → z ^ 2 ≠ 1 := by
    intro z hz h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hz] at this
    norm_num at this
  obtain ⟨hA, hAc, hadj⟩ := core x y (h2 x hx) (h2 y hy) hyx hyx'
  refine iso_of_bip _ _ hA hAc fun g h => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hadj g h]
  simp only [OMA.S_mo_428596.cayley, SimpleGraph.fromRel_adj, ne_eq]
