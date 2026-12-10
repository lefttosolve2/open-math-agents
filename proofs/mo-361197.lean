import OMAStatements.S_mo_361197
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_361197.main := by
  intro L R _ _ E w p q
  have h1 : ∀ M : L ≃ R, OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M =
      OMA.S_mo_361197.cost w M - (∑ l, p l) - (∑ r, q r) := by
    intro M
    simp only [OMA.S_mo_361197.cost, OMA.S_mo_361197.reduced, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp M q]
  refine ⟨h1, fun hnn ⟨M₀, hM₀a, hM₀z⟩ M hMa => ?_⟩
  have hnonneg : ∀ N : L ≃ R, OMA.S_mo_361197.allowed E N →
      0 ≤ OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) N := by
    intro N hN
    exact Finset.sum_nonneg (fun l _ => hnn l (N l) (hN l))
  have h0 : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M₀ = 0 := by
    simp only [OMA.S_mo_361197.cost, hM₀z, Finset.sum_const_zero]
  have e0 := h1 M₀
  rw [h0] at e0
  constructor
  · intro hopt l
    have hle := hopt M₀ hM₀a
    have hcM : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M ≤ 0 := by
      rw [h1]; linarith
    have hsum : ∑ l, OMA.S_mo_361197.reduced w p q l (M l) = 0 :=
      le_antisymm hcM (hnonneg M hMa)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn l (M l) (hMa l))).mp hsum l
      (Finset.mem_univ _)
  · intro hz N hN
    have hcM : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M = 0 := by
      simp only [OMA.S_mo_361197.cost, hz, Finset.sum_const_zero]
    have := hnonneg N hN
    rw [h1] at hcM this
    linarith
