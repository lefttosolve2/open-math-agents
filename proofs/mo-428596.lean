import OMAStatements.S_mo_428596
import Mathlib

def OMA.Sp (x y g : QuaternionGroup 2) : Prop := g = x ∨ g = x⁻¹ ∨ g = y ∨ g = y⁻¹

instance (x y : QuaternionGroup 2) : DecidablePred (OMA.Sp x y) :=
  fun g => inferInstanceAs (Decidable (g = x ∨ g = x⁻¹ ∨ g = y ∨ g = y⁻¹))

lemma OMA.key : ∀ x y : QuaternionGroup 2, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    Fintype.card {g : QuaternionGroup 2 // OMA.Sp x y g} = 4 ∧
    Fintype.card {g : QuaternionGroup 2 // ¬ OMA.Sp x y g} = 4 ∧
    ∀ g h : QuaternionGroup 2,
      (g ≠ h ∧ ((g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹) ∨
        (h⁻¹ * g = x ∨ h⁻¹ * g = x⁻¹ ∨ h⁻¹ * g = y ∨ h⁻¹ * g = y⁻¹))) ↔
      (OMA.Sp x y g ↔ ¬ OMA.Sp x y h) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy hyx hyx'
  have hx2 : x ^ 2 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [hx] at this
    omega
  have hy2 : y ^ 2 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [hy] at this
    omega
  obtain ⟨hc1, hc2, hadj⟩ := OMA.key x y hx2 hy2 hyx hyx'
  obtain ⟨e, hL⟩ : ∃ e : QuaternionGroup 2 ≃ Fin 4 ⊕ Fin 4, ∀ g : QuaternionGroup 2,
      (e g).isLeft = true ↔ OMA.Sp x y g := by
    refine ⟨(Equiv.sumCompl (OMA.Sp x y)).symm.trans
      (Equiv.sumCongr (Fintype.equivFinOfCardEq hc1) (Fintype.equivFinOfCardEq hc2)), fun g => ?_⟩
    by_cases hg : OMA.Sp x y g
    · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hg]
      simp [hg]
    · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hg]
      simp [hg]
  have hR : ∀ s : Fin 4 ⊕ Fin 4, s.isRight = true ↔ ¬ (s.isLeft = true) := by
    intro s; cases s <;> simp
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro g h
  have h1 := hL g
  have h2 := hL h
  have h3 := (SimpleGraph.fromRel_adj (r := fun g h : QuaternionGroup 2 =>
    g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹) g h).trans (hadj g h)
  show (_ ∧ _ ∨ _ ∧ _) ↔ _
  rw [hR, hR, h1, h2]
  show _ ↔ (SimpleGraph.fromRel _).Adj g h
  rw [h3]
  by_cases hA : OMA.Sp x y g <;> by_cases hB : OMA.Sp x y h <;> simp [hA, hB]
