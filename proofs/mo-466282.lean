import OMAStatements.S_mo_466282

namespace OMA.P_mo_466282

open OMA.S_mo_466282

theorem solution : type_of% @OMA.S_mo_466282.main := by
  intro f g hf hg
  have hcode_inj : Function.Injective (code f g) := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl i' =>
        simp only [code] at hab
        exact congrArg Sum.inl (hf.injective (by omega))
      | inr j =>
        simp only [code] at hab
        omega
    | inr j =>
      cases b with
      | inl i =>
        simp only [code] at hab
        omega
      | inr j' =>
        simp only [code] at hab
        exact congrArg Sum.inr (hg.injective (by omega))
  let S : Set ℕ := Set.range (code f g)
  have hS_inf : S.Infinite := Set.infinite_range_of_injective hcode_inj
  let _ : Infinite S := hS_inf.to_subtype
  let eS : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
  let eRange : ℕ ⊕ ℕ ≃ S := Equiv.ofInjective (code f g) hcode_inj
  let rank : (ℕ ⊕ ℕ) ≃ ℕ := eRange.trans eS.toEquiv.symm
  have hrank_lt : ∀ a b : ℕ ⊕ ℕ, rank a < rank b ↔ code f g a < code f g b := by
    intro a b
    have h1 : rank a < rank b ↔ eS (rank a) < eS (rank b) := eS.lt_iff_lt.symm
    rw [h1]
    have ha : (eS (rank a) : ℕ) = code f g a := by
      change (eS (eS.symm (eRange a)) : ℕ) = code f g a
      rw [eS.apply_symm_apply]
      rfl
    have hb : (eS (rank b) : ℕ) = code f g b := by
      change (eS (eS.symm (eRange b)) : ℕ) = code f g b
      rw [eS.apply_symm_apply]
      rfl
    change (eS (rank a) : ℕ) < (eS (rank b) : ℕ) ↔ code f g a < code f g b
    rw [ha, hb]
  refine ⟨rank, ?_, ?_, ?_, ?_, hrank_lt⟩
  · intro i j hij
    rw [hrank_lt]
    simp only [code]
    have := hf hij
    omega
  · intro i j hij
    rw [hrank_lt]
    simp only [code]
    have := hg hij
    omega
  · intro i j
    rw [hrank_lt]
    simp only [code]
    omega
  · intro i j
    rw [hrank_lt]
    simp only [code]
    omega

end OMA.P_mo_466282

theorem OMA.solution : type_of% @OMA.S_mo_466282.main :=
  OMA.P_mo_466282.solution
