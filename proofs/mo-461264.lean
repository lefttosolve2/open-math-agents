import OMAStatements.S_mo_461264

namespace OMA.X_mo_461264

lemma build (n k : ℕ) (hkn : k < n) (hle : n ≤ k ^ 2) :
    ∃ e : Fin n → Fin k × Fin k, Function.Injective e ∧
      (∀ i : Fin n, ∀ h : i.val < k, e i = (⟨i, h⟩, ⟨i, h⟩)) ∧
      (e ⟨k, hkn⟩).1 ≠ (e ⟨k, hkn⟩).2 := by
  classical
  set T := (Finset.univ : Finset (Fin k)).offDiag with hTdef
  have hT : T.card = k * k - k := by simp [T, Finset.offDiag_card]
  have hle' : n ≤ k * k := by rw [← sq]; exact hle
  have hidx : ∀ i : Fin n, ¬ i.val < k → i.val - k < T.card := by
    intro i hi
    rw [hT]
    have := i.2
    generalize k * k = K2 at *
    omega
  have hmemT : ∀ t : Fin T.card, (T.equivFin.symm t).val.1 ≠ (T.equivFin.symm t).val.2 := by
    intro t
    have := Finset.mem_offDiag.mp (show ((T.equivFin.symm t) : Fin k × Fin k) ∈
      (Finset.univ : Finset (Fin k)).offDiag from (T.equivFin.symm t).2)
    exact this.2.2
  let e : Fin n → Fin k × Fin k := fun i =>
    if h : i.val < k then (⟨i, h⟩, ⟨i, h⟩) else (T.equivFin.symm ⟨i.val - k, hidx i h⟩).val
  have ediag : ∀ i : Fin n, ∀ h : i.val < k, e i = (⟨i, h⟩, ⟨i, h⟩) := by
    intro i h; simp only [e, dif_pos h]
  have eoff : ∀ i : Fin n, ∀ h : ¬ i.val < k,
      e i = (T.equivFin.symm ⟨i.val - k, hidx i h⟩).val := by
    intro i h; simp only [e, dif_neg h]
  refine ⟨e, ?_, ediag, ?_⟩
  · intro i j hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · rw [ediag i hi, ediag j hj] at hij
      have := congrArg (fun p => p.1.val) hij
      exact Fin.ext this
    · exfalso
      rw [ediag i hi, eoff j hj] at hij
      apply hmemT ⟨j.val - k, hidx j hj⟩
      rw [← hij]
    · exfalso
      rw [eoff i hi, ediag j hj] at hij
      apply hmemT ⟨i.val - k, hidx i hi⟩
      rw [hij]
    · rw [eoff i hi, eoff j hj] at hij
      have h2 := T.equivFin.symm.injective (Subtype.val_injective hij)
      have h3 := congrArg Fin.val h2
      simp only at h3
      apply Fin.ext
      omega
  · have h : ¬ (⟨k, hkn⟩ : Fin n).val < k := by simp
    rw [eoff _ h]
    exact hmemT _

end OMA.X_mo_461264

open OMA.X_mo_461264 in
theorem OMA.solution : type_of% @OMA.S_mo_461264.main := by
  intro n k hk hkn
  constructor
  · intro hF
    by_contra hlt
    push_neg at hlt
    obtain ⟨e, he, ediag, eoff⟩ := build n k hkn hlt
    have hsurj1 : Function.Surjective (fun i => (e i).1) := by
      intro a
      refine ⟨⟨a.val, lt_trans a.2 hkn⟩, ?_⟩
      simp only
      rw [ediag _ a.2]
    have hsurj2 : Function.Surjective (fun i => (e i).2) := by
      intro a
      refine ⟨⟨a.val, lt_trans a.2 hkn⟩, ?_⟩
      simp only
      rw [ediag _ a.2]
    have hdiff : ¬ ∀ x y, ((e x).1 = (e y).1 ↔ (e x).2 = (e y).2) := by
      intro hall
      set a := (e ⟨k, hkn⟩).1 with ha
      have hy := ediag ⟨a.val, lt_trans a.2 hkn⟩ a.2
      have := (hall ⟨k, hkn⟩ ⟨a.val, lt_trans a.2 hkn⟩).mp (by rw [hy])
      rw [hy] at this
      exact eoff (by rw [this])
    obtain ⟨x, y, hxy, h1, h2⟩ := hF _ _ hsurj1 hsurj2 hdiff
    exact hxy (he (Prod.ext h1 h2))
  · intro hlt c₁ c₂ _ _ _
    obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun x => (c₁ x, c₂ x)) (by simp [Fintype.card_prod, Fintype.card_fin]; nlinarith)
    exact ⟨x, y, hne, (Prod.ext_iff.mp heq).1, (Prod.ext_iff.mp heq).2⟩
