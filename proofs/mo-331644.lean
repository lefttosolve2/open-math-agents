import OMAStatements.S_mo_331644

namespace OMA.X_mo_331644

open OMA.S_mo_331644

private theorem reduce_negative {α : Type} [DecidableEq α] (l : List α) :
    FreeGroup.reduce (l.map fun a => (a, false)) = l.map fun a => (a, false) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, FreeGroup.reduce.cons, ih]
    cases l <;> simp

private theorem inverseWord_injective (k : ℕ) :
    Function.Injective (inverseWord : Equiv.Perm (Fin k) → FreeGroup (Fin k)) := by
  intro σ τ h
  have normal (ρ : Equiv.Perm (Fin k)) :
      (inverseWord ρ).toWord = List.ofFn (fun i => (ρ i, false)) := by
    rw [inverseWord, FreeGroup.toWord_mk]
    simpa only [List.map_ofFn, Function.comp_def] using reduce_negative (List.ofFn fun i => ρ i)
  have hw := congrArg FreeGroup.toWord h
  rw [normal, normal] at hw
  have hh := List.ofFn_injective hw
  apply Equiv.ext
  intro i
  exact congrArg Prod.fst (congrFun hh i)

private theorem laurent_ne_zero (k : ℕ) : laurent k ≠ 0 := by
  classical
  let e : Equiv.Perm (Fin k) := Equiv.refl _
  have hcoeff : (laurent k).coeff (inverseWord e) = 1 := by
    rw [laurent, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single e]
    · simp [e, MonoidAlgebra.coeff_single]
    · intro σ _ hσ
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne ((inverseWord_injective k).ne hσ).symm]
    · simp
  intro h
  rw [h] at hcoeff
  simp at hcoeff

private theorem alternating_zero (n : ℕ) (x : Degree n → Mat n) :
    alternatingProduct x = 0 := by
  have he : alternatingProduct x =
      MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin ℂ (n*n+1) (Mat n)) x := by
    simp only [alternatingProduct, MultilinearMap.alternatization_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  rw [he]
  apply AlternatingMap.map_linearDependent
  intro h
  have hdim := h.fintype_card_le_finrank
  change Fintype.card (Fin (n*n+1)) ≤ Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) at hdim
  simp [Module.finrank_matrix] at hdim

theorem solve : type_of% @OMA.S_mo_331644.main := by
  intro n _
  exact ⟨laurent_ne_zero _, fun X Y _ => alternating_zero n _, ⟨fun _ => 1, fun _ => 0, by simp⟩⟩

end OMA.X_mo_331644

theorem OMA.solution : type_of% @OMA.S_mo_331644.main :=
  OMA.X_mo_331644.solve
