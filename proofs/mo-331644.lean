import OMAStatements.S_mo_331644

open OMA.S_mo_331644

private lemma reduce_negative {α : Type} [DecidableEq α] (l : List α) :
    FreeGroup.reduce (l.map fun a => (a, false)) = l.map fun a => (a, false) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, FreeGroup.reduce.cons, ih]
    cases l <;> simp

private lemma word_injective (k : ℕ) : Function.Injective (@inverseWord k) := by
  intro σ τ h
  have eq := congrArg FreeGroup.toWord h
  simp only [inverseWord, FreeGroup.toWord_mk] at eq
  rw [List.ofFn_comp' (fun i => σ i) (fun a => (a, false)),
    List.ofFn_comp' (fun i => τ i) (fun a => (a, false)), reduce_negative, reduce_negative] at eq
  rw [← List.ofFn_comp', ← List.ofFn_comp'] at eq
  exact Equiv.ext fun i => congrArg Prod.fst (congrFun (List.ofFn_injective eq) i)

theorem OMA.solution : type_of% @OMA.S_mo_331644.main := by
  classical
  intro n _
  refine ⟨?_, ?_, ⟨fun _ => 1, fun _ => 0, by simp⟩⟩
  · have hc : (laurent (n*n+1)).coeff (inverseWord (1 : Equiv.Perm (Degree n))) = 1 := by
      rw [laurent, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [MonoidAlgebra.coeff_single_apply, (word_injective _).eq_iff]
      simp
    intro h
    rw [h] at hc
    norm_num at hc
  · intro X Y _
    let v : Degree n → Mat n := fun i => (X i - Y i)⁻¹
    let m := MultilinearMap.mkPiAlgebraFin ℂ (n*n+1) (Mat n)
    have hn : ¬ LinearIndependent ℂ v := by
      intro h
      have := h.fintype_card_le_finrank
      simp [Module.finrank_matrix] at this
    simpa only [alternatingProduct, MultilinearMap.alternatization_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply, m, v] using
      (MultilinearMap.alternatization m).map_linearDependent v hn
