import OMAStatements.S_mo_265360

open scoped BigOperators
open OMA.S_mo_265360

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  classical
  intro n q _ d hd A
  let K := (modRows d hd A).ker
  let L := solutionLattice d hd A
  let snf := L.smithNormalForm (Pi.basisFun ℤ (Fin n))
  change (∀ x : Fin n → ℤ, x ∈ L ↔ ∀ i, (d i : ℤ) ∣ ∑ j, A i j * x j) ∧
    snf.1 = n ∧ Nat.card K = q ^ n / ∏ i : Fin snf.1, (snf.2.a i).natAbs
  have hs : Function.Surjective (reduce q : (Fin n → ℤ) → (Fin n → ZMod q)) := by
    intro x
    choose y hy using (fun i => ZMod.intCast_surjective (x i))
    exact ⟨y, funext hy⟩
  have hidx : L.toAddSubgroup.index = K.index := K.index_comap_of_surjective hs
  haveI : Finite ((Fin n → ZMod q) ⧸ K) := inferInstance
  have hK : K.index ≠ 0 := K.index_ne_zero_of_finite
  have hr := (snf.2.toAddSubgroup_index_ne_zero_iff).mp (hidx ▸ hK)
  have hr' : snf.1 = n := by simpa using hr
  have hprod : L.toAddSubgroup.index = ∏ i : Fin snf.1, (snf.2.a i).natAbs := by
    rw [snf.2.toAddSubgroup_index_eq_ite, if_pos hr]
    simp only [Ideal.span_singleton_toAddSubgroup_eq_zmultiples, Int.index_zmultiples]
  constructor
  · intro x
    change (modRows d hd A (reduce q x) = 0) ↔ _
    rw [funext_iff]
    apply forall_congr'
    intro i
    change (∑ j, (A i j : ZMod (d i)) * ZMod.castHom (hd i) (ZMod (d i))
      (x j : ZMod q)) = 0 ↔ _
    simp only [map_intCast, ← Int.cast_mul, ← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨hr', ?_⟩
  have hcard : Nat.card (Fin n → ZMod q) = q ^ n := by
    simp [Nat.card_eq_fintype_card, Fintype.card_fun]
  rw [← hprod, hidx, ← hcard, ← K.card_mul_index, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hK)]
