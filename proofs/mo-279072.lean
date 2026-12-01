import OMAStatements.S_mo_279072

/-!
For the shape `(2)`, exchanging the two single-entry columns of the first tableau preserves its
Schur class. Pairing with the unchanged second tableau by the dot product distinguishes the two
bideterminants. The shape has no lexicographically larger partition of the same size.
-/

open scoped TensorProduct
open OMA.S_mo_279072

private abbrev row := Nat.Partition.indiscrete 2
private abbrev V := ℚ × ℚ

private theorem row_height (j : Fin 2) : height row j = 1 := by
  fin_cases j <;> decide +kernel

private theorem not_before_row (s : Nat.Partition 2) : ¬ before row s := by
  rw [before, Nat.Partition.indiscrete_parts (by decide), Multiset.sort_singleton]
  generalize hs : s.parts.sort (fun i j => j ≤ i) = l
  intro h
  cases h with
  | rel h =>
    rename_i a l
    have hm : a ∈ s.parts := (Multiset.mem_sort _).mp (hs.symm ▸ List.mem_cons_self)
    exact (not_lt_of_ge ((Multiset.le_sum_of_mem hm).trans_eq s.parts_sum)) h
  | cons h =>
    cases h with
    | nil =>
      rename_i a l
      have hsum : (2 :: a :: l).sum = 2 := by
        rw [← hs]
        exact (congrArg Multiset.sum (Multiset.sort_eq s.parts _)).trans s.parts_sum
      have hm : a ∈ s.parts :=
        (Multiset.mem_sort _).mp (hs.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hpos := s.parts_pos hm
      simp only [List.sum_cons] at hsum
      omega

private def cell (j : Fin 2) : Fin (height row j) :=
  Fin.cast (row_height j).symm 0

private instance (j : Fin 2) : Subsingleton (Fin (height row j)) := by
  rw [row_height]
  infer_instance

private noncomputable def dot : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.1 + x.2 * y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

private noncomputable def dot_eval : SymmetricAlgebra ℚ (V ⊗[ℚ] V) →ₐ[ℚ] ℚ :=
  SymmetricAlgebra.lift (TensorProduct.lift dot)

private theorem dot_eval_bidet (f g : Tableau row V) :
    dot_eval (bidet ℚ f g) = ∏ j : Fin 2, dot (f ⟨j, cell j⟩) (g ⟨j, cell j⟩) := by
  rw [bidet, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  let : Unique (Fin (height row j)) := uniqueOfSubsingleton (cell j)
  rw [Matrix.det_unique]
  have hd : (default : Fin (height row j)) = cell j := Subsingleton.elim _ _
  simp [dot_eval, Matrix.of_apply, hd]

private def tableau : Tableau row V :=
  fun a => if a.1 = 0 then (1, 0) else (0, 1)

private abbrev swapped : Tableau row V := exchange tableau 0 1 Finset.univ Finset.univ

private theorem exchange_relation :
    (relations ℚ row V).mkQ (columnTensor ℚ tableau) =
      (relations ℚ row V).mkQ (columnTensor ℚ swapped) := by
  classical
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply Submodule.subset_span
  refine ⟨tableau, 0, 1, by decide, Finset.univ, ?_⟩
  have hc : (Finset.univ : Finset (Fin (height row 1))).card =
      (Finset.univ : Finset (Fin (height row 0))).card := by simp [row_height]
  rw [hc, Finset.powersetCard_self, Finset.sum_singleton]

private theorem swapped_at_zero : swapped ⟨0, cell 0⟩ = (0, 1) := by
  let : Unique (Fin (height row 1)) := uniqueOfSubsingleton (cell 1)
  have hpos (j : Fin 2) (i : Fin (height row j)) :
      position Finset.univ i = 0 := by
    have hfilter : Finset.univ.filter (fun k => k < i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ => by
        rw [Subsingleton.elim k i]
        exact lt_irrefl _
    simp [position, hfilter]
  simp only [swapped, exchange, Finset.mem_univ, if_true, hpos,
    eq_self, Finset.filter_true]
  simp [Finset.univ_unique, tableau]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279072.main) := by
  intro h
  obtain ⟨e, he⟩ := h ℚ V V 2 row
  obtain ⟨hx, hx'⟩ := he tableau tableau
  obtain ⟨hy, hy'⟩ := he swapped tableau
  let q := (relations ℚ row V).mkQ (columnTensor ℚ tableau)
  have ht := congrArg (fun x : Schur ℚ row V => TensorProduct.tmul ℚ x q) exchange_relation
  have heq := congrArg (fun x : Schur ℚ row V ⊗[ℚ] Schur ℚ row V => e x) ht
  have hquot := hx'.symm.trans (heq.trans hy')
  have hmem := sub_eq_zero.mpr hquot
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  have hfil : filtration ℚ (before row) V V = ⊥ := by
    apply le_antisymm _ bot_le
    rw [filtration, Submodule.span_le]
    rintro x ⟨s, hs, _⟩
    exact (not_before_row s hs).elim
  change bidet ℚ tableau tableau - bidet ℚ swapped tableau ∈ filtration ℚ (before row) V V at hmem
  rw [hfil, Submodule.mem_bot, sub_eq_zero] at hmem
  have hval := congrArg dot_eval hmem
  have hone : dot_eval (bidet ℚ tableau tableau) = 1 := by
    norm_num [dot_eval_bidet, Fin.prod_univ_two, tableau, dot, LinearMap.mk₂_apply]
  have hzero : dot_eval (bidet ℚ swapped tableau) = 0 := by
    rw [dot_eval_bidet, Fin.prod_univ_two, swapped_at_zero]
    norm_num [tableau, dot, LinearMap.mk₂_apply]
  rw [hone, hzero] at hval
  exact one_ne_zero hval
