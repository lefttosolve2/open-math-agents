import OMAStatements.S_mo_186301

open OMA.S_mo_186301

private def partition (i : Fin 3) : Setoid (Fin 3) :=
  Setoid.ker (fun x : Fin 3 => decide (x = i))

private theorem partition_inf {i j : Fin 3} (hij : i ≠ j) :
    partition i ⊓ partition j = ⊥ := by
  apply le_antisymm _ bot_le
  intro x y h
  change x = y
  obtain ⟨hi, hj⟩ := Setoid.inf_iff_and.mp h
  have check : ∀ i j x y : Fin 3, i ≠ j →
      decide (x = i) = decide (y = i) → decide (x = j) = decide (y = j) → x = y := by decide
  exact check i j x y hij hi hj

private theorem partition_sup {i j : Fin 3} (hij : i ≠ j) :
    partition i ⊔ partition j = ⊤ := by
  have hex : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨k, hki, hkj⟩ := hex
  let s := partition i ⊔ partition j
  have hrel (x : Fin 3) : s x k := by
    by_cases hx : x = i
    · apply Setoid.le_def.mp (le_sup_right : partition j ≤ s)
      change decide (x = j) = decide (k = j)
      simp [hx, hij, hkj]
    · apply Setoid.le_def.mp (le_sup_left : partition i ≤ s)
      change decide (x = i) = decide (k = i)
      simp [hx, hki]
  exact Setoid.eq_top_iff.mpr fun x y => s.trans' (hrel x) (s.symm' (hrel y))

private theorem toSimp_modular {A : Type} [Lattice A] [BoundedOrder A] (a b : A) :
    toSimp A a + toSimp A b = toSimp A (a ⊔ b) + toSimp A (a ⊓ b) := by
  have hr : Finsupp.single a (1 : ℝ) + Finsupp.single b 1 -
      Finsupp.single (a ⊔ b) 1 - Finsupp.single (a ⊓ b) 1 ∈ rel A :=
    Submodule.subset_span (Or.inr ⟨(a, b), rfl⟩)
  have hzero := (Submodule.Quotient.mk_eq_zero (p := rel A)).mpr hr
  change (rel A).mkQ (_ + _ - _ - _) = 0 at hzero
  simp only [map_sub, map_add] at hzero
  change toSimp A a + toSimp A b - toSimp A (a ⊔ b) - toSimp A (a ⊓ b) = 0 at hzero
  exact sub_eq_zero.mp (by simpa only [sub_add_eq_sub_sub] using hzero)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186301.main) := by
  intro hinj
  let A := Setoid (Fin 3)
  have h01 := toSimp_modular (partition 0) (partition 1)
  have h02 := toSimp_modular (partition 0) (partition 2)
  rw [partition_inf (by decide : (0 : Fin 3) ≠ 1),
    partition_sup (by decide : (0 : Fin 3) ≠ 1)] at h01
  rw [partition_inf (by decide : (0 : Fin 3) ≠ 2),
    partition_sup (by decide : (0 : Fin 3) ≠ 2)] at h02
  have h : partition 1 = partition 2 :=
    hinj A (add_left_cancel (h01.trans h02.symm))
  have hr : partition 1 0 2 := by
    change decide ((0 : Fin 3) = 1) = decide ((2 : Fin 3) = 1)
    decide
  rw [h] at hr
  change decide ((0 : Fin 3) = 2) = decide ((2 : Fin 3) = 2) at hr
  contradiction
