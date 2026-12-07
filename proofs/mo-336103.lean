import OMAStatements.S_mo_336103

open Pointwise

private abbrev Perm3 := Equiv.Perm (Fin 3)

private theorem card_perm3 : Fintype.card Perm3 = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private theorem square_eq_univ (X : Finset Perm3) (hX : 3 < X.card) :
    X * X = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro g
  let Y := X.image fun a => a⁻¹ * g
  have hY : Y.card = X.card := by
    exact Finset.card_image_of_injective X (fun _ _ h => inv_injective (mul_right_cancel h))
  have hUnion : (X ∪ Y).card ≤ 6 := card_perm3 ▸ Finset.card_le_univ (X ∪ Y)
  have hCards := Finset.card_union_add_card_inter X Y
  obtain ⟨a, ha⟩ : (X ∩ Y).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨haX, haY⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hbX, hb⟩ := Finset.mem_image.mp haY
  exact Finset.mem_mul.mpr ⟨b, hbX, a, haX, by rw [← hb, mul_inv_cancel_left]⟩

private def swap01 : Perm3 := Equiv.swap 0 1
private def swap12 : Perm3 := Equiv.swap 1 2
private def swap02 : Perm3 := Equiv.swap 0 2

private def swaps : Finset Perm3 := {swap01, swap12, swap02}

private def allPerms : Finset Perm3 :=
  {1, swap01, swap12, swap02, swap01 * swap12, swap12 * swap01}

private theorem swaps_generate : Subgroup.closure (swaps : Set Perm3) = ⊤ := by
  have hAll : allPerms = Finset.univ :=
    Finset.eq_univ_of_card _ (card_perm3.symm ▸ (show allPerms.card = 6 by decide))
  have h01 : swap01 ∈ Subgroup.closure (swaps : Set Perm3) :=
    Subgroup.subset_closure (show swap01 ∈ swaps by decide)
  have h12 : swap12 ∈ Subgroup.closure (swaps : Set Perm3) :=
    Subgroup.subset_closure (show swap12 ∈ swaps by decide)
  have h02 : swap02 ∈ Subgroup.closure (swaps : Set Perm3) :=
    Subgroup.subset_closure (show swap02 ∈ swaps by decide)
  apply (Subgroup.eq_top_iff' _).mpr
  intro g
  have hg : g ∈ allPerms := hAll.symm ▸ Finset.mem_univ g
  simp only [allPerms, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact h01
  · exact h12
  · exact h02
  · exact Subgroup.mul_mem _ h01 h12
  · exact Subgroup.mul_mem _ h12 h01

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  constructor
  · intro X hX _
    have hSquare := square_eq_univ X hX
    obtain ⟨x, hx⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
    apply Finset.eq_univ_of_forall
    intro g
    apply Finset.mem_mul.mpr
    refine ⟨g * x⁻¹, ?_, x, hx, inv_mul_cancel_right g x⟩
    rw [hSquare]
    exact Finset.mem_univ _
  · intro t ht
    by_contra! h
    have hc : swaps.card = 3 := by decide
    have heq := ht swaps (by omega) swaps_generate
    have hOne : (1 : Perm3) ∈ swaps * swaps * swaps := by
      rw [heq]
      exact Finset.mem_univ _
    exact (show (1 : Perm3) ∉ swaps * swaps * swaps by decide) hOne
