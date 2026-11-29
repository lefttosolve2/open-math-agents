import OMAStatements.S_mo_59432

-- Credit: @Oceanswave
/-! Direct proof of `mo-59432`: sumset bounds `2|A| - 1 ≤ |A + A| ≤ |A|(|A| + 1)/2` for nonempty `A : Finset ℤ`. -/

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  refine ⟨?_, ?_⟩
  · set m := A.min' hA; set M := A.max' hA
    have hm : m ∈ A := Finset.min'_mem A hA; have hM : M ∈ A := Finset.max'_mem A hA
    have hdisj : Disjoint (A.image (m + ·)) ((A.erase m).image (M + ·)) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨b, hb, hEq⟩
      rcases Finset.mem_erase.mp hb with ⟨hbm, hbA⟩
      have h1 : a ≤ M := Finset.le_max' A a ha; have h2 : m ≤ b := Finset.min'_le A b hbA; omega
    have hsub : A.image (m + ·) ∪ (A.erase m).image (M + ·) ⊆ A + A :=
      Finset.union_subset
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact Finset.mem_add.mpr ⟨m, hm, a, ha, rfl⟩)
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩; exact Finset.mem_add.mpr ⟨M, hM, b, Finset.mem_of_mem_erase hb, rfl⟩)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (add_right_injective m),
      Finset.card_image_of_injective _ (add_right_injective M), Finset.card_erase_of_mem hm] at hcard
    omega
  · let f : Sym2 ℤ → ℤ := Sym2.lift ⟨(· + ·), add_comm⟩
    have hsub : A + A ⊆ A.sym2.image f := fun x hx => by
      rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, rfl⟩
    have hcard : (A + A).card ≤ A.card * (A.card + 1) / 2 := by
      calc (A + A).card ≤ (A.sym2.image f).card := Finset.card_le_card hsub
        _ ≤ A.sym2.card := Finset.card_image_le
        _ = Nat.choose (A.card + 1) 2 := Finset.card_sym2 A
        _ = A.card * (A.card + 1) / 2 := by rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
    omega
