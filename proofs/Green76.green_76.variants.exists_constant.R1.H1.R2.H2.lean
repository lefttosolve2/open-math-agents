import OMAReductions.R_Green76_green_76_variants_exists_constant_R1_H1_R2

namespace BoxPiercing

private theorem common_coordinate {ι α β : Type*} [LinearOrder β]
    (family : Finset ι) (hne : family.Nonempty) (members : ι → Finset α)
    (members_nonempty : ∀ S, (members S).Nonempty) (coord : α → β)
    (cross : ∀ S ∈ family, ∀ T ∈ family,
      ∃ i ∈ members S, ∃ j ∈ members T, coord i ≤ coord j) :
    ∃ x : β, ∀ S ∈ family,
      (∃ i ∈ members S, coord i ≤ x) ∧ (∃ i ∈ members S, x ≤ coord i) := by
  classical
  let values (S : ι) : Finset β := (members S).image coord
  let lower (S : ι) : β := (values S).min' ((members_nonempty S).image coord)
  obtain ⟨T, hT, hmax⟩ := Finset.exists_mem_eq_sup' hne lower
  refine ⟨family.sup' hne lower, fun S hS => ⟨?_, ?_⟩⟩
  · have hmin : lower S ∈ values S := Finset.min'_mem _ _
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmin
    exact ⟨i, hi, heq.trans_le (Finset.le_sup' lower hS)⟩
  · obtain ⟨i, hi, j, hj, hij⟩ := cross T hT S hS
    have hmin : lower T ≤ coord i :=
      Finset.min'_le (values T) _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    exact ⟨j, hj, hmax.trans_le (hmin.trans hij)⟩

theorem grid_helly : ∀ n k b : ℕ, 0 < k → ∀ σ : Equiv.Perm (Fin n),
    (∃ col : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → Fin b,
      ∀ S T, col S = col T → (∃ i ∈ S.val, ∃ j ∈ T.val, i ≤ j) ∧
        (∃ i ∈ S.val, ∃ j ∈ T.val, σ i ≤ σ j)) →
    ∃ P : Finset (Fin n × Fin n), P.card ≤ b ∧ ∀ S : Finset (Fin n), S.card = k → ∃ p ∈ P,
      (∃ i ∈ S, i ≤ p.1) ∧ (∃ i ∈ S, p.1 ≤ i) ∧
      (∃ i ∈ S, σ i ≤ p.2) ∧ (∃ i ∈ S, p.2 ≤ σ i) := by
  classical
  intro n k b hk σ
  rintro ⟨col, hcol⟩
  let Family := ↥((Finset.univ : Finset (Fin n)).powersetCard k)
  let fiber (c : Fin b) : Finset Family := Finset.univ.filter fun S => col S = c
  let colors : Finset (Fin b) := Finset.univ.filter fun c => (fiber c).Nonempty
  have members_nonempty (S : Family) : S.val.Nonempty :=
    Finset.card_pos.mp ((Finset.mem_powersetCard.mp S.property).2.symm ▸ hk)
  have one_color (c : ↥colors) : ∃ p : Fin n × Fin n, ∀ S ∈ fiber c.1,
      (∃ i ∈ S.val, i ≤ p.1) ∧ (∃ i ∈ S.val, p.1 ≤ i) ∧
      (∃ i ∈ S.val, σ i ≤ p.2) ∧ (∃ i ∈ S.val, p.2 ≤ σ i) := by
    have hne : (fiber c.1).Nonempty := (Finset.mem_filter.mp c.property).2
    have same (S T : Family) (hS : S ∈ fiber c.1) (hT : T ∈ fiber c.1) : col S = col T :=
      ((Finset.mem_filter.mp hS).2).trans ((Finset.mem_filter.mp hT).2).symm
    obtain ⟨x, hx⟩ := common_coordinate (fiber c.1) hne Subtype.val members_nonempty id
      (fun S hS T hT => (hcol S T (same S T hS hT)).1)
    obtain ⟨y, hy⟩ := common_coordinate (fiber c.1) hne Subtype.val members_nonempty σ
      (fun S hS T hT => (hcol S T (same S T hS hT)).2)
    exact ⟨(x, y), fun S hS => ⟨(hx S hS).1, (hx S hS).2, (hy S hS).1, (hy S hS).2⟩⟩
  choose point hits using one_color
  refine ⟨colors.attach.image point, ?_, ?_⟩
  · calc
      (colors.attach.image point).card ≤ colors.attach.card := Finset.card_image_le
      _ = colors.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_filter_le _ _
      _ = b := by simp
  · intro S hS
    let A : Family := ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
    have hA : A ∈ fiber (col A) := by simp [fiber]
    let c : ↥colors := ⟨col A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨A, hA⟩⟩⟩
    exact ⟨point c, Finset.mem_image.mpr ⟨c, Finset.mem_attach _ _, rfl⟩, hits c A hA⟩

end BoxPiercing

theorem OMA.solution : OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R2.H2 := BoxPiercing.grid_helly
