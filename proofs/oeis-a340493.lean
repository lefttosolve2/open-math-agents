import OMAStatements.S_oeis_a340493

namespace OMA.S_oeis_a340493

noncomputable abbrev positions (n : ℕ) : Finset (ℕ × ℕ) :=
  (tableRectangle n).image Prod.fst

lemma positions_eq (n : ℕ) :
    positions n = Finset.range (partitionNumber n) ×ˢ
      Finset.range (Fintype.card (Column n)) := by
  let er := Fintype.equivFin (Nat.Partition n)
  let ec := Fintype.equivFin (Column n)
  ext x
  simp only [positions, tableRectangle, Finset.image_image, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨⟨r, c⟩, rfl⟩
    exact ⟨(er r).isLt, (ec c).isLt⟩
  · rintro ⟨hr, hc⟩
    exact ⟨(er.symm ⟨x.1, hr⟩, ec.symm ⟨x.2, hc⟩), by
      change ((er (er.symm ⟨x.1, hr⟩)).val, (ec (ec.symm ⟨x.2, hc⟩)).val) = x
      simp⟩

lemma rectangle_inj (n : ℕ) :
    Set.InjOn Prod.fst (↑(tableRectangle n) : Set ((ℕ × ℕ) × Finset ℕ)) := by
  intro x hx y hy h
  change x ∈ tableRectangle n at hx
  change y ∈ tableRectangle n at hy
  unfold tableRectangle at hx hy
  obtain ⟨⟨r, c⟩, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨r', c'⟩, _, rfl⟩ := Finset.mem_image.mp hy
  have hr : r = r' := (Fintype.equivFin (Nat.Partition n)).injective
    (Fin.ext (congrArg Prod.fst h))
  have hc : c = c' := (Fintype.equivFin (Column n)).injective
    (Fin.ext (congrArg Prod.snd h))
  subst r'
  subst c'
  rfl

lemma column_card (n : ℕ) : Fintype.card (Column n) = (Finset.range n).sum partitionNumber := by
  unfold Column
  rw [Fintype.card_sigma]
  exact Fin.sum_univ_eq_sum_range partitionNumber n

lemma positions_card (n : ℕ) : (positions n).card = a340492 n := by
  rw [positions_eq, Finset.card_product, Finset.card_range, Finset.card_range, column_card, a340492]

lemma partition_mono : Monotone partitionNumber := by
  apply monotone_nat_of_le_succ
  intro n
  let f : Nat.Partition n → Nat.Partition (n + 1) := fun p =>
    ⟨p.parts + {1}, by
      intro i hi
      rcases Multiset.mem_add.mp hi with hi | hi
      · exact p.parts_pos hi
      · have : i = 1 := by simpa using hi
        subst i
        exact Nat.one_pos,
      by simp [Multiset.sum_add, p.parts_sum]⟩
  apply Fintype.card_le_of_injective f
  intro p q h
  apply Nat.Partition.ext
  exact add_right_cancel (congrArg Nat.Partition.parts h : p.parts + {1} = q.parts + {1})

lemma column_mono : Monotone (fun n => Fintype.card (Column n)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [column_card, column_card, Finset.sum_range_succ]
  exact Nat.le_add_right _ _

lemma positions_mono {m n : ℕ} (h : m ≤ n) : positions m ⊆ positions n := by
  rw [positions_eq, positions_eq]
  intro x hx
  simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 (partition_mono h), lt_of_lt_of_le hx.2 (column_mono h)⟩

lemma section_image (n : ℕ) :
    (sectionCells n).image Prod.fst = positions n \ positions (n - 1) := by
  ext x
  simp only [Finset.mem_sdiff, positions, Finset.mem_image, sectionCells, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, hny⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hny⟩
  · rintro ⟨⟨y, hy, rfl⟩, hny⟩
    exact ⟨y, ⟨hy, hny⟩, rfl⟩

lemma section_card (n : ℕ) : (sectionCells n).card = a340492 n - a340492 (n - 1) := by
  have hinj : Set.InjOn Prod.fst (↑(sectionCells n) : Set ((ℕ × ℕ) × Finset ℕ)) := by
    intro x hx y hy h
    exact rectangle_inj n (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
  rw [← Finset.card_image_of_injOn hinj, section_image,
    Finset.card_sdiff_of_subset (positions_mono (Nat.sub_le n 1)), positions_card, positions_card]

end OMA.S_oeis_a340493

open OMA.S_oeis_a340493

theorem OMA.solution : type_of% @OMA.S_oeis_a340493.main := by
  intro n hn
  rw [section_card, a340493]
  split
  · subst n
    simp [a340492, partitionNumber]
  · rfl
