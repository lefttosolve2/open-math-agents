import OMAStatements.S_mo_473264
import Mathlib

open OMA.S_mo_473264

theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  intro μ n t j A B hA hB hcard σ hσ
  have hcol : ∀ x, colOf t (σ.symm x) = colOf t x := by
    intro x
    have hx : x ∈ column t (colOf t x) := by simp [column]
    rw [← hσ (colOf t x), Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [column, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp [hy]
  have hrow : ∀ x, rowOf (actOn σ t) x = rowOf t (σ.symm x) := by
    intro x; rfl
  have hex : ∀ y, j ≤ colOf t y → ∃ z ∈ column t j, rowOf t z = rowOf t y := by
    intro y hy
    have hc : ((t.symm y).1.1, (t.symm y).1.2) ∈ μ := (t.symm y).2
    have hm : ((t.symm y).1.1, j) ∈ μ := μ.up_left_mem le_rfl hy hc
    refine ⟨t ⟨_, hm⟩, ?_, ?_⟩
    · rw [column, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [colOf, cellOf]⟩
    · simp [rowOf, cellOf]
  have hinj : Set.InjOn (rowOf t) (column t j) := by
    intro y hy y' hy' h
    simp only [column, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy hy'
    apply t.symm.injective
    apply Subtype.ext
    exact Prod.ext h (hy.trans hy'.symm)
  have hR : ((column t j).image (rowOf t)).card < (A ∪ B).card := by
    rw [Finset.card_image_of_injOn hinj]; exact hcard
  obtain ⟨a, ha, b, hb, hab, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hR
    (f := rowOf (actOn σ t)) (by
      intro x hx
      rw [hrow]
      have hj : j ≤ colOf t (σ.symm x) := by
        rw [hcol]
        rcases Finset.mem_union.mp hx with h | h
        · have := hA h; simp [column] at this; omega
        · have := hB h; simp [column] at this; omega
      obtain ⟨z, hz, hz'⟩ := hex _ hj
      exact Finset.mem_image.mpr ⟨z, hz, hz'⟩)
  exact ⟨a, ha, b, hb, hab, h⟩
