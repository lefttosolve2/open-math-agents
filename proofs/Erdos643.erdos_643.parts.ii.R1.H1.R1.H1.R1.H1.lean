import OMAReductions.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R1
import Mathlib.LinearAlgebra.Matrix.Rank

open Finset

private def weight {α : Type*} [DecidableEq α] (e p : Finset α) : ℚ :=
  if p ⊆ e ∨ Disjoint p e then 1 / 3 else -(1 / 6)

private lemma triple_sum {α : Type*} [DecidableEq α] {e f : Finset α}
    (hf : f.card = 3) (hi : ¬ Disjoint f e) :
    ∑ p ∈ f.powersetCard 2, weight e p = if f ⊆ e then 1 else 0 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hf
  have pairs : ({x,y,z} : Finset α).powersetCard 2 = {{x,y},{x,z},{y,z}} := by
    have hy : y ∉ ({z} : Finset α) := by simp [hyz]
    have hx : x ∉ ({y,z} : Finset α) := by simp [hxy,hxz]
    rw [powersetCard_succ_insert hx 1, powersetCard_one]
    have hself : ({y,z} : Finset α).powersetCard 2 = {{y,z}} := by
      simpa [hyz] using powersetCard_self ({y,z} : Finset α)
    rw [hself]
    ext p
    simp [or_comm]
  have h₁ : ({x,y} : Finset α) ≠ {x,z} := by
    intro h
    have := h ▸ (show y ∈ ({x,y} : Finset α) by simp)
    simp [hxy.symm, hyz] at this
  have h₂ : ({x,y} : Finset α) ≠ {y,z} := by
    intro h
    have := h ▸ (show x ∈ ({x,y} : Finset α) by simp)
    simp [hxy, hxz] at this
  have h₃ : ({x,z} : Finset α) ≠ {y,z} := by
    intro h
    have := h ▸ (show x ∈ ({x,z} : Finset α) by simp)
    simp [hxy, hxz] at this
  rw [pairs]
  by_cases hx : x ∈ e <;> by_cases hy : y ∈ e <;> by_cases hz : z ∈ e <;>
    simp [disjoint_insert_left, disjoint_singleton_left, hx, hy, hz] at hi <;>
    norm_num [weight, h₁, h₂, h₃, hx, hy, hz, disjoint_insert_left,
      disjoint_singleton_left, insert_subset_iff]

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R1.H1 := by
  classical
  intro n F hcard hinter
  let S := ((univ : Finset (Fin n)).powersetCard 2).filter fun p => ∃ e ∈ F, p ⊆ e
  let A : Matrix (↥F) (↥S) ℚ := fun e p => weight e.val p.val
  let B : Matrix (↥S) (↥F) ℚ := fun p f => if p.val ⊆ f.val then 1 else 0
  have ident : A * B = 1 := by
    ext e f
    have hfilter : S.filter (· ⊆ f.val) = f.val.powersetCard 2 := by
      ext p
      simp only [S, mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun h => ⟨h.2,h.1.1⟩, fun h => ⟨⟨h.2, f.val, f.property, h.1⟩, h.1⟩⟩
    have hi : ¬ Disjoint f.val e.val := by
      by_cases h : f.val = e.val
      · rw [h, disjoint_self]
        have := hcard e.val e.property
        intro he
        simp_all
      · exact hinter _ f.property _ e.property h
    have heq : f.val ⊆ e.val ↔ e = f := by
      constructor
      · intro h
        exact Subtype.ext (eq_of_subset_of_card_le h (by rw [hcard _ f.property, hcard _ e.property])).symm
      · rintro rfl
        exact Subset.rfl
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ p : ↥S, weight e.val p.val * (if p.val ⊆ f.val then 1 else 0)) = _
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_subtype S (fun _ => Iff.rfl) (fun p => if p ⊆ f.val then weight e.val p else 0),
      ← sum_filter, hfilter, triple_sum (hcard _ f.property) hi]
    simp only [heq]
  have rankBound := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [ident, Matrix.rank_one] at rankBound
  change F.card ≤ S.card
  simpa only [Fintype.card_coe] using rankBound
