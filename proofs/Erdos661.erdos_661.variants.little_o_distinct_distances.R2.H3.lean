import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2
import Mathlib
-- Step Erdos661.erdos_661.variants.little_o_distinct_distances.R2.H3: hypothesis H3 of reduction Erdos661.erdos_661.variants.little_o_distinct_distances.R2
-- Credit: @ehsanmok
-- Erdos argument: two anchors x, y; each other point is fixed up to two choices by its distance pair, so 2n - 2 <= 2 D^2.

open scoped Finset


namespace OMA.AErdos661H3

open EuclideanGeometry Finset

theorem card_bound (P : Finset ℝ²) (hP : 1 < #P) :
    #P ≤ 2 * (distinctDistances P) ^ 2 + 2 ∧ 1 ≤ distinctDistances P := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hP
  have hmem : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → dist a b ∈ distanceSet P := by
    intro a ha b hb hab
    unfold distanceSet
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
  have hD1 : 1 ≤ distinctDistances P :=
    Finset.card_pos.mpr ⟨_, hmem x hx y hy hxy⟩
  refine ⟨?_, hD1⟩
  set Q := (P.erase x).erase y with hQdef
  have hQ : #Q = #P - 2 := by
    rw [hQdef, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx]
    omega
  let f : ℝ² → ℝ × ℝ := fun z => (dist z x, dist z y)
  have hmaps : ∀ z ∈ Q, f z ∈ distanceSet P ×ˢ distanceSet P := by
    intro z hz
    simp only [hQdef, Finset.mem_erase] at hz
    obtain ⟨hzy, hzx, hzP⟩ := hz
    exact Finset.mem_product.mpr ⟨hmem z hzP x hx hzx, hmem z hzP y hy hzy⟩
  have hfib : ∀ b ∈ distanceSet P ×ˢ distanceSet P, #{a ∈ Q | f a = b} ≤ 2 := by
    intro b _
    by_contra hlt
    replace hlt := not_le.mp hlt
    obtain ⟨p₁, h₁, p₂, h₂, p, h₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
    simp only [Finset.mem_filter] at h₁ h₂ h₃
    have e1 := h₁.2
    have e2 := h₂.2
    have e3 := h₃.2
    simp only [f, Prod.ext_iff] at e1 e2 e3
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hfin hxy h12
      e1.1 e2.1 e3.1 e1.2 e2.2 e3.2 with h | h
    · exact h13 h.symm
    · exact h23 h.symm
  have key := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
  rw [Finset.card_product] at key
  have hsq : distinctDistances P ^ 2 = #(distanceSet P) * #(distanceSet P) := by
    unfold distinctDistances; ring
  omega

end OMA.AErdos661H3

open OMA.AErdos661H3 EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2.H3 := by
  intro n hn
  classical
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_subset_card_eq ℝ² (2 * n)
  obtain ⟨P, hPc, hPD⟩ := Nat.sInf_mem (s := {m : ℕ | ∃ points : Finset ℝ²,
    #points = 2 * n ∧ distinctDistances points = m}) ⟨_, P₀, hP₀, rfl⟩
  have hmin : minimalDistinctDistances ℝ² (2 * n) = distinctDistances P := hPD.symm
  rw [hmin]
  obtain ⟨h1, h2⟩ := card_bound P (by omega)
  have h3 : 1 ≤ distinctDistances P ^ 2 := Nat.one_le_pow _ _ h2
  omega

