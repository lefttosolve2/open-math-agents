import OMAStatements.S_mo_404602

namespace OMA.P_mo_404602
open OMA.S_mo_404602

private lemma mem_rows₁_iff (v : Fin 4 → ℤ)
    (hv : ∀ j, v j = 1 ∨ v j = -1) (hv0 : v 0 = 1) :
    v ∈ rows₁ ↔ v 1 * v 2 * v 3 = 1 := by
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  have hv_eq : v = ![1, v 1, v 2, v 3] := by
    funext j
    fin_cases j
    · exact hv0
    · rfl
    · rfl
    · rfl
  rw [hv_eq]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3, rows₁]

private lemma mem_rows₂_iff (v : Fin 4 → ℤ)
    (hv : ∀ j, v j = 1 ∨ v j = -1) (hv0 : v 0 = 1) :
    v ∈ rows₂ ↔ v 1 * v 2 * v 3 = -1 := by
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  have hv_eq : v = ![1, v 1, v 2, v 3] := by
    funext j
    fin_cases j
    · exact hv0
    · rfl
    · rfl
    · rfl
  rw [hv_eq]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3, rows₂]

private lemma prod_eq_of_orth (u v : Fin 4 → ℤ)
    (hu : ∀ j, u j = 1 ∨ u j = -1) (hv : ∀ j, v j = 1 ∨ v j = -1)
    (hu0 : u 0 = 1) (hv0 : v 0 = 1) (horth : ∑ k, u k * v k = 0) :
    u 1 * u 2 * u 3 = v 1 * v 2 * v 3 := by
  rw [Fin.sum_univ_four, hu0, hv0] at horth
  have hu1 := hu 1; have hu2 := hu 2; have hu3 := hu 3
  have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
  rcases hu1 with hu1 | hu1 <;> rcases hu2 with hu2 | hu2 <;> rcases hu3 with hu3 | hu3 <;>
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> rcases hv3 with hv3 | hv3 <;>
    simp_all

theorem solution :
    ∀ X : Fin 4 → Fin 4 → ℤ,
      (∀ i j, X i j = 1 ∨ X i j = -1) → (∀ i, X i 0 = 1) →
      (∀ i j, i ≠ j → ∑ k, X i k * X j k = 0) →
      Finset.univ.image X = rows₁ ∨ Finset.univ.image X = rows₂ := by
  intro X hsign h0 horth
  have hinj : Function.Injective X := by
    intro i j hij
    by_contra hne
    have hsum := horth i j hne
    rw [hij] at hsum
    have hsq : ∀ k, X j k * X j k = 1 := fun k => by
      rcases hsign j k with h | h <;> simp [h]
    simp [hsq] at hsum
  have hcard : (Finset.univ.image X).card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hpar : ∀ i, X i 1 * X i 2 * X i 3 = X 0 1 * X 0 2 * X 0 3 := by
    intro i
    by_cases hi : i = 0
    · rw [hi]
    · exact prod_eq_of_orth (X i) (X 0) (hsign i) (hsign 0) (h0 i) (h0 0) (horth i 0 hi)
  have h0par : X 0 1 * X 0 2 * X 0 3 = 1 ∨ X 0 1 * X 0 2 * X 0 3 = -1 := by
    rcases hsign 0 1 with h1 | h1 <;> rcases hsign 0 2 with h2 | h2 <;>
      rcases hsign 0 3 with h3 | h3 <;> simp [h1, h2, h3]
  rcases h0par with hpos | hneg
  · left
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact (mem_rows₁_iff (X i) (hsign i) (h0 i)).mpr ((hpar i).trans hpos)
    · have hr1 : rows₁.card = 4 := by decide
      omega
  · right
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact (mem_rows₂_iff (X i) (hsign i) (h0 i)).mpr ((hpar i).trans hneg)
    · have hr2 : rows₂.card = 4 := by decide
      omega

end OMA.P_mo_404602

theorem OMA.solution : type_of% @OMA.S_mo_404602.main := OMA.P_mo_404602.solution
