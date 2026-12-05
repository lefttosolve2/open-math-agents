import OMAStatements.S_mo_134188
import Mathlib

namespace OMA.Aux134188

lemma prod_erase_eq {n : ℕ} (R : Fin (n + 1) → ℝ) (hR : ∀ i, R i ≠ 0) (i : Fin (n + 1)) :
    ∏ h ∈ Finset.univ.erase i, R h = (∏ h, R h) / R i := by
  rw [eq_div_iff (hR i), mul_comm]
  exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)

lemma key {n : ℕ} (φ : Fin (n + 1) → Fin (n + 1) → ℝ) (X R : Fin (n + 1) → ℝ)
    (hR : ∀ i, R i ≠ 0) (j : Fin (n + 1)) :
    ∑ i, φ i j * X i * ∏ h ∈ Finset.univ.erase i, R h
      = (∏ h, R h) * ∑ i, φ i j * X i / R i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [prod_erase_eq R hR i]
  ring

end OMA.Aux134188

theorem OMA.solution : type_of% @OMA.S_mo_134188.main := by
  intro n φ X Φ Ω
  constructor
  · rintro ⟨hne, hΦ, hΩ⟩
    have hΩ0 : Ω 0 ≠ 0 := (hne 0).2
    have hR : ∀ i, OMA.S_mo_134188.rowForm φ X (fun j => Ω 0 / Ω j) i = Ω 0 * Φ i := by
      intro i
      unfold OMA.S_mo_134188.rowForm
      rw [hΦ i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hRne : ∀ i, OMA.S_mo_134188.rowForm φ X (fun j => Ω 0 / Ω j) i ≠ 0 := by
      intro i
      rw [hR i]
      exact mul_ne_zero hΩ0 (hne i).1
    refine ⟨fun j => Ω 0 / Ω j, (Ω 0)⁻¹, inv_ne_zero hΩ0, div_self hΩ0, ⟨?_, hRne, ?_⟩, ?_, ?_⟩
    · intro j
      exact div_ne_zero hΩ0 (hne j).2
    · intro j
      rw [OMA.Aux134188.key φ X _ hRne j]
      have hS : ∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X (fun j => Ω 0 / Ω j) i
          = Ω j / Ω 0 := by
        rw [hΩ j, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [hR i]
        have h1 := (hne i).1
        field_simp
      rw [hS]
      have h2 := (hne j).2
      field_simp
    · intro i
      rw [hR i]
      field_simp
    · intro j
      have h2 := (hne j).2
      field_simp
  · rintro ⟨y, c, hc, hy0, ⟨hy, hRne, hpoly⟩, hΦ, hΩ⟩
    have hP : (∏ i, OMA.S_mo_134188.rowForm φ X y i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hRne i)
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hΦ i]
      exact mul_ne_zero hc (hRne i)
    · rw [hΩ i]
      exact inv_ne_zero (mul_ne_zero hc (hy i))
    · intro i
      rw [hΦ i]
      unfold OMA.S_mo_134188.rowForm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hΩ j]
      have := hy j
      field_simp
    · intro j
      have h1 := hpoly j
      rw [OMA.Aux134188.key φ X _ hRne j] at h1
      have h2 : y j * ∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i = 1 := by
        have h3 : (∏ i, OMA.S_mo_134188.rowForm φ X y i) *
            (y j * ∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i)
            = (∏ i, OMA.S_mo_134188.rowForm φ X y i) * 1 := by
          linear_combination h1
        exact mul_left_cancel₀ hP h3
      have h4 : ∑ i, φ i j * X i / Φ i
          = (∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i) / c := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [hΦ i]
        have := hRne i
        field_simp
      rw [h4, hΩ j]
      have hyj := hy j
      have h5 : ∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i = (y j)⁻¹ := by
        exact eq_inv_of_mul_eq_one_right h2
      rw [h5]
      field_simp
