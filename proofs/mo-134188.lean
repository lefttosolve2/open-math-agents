import OMAStatements.S_mo_134188
import Mathlib

open Finset

private lemma prod_div_self {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, f x ≠ 0) {i : α} (hi : i ∈ s) :
    (∏ h ∈ s, f h) / f i = ∏ h ∈ s.erase i, f h := by
  have hmul : f i * ∏ h ∈ s.erase i, f h = ∏ h ∈ s, f h :=
    Finset.mul_prod_erase s f hi
  exact (div_eq_iff (hf i hi)).mpr (by linarith [mul_comm (f i) (∏ h ∈ s.erase i, f h)])

theorem OMA.solution : type_of% @OMA.S_mo_134188.main := by
  intro n φ X Φ Ω
  constructor
  · rintro ⟨hneq, hΦ, hΩ⟩
    have hΩ0 : Ω 0 ≠ 0 := (hneq 0).2
    refine ⟨fun j => Ω 0 * (Ω j)⁻¹, (Ω 0)⁻¹, inv_ne_zero hΩ0, ?_, ?_, ?_, ?_⟩
    · exact mul_inv_cancel₀ hΩ0
    · refine ⟨?_, ?_, ?_⟩
      · intro j
        exact mul_ne_zero hΩ0 (inv_ne_zero (hneq j).2)
      · intro i
        have hrow : Φ i = (Ω 0)⁻¹ * OMA.S_mo_134188.rowForm φ X (fun j => Ω 0 * (Ω j)⁻¹) i := by
          rw [hΦ i, OMA.S_mo_134188.rowForm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hΩ0, (hneq j).2]
        intro h0
        rw [h0, mul_zero] at hrow
        exact (hneq i).1 hrow
      · intro j
        have hrf_ne : ∀ i : Fin (n + 1), OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i ≠ 0 := by
          intro i h0
          have hrow : Φ i = (Ω 0)⁻¹ * OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i := by
            rw [hΦ i, OMA.S_mo_134188.rowForm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            field_simp [hΩ0, (hneq k).2]
          rw [h0, mul_zero] at hrow
          exact (hneq i).1 hrow
        have hP_ne : ∏ i : Fin (n + 1), OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => hrf_ne i
        have hrow_eq : ∀ i, Φ i = (Ω 0)⁻¹ * OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i := by
          intro i
          rw [hΦ i, OMA.S_mo_134188.rowForm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp [hΩ0, (hneq k).2]
        have hsum : (Ω 0 * (Ω j)⁻¹) * ∑ i, φ i j * X i /
            OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i = 1 := by
          have h1 : Ω j = Ω 0 * ∑ i, φ i j * X i /
              OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i := by
            rw [hΩ j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hrow_eq i]
            field_simp [hΩ0, hrf_ne i]
          calc (Ω 0 * (Ω j)⁻¹) * ∑ i, φ i j * X i /
                OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i
              = (Ω j)⁻¹ * (Ω 0 * ∑ i, φ i j * X i /
                OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i) := by ring
            _ = (Ω j)⁻¹ * Ω j := by rw [← h1]
            _ = 1 := inv_mul_cancel₀ (hneq j).2
        calc (Ω 0 * (Ω j)⁻¹) * ∑ i, φ i j * X i *
              ∏ h ∈ univ.erase i, OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) h
            = (Ω 0 * (Ω j)⁻¹) * ∑ i, (φ i j * X i /
                OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i) *
                ∏ h : Fin (n + 1), OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) h := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← prod_div_self univ _ (fun x _ => hrf_ne x) (mem_univ i)]
              ring
          _ = ((Ω 0 * (Ω j)⁻¹) * ∑ i, φ i j * X i /
                OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) i) *
                ∏ h : Fin (n + 1), OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) h := by
              rw [← Finset.sum_mul]; ring
          _ = ∏ h : Fin (n + 1), OMA.S_mo_134188.rowForm φ X (fun k => Ω 0 * (Ω k)⁻¹) h := by
              rw [hsum, one_mul]
    · intro i
      rw [hΦ i, OMA.S_mo_134188.rowForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hΩ0, (hneq j).2]
    · intro j
      field_simp [hΩ0, (hneq j).2]
  · rintro ⟨y, c, hc, _, ⟨hy, hrf, hpoly⟩, hΦ, hΩ⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨by rw [hΦ i]; exact mul_ne_zero hc (hrf i),
             by rw [hΩ i]; exact inv_ne_zero (mul_ne_zero hc (hy i))⟩
    · intro i
      rw [hΦ i, OMA.S_mo_134188.rowForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hΩ j, div_inv_eq_mul]
      ring
    · intro j
      have hP_ne : ∏ i : Fin (n + 1), OMA.S_mo_134188.rowForm φ X y i ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hrf i
      have hsum1 : y j * ∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i = 1 := by
        have h1 := hpoly j
        have h2 : ∑ i, φ i j * X i * ∏ h ∈ univ.erase i, OMA.S_mo_134188.rowForm φ X y h =
            (∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i) *
              ∏ h : Fin (n + 1), OMA.S_mo_134188.rowForm φ X y h := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← prod_div_self univ _ (fun x _ => hrf x) (mem_univ i)]
          ring
        rw [h2, ← mul_assoc] at h1
        exact mul_right_cancel₀ hP_ne (by simpa using h1)
      rw [hΩ j]
      have hsum2 : ∑ i, φ i j * X i / Φ i =
          c⁻¹ * ∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hΦ i]
        field_simp [hc, hrf i]
      rw [hsum2]
      have hmul : (c * y j) * (c⁻¹ * ∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i) = 1 := by
        calc (c * y j) * (c⁻¹ * ∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i)
            = (c * c⁻¹) * (y j * ∑ i, φ i j * X i / OMA.S_mo_134188.rowForm φ X y i) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ hc, hsum1]
          _ = 1 := mul_one 1
      exact inv_eq_of_mul_eq_one_right hmul
