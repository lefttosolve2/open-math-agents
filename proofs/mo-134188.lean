import OMAStatements.S_mo_134188

open OMA.S_mo_134188

private theorem denom_iff {n : ℕ} (φ : Mat n) (X y : Vec n)
    (hy : ∀ j, y j ≠ 0) (hrow : ∀ i, rowForm φ X y i ≠ 0) (j : Fin (n + 1)) :
    y j * (∑ i, φ i j * X i * ∏ h ∈ Finset.univ.erase i, rowForm φ X y h) =
      (∏ i, rowForm φ X y i) ↔
    (y j)⁻¹ = ∑ i, φ i j * X i / rowForm φ X y i := by
  let P := ∏ i, rowForm φ X y i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hrow i
  have hterm (i : Fin (n + 1)) : φ i j * X i *
      (∏ h ∈ Finset.univ.erase i, rowForm φ X y h) =
      (φ i j * X i / rowForm φ X y i) * P := by
    have hPi : (∏ h ∈ Finset.univ.erase i, rowForm φ X y h) *
        rowForm φ X y i = P := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    rw [← hPi]
    field_simp [hrow i]
  simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc]
  change (_ * P = P) ↔ _
  nth_rw 2 [← one_mul P]
  rw [mul_left_inj' hP, mul_eq_one_iff_inv_eq₀ (hy j)]

private theorem row_scale {n : ℕ} (φ : Mat n) (X y : Vec n) (c : ℝ) (i : Fin (n + 1)) :
    rowForm φ X (fun j => c * y j) i = c * rowForm φ X y i := by
  unfold rowForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem col_scale {n : ℕ} (φ : Mat n) (X y : Vec n) (c : ℝ) (j : Fin (n + 1)) :
    (∑ i, φ i j * X i / (c * rowForm φ X y i)) =
      c⁻¹ * ∑ i, φ i j * X i / rowForm φ X y i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_134188.main := by
  intro n φ X Φ Ω
  constructor
  · rintro ⟨hnz, hΦ, hΩ⟩
    let c := (Ω 0)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (hnz 0).2
    let y (j : Fin (n + 1)) := (Ω j)⁻¹ / c
    have hy j : y j ≠ 0 := div_ne_zero (inv_ne_zero (hnz j).2) hc
    have hcy j : c * y j = (Ω j)⁻¹ := mul_div_cancel₀ _ hc
    have hy0 : y 0 = 1 := div_self hc
    have hf i : Φ i = c * rowForm φ X y i := by
      rw [← row_scale, hΦ]
      simp only [rowForm, hcy, div_eq_mul_inv]
    have hrow i : rowForm φ X y i ≠ 0 := by
      intro h
      exact (hnz i).1 (by simp [hf i, h])
    have hrec j : Ω j = (c * y j)⁻¹ := by rw [hcy, inv_inv]
    refine ⟨y, c, hc, hy0, ⟨hy, hrow, fun j => ?_⟩, hf, hrec⟩
    apply (denom_iff φ X y hy hrow j).mpr
    have h := hΩ j
    simp_rw [hrec j, hf] at h
    rw [col_scale, mul_inv_rev, mul_comm (y j)⁻¹] at h
    exact mul_left_cancel₀ (inv_ne_zero hc) h
  · rintro ⟨y, c, hc, _, ⟨hy, hrow, hpoly⟩, hf, hrec⟩
    refine ⟨fun i => ⟨by rw [hf]; exact mul_ne_zero hc (hrow i),
      by rw [hrec]; exact inv_ne_zero (mul_ne_zero hc (hy i))⟩, ?_, ?_⟩
    · intro i
      rw [hf, ← row_scale]
      simp only [rowForm, hrec, div_eq_mul_inv, inv_inv]
    · intro j
      have he := (denom_iff φ X y hy hrow j).mp (hpoly j)
      simp_rw [hf, hrec j]
      rw [col_scale, mul_inv_rev, mul_comm (y j)⁻¹, he]
