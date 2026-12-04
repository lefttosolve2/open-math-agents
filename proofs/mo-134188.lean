import OMAStatements.S_mo_134188

namespace OMA.X_mo_134188

open Finset OMA.S_mo_134188

private theorem clear_denominators {n : ℕ} (φ : Mat n) (X y : Vec n)
    (hy : ∀ j, y j ≠ 0) (hr : ∀ i, rowForm φ X y i ≠ 0) :
    polynomialSystem φ X y ↔ ∀ j, (y j)⁻¹ = ∑ i, φ i j * X i / rowForm φ X y i := by
  classical
  let r := rowForm φ X y
  let P := ∏ i, r i
  have hP : P ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ hr i
  have h (j : Fin (n+1)) :
      (∑ i, φ i j * X i / r i) * P =
        ∑ i, φ i j * X i * ∏ h ∈ univ.erase i, r h := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    have he : (∏ h ∈ univ.erase i, r h) * r i = P :=
      prod_erase_mul _ _ (mem_univ i)
    rw [← he]
    field_simp [show r i ≠ 0 from hr i]
    <;> ring
  constructor
  · rintro ⟨_, _, hp⟩ j
    have he := hp j
    change y j * (∑ i, φ i j * X i * ∏ h ∈ univ.erase i, r h) = P at he
    rw [← h j, ← mul_assoc] at he
    have hmul : y j * (∑ i, φ i j * X i / r i) = 1 :=
      mul_right_cancel₀ hP (by simpa only [one_mul] using he)
    exact inv_eq_of_mul_eq_one_right hmul
  · intro hd
    refine ⟨hy, hr, fun j ↦ ?_⟩
    change y j * (∑ i, φ i j * X i * ∏ h ∈ univ.erase i, r h) = P
    rw [← h j, ← mul_assoc, ← hd j, mul_inv_cancel₀ (hy j), one_mul]

private theorem reshape {n : ℕ} (φ : Mat n) (X y : Vec n) (c : ℝ) (hc : c ≠ 0)
    {Φ : Vec n} (hΦ : ∀ i, Φ i = c * rowForm φ X y i)
    (hr : ∀ i, rowForm φ X y i ≠ 0) (j : Fin (n+1)) :
    c * (∑ i, φ i j * X i / Φ i) = ∑ i, φ i j * X i / rowForm φ X y i := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hΦ]
  field_simp [hc, hr i]

private theorem rows {n : ℕ} (φ : Mat n) (X Ω y : Vec n) (c : ℝ)
    (hcy : ∀ j, c * y j = (Ω j)⁻¹) (i : Fin (n+1)) :
    (∑ j, φ i j * X j / Ω j) = c * rowForm φ X y i := by
  unfold rowForm
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv, ← hcy j]
  ring

end OMA.X_mo_134188

open OMA.S_mo_134188 OMA.X_mo_134188

theorem OMA.solution : type_of% @OMA.S_mo_134188.main := by
  intro n φ X Φ Ω
  constructor
  · rintro ⟨hnz, hΦ, hΩ⟩
    let c := (Ω 0)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (hnz 0).2
    let y (j : Fin (n+1)) := (Ω j)⁻¹ / c
    have hy (j : Fin (n+1)) : y j ≠ 0 := div_ne_zero (inv_ne_zero (hnz j).2) hc
    have hcy (j : Fin (n+1)) : c * y j = (Ω j)⁻¹ := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ hc
    have hy0 : y 0 = 1 := div_self hc
    have ha (i : Fin (n+1)) : Φ i = c * rowForm φ X y i := (hΦ i).trans (rows φ X Ω y c hcy i)
    have hr (i : Fin (n+1)) : rowForm φ X y i ≠ 0 := by
      intro he
      exact (hnz i).1 (by rw [ha, he, mul_zero])
    have hinv (j : Fin (n+1)) : (y j)⁻¹ = c * Ω j := by simp [y, div_eq_mul_inv, mul_comm]
    refine ⟨y, c, hc, hy0, (clear_denominators φ X y hy hr).2 ?_, ha, ?_⟩
    · intro j
      rw [hinv, hΩ j]
      exact reshape φ X y c hc ha hr j
    · intro j
      rw [hcy, inv_inv]
  · rintro ⟨y, c, hc, _, ⟨hy, hr, hp⟩, hΦ, hΩ⟩
    have hcon := (clear_denominators φ X y hy hr).1 ⟨hy, hr, hp⟩
    have hcy (j : Fin (n+1)) : c * y j = (Ω j)⁻¹ := by rw [hΩ, inv_inv]
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i ↦ (hΦ i).trans (rows φ X Ω y c hcy i).symm, fun j ↦ ?_⟩
    · rw [hΦ]
      exact mul_ne_zero hc (hr i)
    · rw [hΩ]
      exact inv_ne_zero (mul_ne_zero hc (hy i))
    · apply mul_left_cancel₀ hc
      rw [reshape φ X y c hc hΦ hr j, ← hcon j, hΩ j]
      field_simp [hc, hy j]
