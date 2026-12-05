import OMAStatements.S_mo_212657
import Mathlib

open Matrix OMA.S_mo_212657

namespace OMAaux212657

/-- The shifted Laplacian `L + J / n`. -/
noncomputable def M {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ :=
  lap S + (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2

lemma M_mulVec_inl {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ)
    (i : Fin n1) :
    (M S *ᵥ x) (Sum.inl i) = ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) +
      (1 / (n1 + n2 : ℝ)) * (∑ i, x (Sum.inl i) + ∑ j, x (Sum.inr j)) := by
  have e : ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j))
      = (∑ j, S i j) * x (Sum.inl i) - ∑ j, S i j * x (Sum.inr j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [e]
  simp [M, lap, OMA.S_mo_212657.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.diagonal_apply, add_mul, Finset.sum_add_distrib]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  ring

lemma M_mulVec_inr {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ)
    (j : Fin n2) :
    (M S *ᵥ x) (Sum.inr j) = ∑ i, S i j * (x (Sum.inr j) - x (Sum.inl i)) +
      (1 / (n1 + n2 : ℝ)) * (∑ i, x (Sum.inl i) + ∑ j, x (Sum.inr j)) := by
  have e : ∑ i, S i j * (x (Sum.inr j) - x (Sum.inl i))
      = (∑ i, S i j) * x (Sum.inr j) - ∑ i, S i j * x (Sum.inl i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [e]
  simp [M, lap, OMA.S_mo_212657.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.diagonal_apply, add_mul, Finset.sum_add_distrib]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  ring

lemma quad_zero {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j)
    (a : Fin n1 → ℝ) (b : Fin n2 → ℝ) (c σ : ℝ) (hc : 0 < c)
    (hσ : σ = ∑ i, a i + ∑ j, b j)
    (h1 : ∀ i, ∑ j, S i j * (a i - b j) + c * σ = 0)
    (h2 : ∀ j, ∑ i, S i j * (b j - a i) + c * σ = 0) :
    (∀ i j, a i = b j) ∧ σ = 0 := by
  have E1 : ∑ i, a i * (∑ j, S i j * (a i - b j) + c * σ) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h1 i, mul_zero]
  have E2 : ∑ j, b j * (∑ i, S i j * (b j - a i) + c * σ) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [h2 j, mul_zero]
  have e1 : ∑ i, a i * (∑ j, S i j * (a i - b j) + c * σ)
      = ∑ i, ∑ j, S i j * a i * (a i - b j) + (∑ i, a i) * (c * σ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, b j * (∑ i, S i j * (b j - a i) + c * σ)
      = ∑ i, ∑ j, S i j * b j * (b j - a i) + (∑ j, b j) * (c * σ) := by
    rw [Finset.sum_comm (f := fun i j => S i j * b j * (b j - a i)), Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, ∑ j, S i j * (a i - b j) ^ 2
      = ∑ i, ∑ j, S i j * a i * (a i - b j) + ∑ i, ∑ j, S i j * b j * (b j - a i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have key : ∑ i, ∑ j, S i j * (a i - b j) ^ 2 + c * σ ^ 2 = 0 := by
    rw [e1] at E1
    rw [e2] at E2
    rw [e3]
    have : c * σ ^ 2 = (∑ i, a i) * (c * σ) + (∑ j, b j) * (c * σ) := by rw [hσ]; ring
    linarith
  have hQ : 0 ≤ ∑ i, ∑ j, S i j * (a i - b j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hS i j).le (sq_nonneg _)
  have hσ2 : 0 ≤ c * σ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hQ0 : ∑ i, ∑ j, S i j * (a i - b j) ^ 2 = 0 := by linarith
  have hσ0 : c * σ ^ 2 = 0 := by linarith
  refine ⟨fun i j => ?_, ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hS i j).le (sq_nonneg _))).1 hQ0 i (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hS i j).le (sq_nonneg _))).1 hi j (Finset.mem_univ _)
    rcases mul_eq_zero.1 hij with h | h
    · exact absurd h (hS i j).ne'
    · exact sub_eq_zero.1 ((pow_eq_zero_iff (two_ne_zero)).1 h)
  · rcases mul_eq_zero.1 hσ0 with h | h
    · exact absurd h hc.ne'
    · exact (pow_eq_zero_iff (two_ne_zero)).1 h

lemma M_isUnit {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j)
    (i0 : Fin n1) (j0 : Fin n2) : IsUnit (M S).det := by
  have hn1 : 0 < n1 := i0.pos
  have hc : (0 : ℝ) < 1 / (n1 + n2 : ℝ) := by positivity
  refine isUnit_iff_ne_zero.2 fun hdet => ?_
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨hab, hσ⟩ := quad_zero S hS (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j))
    (1 / (n1 + n2 : ℝ)) _ hc rfl
    (fun i => by rw [← M_mulVec_inl, hx]; rfl) (fun j => by rw [← M_mulVec_inr, hx]; rfl)
  have ha : ∀ i, x (Sum.inl i) = x (Sum.inr j0) := fun i => hab i j0
  have hb : ∀ j, x (Sum.inr j) = x (Sum.inr j0) := fun j => (hab i0 j).symm.trans (hab i0 j0)
  simp only [ha, hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hσ
  have ht : x (Sum.inr j0) = 0 := by
    have h3 : ((n1 : ℝ) + n2) * x (Sum.inr j0) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · have : (0 : ℝ) < (n1 : ℝ) + n2 := by positivity
      linarith
    · exact h
  apply hx0
  funext u
  rcases u with i | j
  · rw [ha i, ht]; rfl
  · rw [hb j, ht]; rfl

lemma M_inv_row {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (hM : IsUnit (M S).det)
    (i0 : Fin n1) (u : Fin n1 ⊕ Fin n2) : ∑ v, (M S)⁻¹ u v = 1 := by
  have hn1 : 0 < n1 := i0.pos
  have hne : ((n1 : ℝ) + n2) ≠ 0 := by positivity
  have h1 : M S *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext w
    rcases w with i | j
    · rw [M_mulVec_inl]; simp; field_simp
    · rw [M_mulVec_inr]; simp; field_simp
  have h2 : (M S)⁻¹ *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    conv_lhs => rw [← h1]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  have h3 := congrFun h2 u
  simpa [Matrix.mulVec, dotProduct] using h3

end OMAaux212657

open OMAaux212657
theorem OMA.solution : type_of% @OMA.S_mo_212657.main := by
  intro n1 n2 S S' hS hS' h
  rcases Nat.eq_zero_or_pos n1 with rfl | h1
  · ext i j; exact i.elim0
  rcases Nat.eq_zero_or_pos n2 with rfl | h2
  · ext i j; exact j.elim0
  have i0 : Fin n1 := ⟨0, h1⟩
  have j0 : Fin n2 := ⟨0, h2⟩
  have hM := M_isUnit S hS i0 j0
  have hM' := M_isUnit S' hS' i0 j0
  have hA := M_inv_row S hM i0
  have hB := M_inv_row S' hM' i0
  have hE : ∀ u v, (M S)⁻¹ u u + (M S)⁻¹ v v - 2 * (M S)⁻¹ u v
      = (M S')⁻¹ u u + (M S')⁻¹ v v - 2 * (M S')⁻¹ u v := by
    intro u v
    have huv := h u v
    have hL : ∀ T : Matrix (Fin n1) (Fin n2) ℝ,
        Ldag T = (M T)⁻¹ - (1 / (n1 + n2 : ℝ)) • OMA.S_mo_212657.J n1 n2 := fun _ => rfl
    simp only [resist, hL, Matrix.sub_apply] at huv
    linarith
  have hN : (0 : ℝ) < (Fintype.card (Fin n1 ⊕ Fin n2) : ℝ) := by
    have : Nonempty (Fin n1 ⊕ Fin n2) := ⟨Sum.inl i0⟩
    exact_mod_cast Fintype.card_pos
  have hsum : ∀ u, (Fintype.card (Fin n1 ⊕ Fin n2) : ℝ) * (M S)⁻¹ u u + ∑ v, (M S)⁻¹ v v
      = (Fintype.card (Fin n1 ⊕ Fin n2) : ℝ) * (M S')⁻¹ u u + ∑ v, (M S')⁻¹ v v := by
    intro u
    have := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => hE u v)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.mul_sum, hA, hB, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have htr : ∑ v, (M S)⁻¹ v v = ∑ v, (M S')⁻¹ v v := by
    have := Finset.sum_congr rfl (fun u (_ : u ∈ Finset.univ) => hsum u)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    nlinarith
  have hdiag : ∀ u, (M S)⁻¹ u u = (M S')⁻¹ u u := by
    intro u
    have := hsum u
    rw [htr] at this
    exact mul_left_cancel₀ hN.ne' (add_right_cancel this)
  have hinv : (M S)⁻¹ = (M S')⁻¹ := by
    ext u v
    have := hE u v
    rw [hdiag u, hdiag v] at this
    linarith
  have hMM : M S = M S' := by
    rw [← Matrix.nonsing_inv_nonsing_inv _ hM, hinv, Matrix.nonsing_inv_nonsing_inv _ hM']
  have hlap : lap S = lap S' := add_right_cancel hMM
  ext i j
  have := congrFun (congrFun hlap (Sum.inl i)) (Sum.inr j)
  simpa [lap] using this
