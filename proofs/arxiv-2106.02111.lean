import OMAStatements.S_arxiv_2106_02111
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02111.main := by
  intro d α t hd hα hdα ht0 ht1
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv0
  unfold OMA.S_arxiv_2106_02111.jacobian at hv
  simp only at hv
  set c := 1 - 2 * (d : ℝ) * α with hc
  set H := 2 * (d : ℝ) - 1 + c * t with hH
  set a := 2 * (d : ℝ) * c ^ 2 * (1 - α * t) / (1 - α) with ha
  set b := α * (1 - c * t) with hb
  set β := α ^ 2 / (1 - α) * H with hβ
  set γ := α / (1 - α) * c * H with hγ
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c < 1 := by rw [hc]; nlinarith
  have hα1 : 0 < 1 - α := by nlinarith
  have hbβ : b - β = α * c * (1 - t) / (1 - α) := by
    rw [hb, hβ, hH]; field_simp; rw [hc]; ring
  have hbβpos : 0 < b - β := by rw [hbβ]; apply div_pos; apply mul_pos (mul_pos hα hc0); linarith; exact hα1
  have hDet : a * (b - β + 2 * d * β) - 2 * d * γ ^ 2 =
      α * c ^ 2 * (1 - t) * (c * (2 * d) + (1 - c) * (2 * d - 1)) / (1 - α) ^ 2 := by
    rw [ha, hb, hβ, hγ, hH]; field_simp; rw [hc]; ring
  have hDetpos : 0 < a * (b - β + 2 * d * β) - 2 * d * γ ^ 2 := by
    rw [hDet]
    apply div_pos _ (by positivity)
    apply mul_pos (mul_pos (mul_pos hα (by positivity)) (by linarith))
    nlinarith
  -- unpack the equations
  set v0 := v (Sum.inl ()) with hv0def
  set w : Fin (2 * d) → ℝ := fun j => v (Sum.inr j) with hw
  set S := ∑ j, w j with hS
  have e0 : a * v0 + γ * S = 0 := by
    have := congrFun hv (Sum.inl ())
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, Pi.zero_apply, PUnit.default_eq_unit] at this
    rw [hS, Finset.mul_sum]
    exact this
  have ei : ∀ i, γ * v0 + (b - β) * w i + β * S = 0 := by
    intro i
    have := congrFun hv (Sum.inr i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, Pi.zero_apply, PUnit.default_eq_unit] at this
    have hterm : ∀ j, (if i = j then b else β) * v (Sum.inr j) =
        (if i = j then (b - β) * w j else 0) + β * w j := by
      intro j; split_ifs <;> simp [hw] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_ite_eq,
      ← Finset.mul_sum] at this
    simpa [hS, add_assoc] using this
  have esum : 2 * d * γ * v0 + (b - β) * S + 2 * d * β * S = 0 := by
    have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => ei i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_const_zero] at this
    push_cast at this
    rw [hS]
    linarith
  have hD := hDetpos.ne'
  have hv0 : v0 = 0 := by
    have : (a * (b - β + 2 * d * β) - 2 * d * γ ^ 2) * v0 = 0 := by
      linear_combination (b - β + 2 * d * β) * e0 - γ * esum
    exact (mul_eq_zero.1 this).resolve_left hD
  have hS0 : S = 0 := by
    have : (a * (b - β + 2 * d * β) - 2 * d * γ ^ 2) * S = 0 := by
      linear_combination a * esum - 2 * d * γ * e0
    exact (mul_eq_zero.1 this).resolve_left hD
  funext k
  cases k with
  | inl u => cases u; exact hv0
  | inr i =>
    have := ei i
    rw [hv0, hS0] at this
    have h2 : (b - β) * w i = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left hbβpos.ne'
