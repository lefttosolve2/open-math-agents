import OMAStatements.S_arxiv_2106_02111

namespace OMA.P_arxiv_2106_02111

open OMA.S_arxiv_2106_02111 Matrix
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2106_02111.main := by
  intro d α t hd hα h2dα ht0 ht1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα_lt1 : α < 1 := by nlinarith
  have h1mα : 0 < 1 - α := by linarith
  have hc_pos : 0 < 1 - 2 * (d : ℝ) * α := by linarith
  have h1mt : 0 < 1 - t := by linarith
  let c : ℝ := 1 - 2 * (d : ℝ) * α
  let H : ℝ := 2 * (d : ℝ) - 1 + c * t
  let a : ℝ := 2 * (d : ℝ) * c ^ 2 * (1 - α * t) / (1 - α)
  let b : ℝ := α * (1 - c * t)
  let β : ℝ := α ^ 2 / (1 - α) * H
  let γ : ℝ := α / (1 - α) * c * H
  have hH_pos : 0 < H := by
    have hct : 0 ≤ c * t := mul_nonneg hc_pos.le ht0
    dsimp only [H]
    linarith
  have hbβ : b - β = α * c * (1 - t) / (1 - α) := by
    dsimp only [b, β, H, c]
    field_simp [h1mα.ne']
    ring
  have hbβ_pos : 0 < b - β := by
    rw [hbβ]
    positivity
  have hdet_eq : a * ((b - β) + 2 * (d : ℝ) * β) - 2 * (d : ℝ) * γ ^ 2 =
      2 * (d : ℝ) * α * c ^ 2 * (1 - t) * (c * (1 - α * t) + α * H) / (1 - α) ^ 2 := by
    dsimp only [a, b, β, γ, H, c]
    field_simp [h1mα.ne']
    ring
  have hdet_pos : 0 < a * ((b - β) + 2 * (d : ℝ) * β) - 2 * (d : ℝ) * γ ^ 2 := by
    rw [hdet_eq]
    have h1mαt : 0 < 1 - α * t := by nlinarith
    have hbr : 0 < c * (1 - α * t) + α * H := add_pos (mul_pos hc_pos h1mαt) (mul_pos hα hH_pos)
    positivity
  -- Show mulVecLin is injective -> hence jacobian is a unit!
  have hinj : Function.Injective (jacobian d α t).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let u : ℝ := v (Sum.inl ())
    let w : Fin (2 * d) → ℝ := fun i => v (Sum.inr i)
    let S : ℝ := ∑ i : Fin (2 * d), w i
    have htop : a * u + γ * S = 0 := by
      have h0 := congrFun hv (Sum.inl ())
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, jacobian, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply] at h0
      have h0' : a * u + ∑ i : Fin (2 * d), γ * w i = 0 := h0
      rw [← Finset.mul_sum] at h0'
      exact h0'
    have hbot : ∀ i : Fin (2 * d), γ * u + (b - β) * w i + β * S = 0 := by
      intro i
      have hi := congrFun hv (Sum.inr i)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, jacobian, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply] at hi
      have hsum : (∑ j : Fin (2 * d), (if i = j then b else β) * w j) =
          (b - β) * w i + β * S := by
        have hpt : ∀ j : Fin (2 * d), (if i = j then b else β) * w j =
            (if j = i then (b - β) * w i else 0) + β * w j := by
          intro j
          by_cases hji : j = i
          · subst hji; simp; ring
          · have hij : i ≠ j := Ne.symm hji
            simp [hij, hji]
        simp_rw [hpt, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        rfl
      have hi' : γ * u + ∑ j : Fin (2 * d), (if i = j then b else β) * w j = 0 := hi
      rw [hsum] at hi'
      linarith
    have hbot_sum : 2 * (d : ℝ) * γ * u + ((b - β) + 2 * (d : ℝ) * β) * S = 0 := by
      have hs : (∑ i : Fin (2 * d), (γ * u + (b - β) * w i + β * S)) = 0 :=
        Finset.sum_eq_zero fun i _ => hbot i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hs
      push_cast at hs
      have hs' : (2 * (d : ℝ)) * (γ * u) + (b - β) * S + (2 * (d : ℝ)) * (β * S) = 0 := hs
      linarith
    have hu : u = 0 := by
      have hmul : (a * ((b - β) + 2 * (d : ℝ) * β) - 2 * (d : ℝ) * γ ^ 2) * u = 0 := by
        linear_combination ((b - β) + 2 * (d : ℝ) * β) * htop - γ * hbot_sum
      exact (mul_eq_zero.mp hmul).resolve_left hdet_pos.ne'
    have hS : S = 0 := by
      have hmul : (a * ((b - β) + 2 * (d : ℝ) * β) - 2 * (d : ℝ) * γ ^ 2) * S = 0 := by
        linear_combination a * hbot_sum - (2 * (d : ℝ) * γ) * htop
      exact (mul_eq_zero.mp hmul).resolve_left hdet_pos.ne'
    have hw : ∀ i : Fin (2 * d), w i = 0 := by
      intro i
      have hi := hbot i
      rw [hu, hS, mul_zero, mul_zero, zero_add, add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left hbβ_pos.ne'
    funext x
    rcases x with ⟨⟩ | i
    · exact hu
    · exact hw i
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet_ne : (jacobian d α t).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hvm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hinj (by simpa [Matrix.mulVecLin_apply] using hvm))
  exact isUnit_iff_ne_zero.mpr hdet_ne

end OMA.P_arxiv_2106_02111

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02111.main :=
  OMA.P_arxiv_2106_02111.solution
