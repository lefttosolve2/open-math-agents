import OMAStatements.S_mo_337658
import Mathlib

open Matrix OMA.S_mo_337658

private def cubic (x : Fin 3 → ℝ) : ℝ := x 0 * x 1 * x 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337658.main) := by
  classical
  intro h
  obtain ⟨m, w, L, hL⟩ := h 3 3 (fun _ => 1)
  have hc (x : Fin 3 → ℝ) : cubic x = ∑ j, w j * ((L *ᵥ x) j) ^ m := by
    have hs : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.powersetCard_self (Finset.univ : Finset (Fin 3))
    simpa [squareFreeForm, hs, cubic, Fin.prod_univ_succ, mul_assoc] using hL x
  have hm : m = 3 := by
    have he := hc ((2 : ℝ) • (1 : Fin 3 → ℝ))
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow] at he
    simp_rw [mul_left_comm (w _) ((2 : ℝ) ^ m)] at he
    rw [← Finset.mul_sum, ← hc 1] at he
    have ee : (2 : ℝ) ^ m = 2 ^ (3 : ℕ) := by norm_num [cubic] at he ⊢; linarith
    exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) ee
  subst m
  have hi : Function.Injective L.mulVecLin := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hz : L *ᵥ v = 0 := hv
    have ht (x : Fin 3 → ℝ) : cubic (x + v) = cubic x := by
      rw [hc, hc, mulVec_add, hz, add_zero]
    funext i
    fin_cases i
    · simpa [cubic] using ht ![0, 1 - v 1, 1 - v 2]
    · simpa [cubic] using ht ![1 - v 0, 0, 1 - v 2]
    · simpa [cubic] using ht ![1 - v 0, 1 - v 1, 0]
  have hsurj := LinearMap.injective_iff_surjective.mp hi
  let e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1
  have hw : ∀ j, w j = 0 := by
    intro j
    obtain ⟨y, hy⟩ := hsurj (e j)
    change L *ᵥ y = e j at hy
    have hslice (i : Fin 3) (t : ℝ) :
        cubic (e i + t • y) - cubic (e i) =
          w j * (((L *ᵥ e i) j + t) ^ 3 - ((L *ᵥ e i) j) ^ 3) := by
      rw [hc, hc, mulVec_add, mulVec_smul, hy, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · simp [e, Pi.single_eq_same, mul_sub]
      · intro l _ hl
        simp [e, hl]
      · simp
    by_contra hne
    have hrow (i : Fin 3) : (L *ᵥ e i) j = 0 := by
      have h₁ := hslice i 1
      have h₂ := hslice i (-1)
      have h₃ := hslice i 2
      have h₄ := hslice i (-2)
      have hh : w j * ((L *ᵥ e i) j) ^ 2 = 0 := by
        fin_cases i <;>
          simp [cubic, e] at h₁ h₂ h₃ h₄ <;>
          simp only [e, mulVec_single_one, col_apply] <;>
          first
          | change w j * (L j 0) ^ 2 = 0
          | change w j * (L j 1) ^ 2 = 0
          | change w j * (L j 2) ^ 2 = 0
        all_goals linear_combination (1 / 36 : ℝ) * (h₃ - h₄ - 8 * h₁ + 8 * h₂)
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (mul_eq_zero.mp hh |>.resolve_left hne)
    have hentries (i : Fin 3) : L j i = 0 := by
      simpa only [e, mulVec_single_one, col_apply] using hrow i
    have he := congrFun hy j
    simp [e, mulVec, dotProduct, hentries] at he
  have hn := hc 1
  simp [cubic, hw] at hn
