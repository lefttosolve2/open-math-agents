import OMAStatements.S_mo_125096
import Mathlib

namespace OMA.P125096

noncomputable def L {d : ℕ} (i0 i1 : Fin d) (h : i1 ≠ i0) : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun x := fun j => if j = i0 then x j + x i1 / 2 else x j
  invFun x := fun j => if j = i0 then x j - x i1 / 2 else x j
  map_add' x y := by
    funext j; by_cases hj : j = i0 <;> simp [hj]; ring
  map_smul' c x := by
    funext j; by_cases hj : j = i0 <;> simp [hj]; ring
  left_inv x := by
    funext j; by_cases hj : j = i0 <;> simp [hj, h]
  right_inv x := by
    funext j; by_cases hj : j = i0 <;> simp [hj, h]

lemma L_symm_apply {d : ℕ} (i0 i1 : Fin d) (h : i1 ≠ i0) (x : Fin d → ℝ) (j : Fin d) :
    (L i0 i1 h).symm x j = if j = i0 then x j - x i1 / 2 else x j := rfl

lemma L_apply {d : ℕ} (i0 i1 : Fin d) (h : i1 ≠ i0) (x : Fin d → ℝ) (j : Fin d) :
    (L i0 i1 h) x j = if j = i0 then x j + x i1 / 2 else x j := rfl

end OMA.P125096

theorem OMA.solution : type_of% @OMA.S_mo_125096.main := by
  intro d hd
  constructor
  · intro h2
    set i0 : Fin d := ⟨0, by omega⟩
    set i1 : Fin d := ⟨1, by omega⟩
    have h10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
    refine ⟨(Pi.basisFun ℝ (Fin d)).map (OMA.P125096.L i0 i1 h10), (d : ℝ) - 1 / 2,
      by linarith, ?_, ?_⟩
    · intro i j
      simp only [Module.Basis.map_apply, Pi.basisFun_apply, OMA.P125096.L_apply]
      by_cases hj : j = i0
      · subst hj
        by_cases hi : i = i0
        · subst hi; simp [Pi.single_apply, h10]
        · by_cases hi1 : i = i1
          · subst hi1; simp [Pi.single_apply, hi]; norm_num
          · simp [Pi.single_apply, hi, hi1, Ne.symm hi, Ne.symm hi1]
      · simp only [hj, if_false, Pi.single_apply]
        split_ifs <;> norm_num
    · intro v hv
      simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr,
        Finsupp.coe_equivFunOnFinite_symm]
      have key : ∀ x, |(OMA.P125096.L i0 i1 h10).symm v x| + (if x = i0 then v i1 / 2 else 0)
          - (if x = i1 then v i1 / 2 else 0) ≤ 1 - (if x = i1 then 1 / 2 else 0) := by
        intro x
        rw [OMA.P125096.L_symm_apply]
        obtain ⟨a0, a1⟩ := hv i1
        by_cases hx : x = i0
        · subst hx
          obtain ⟨b0, b1⟩ := hv i0
          simp only [if_true, Ne.symm h10, if_false]
          have : |v i0 - v i1 / 2| ≤ 1 - v i1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        · by_cases hx1 : x = i1
          · subst hx1
            simp only [hx, if_false, if_true, abs_of_nonneg a0]
            linarith
          · obtain ⟨b0, b1⟩ := hv x
            simp only [hx, hx1, if_false, abs_of_nonneg b0, sub_zero, add_zero]
            linarith
      calc ∑ x, |(OMA.P125096.L i0 i1 h10).symm v x|
          = ∑ x, (|(OMA.P125096.L i0 i1 h10).symm v x| + (if x = i0 then v i1 / 2 else 0)
            - (if x = i1 then v i1 / 2 else 0)) := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ ≤ ∑ x : Fin d, (1 - (if x = i1 then (1 / 2 : ℝ) else 0)) := Finset.sum_le_sum fun x _ => key x
        _ = (d : ℝ) - 1 / 2 := by simp [Finset.sum_sub_distrib]
  · rintro ⟨b, w, hw, hb, hv⟩
    by_contra hne
    obtain rfl : d = 1 := by omega
    have hs := congrFun (b.sum_repr (fun _ => (1 : ℝ))) 0
    have h1 := hv (fun _ => 1) (fun _ => by norm_num)
    simp only [Fin.sum_univ_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs h1
    obtain ⟨c0, c1⟩ := hb 0 0
    have := le_abs_self (b.repr (fun _ => (1 : ℝ)) 0)
    push_cast at hw
    set r := b.repr (fun _ => (1 : ℝ)) 0
    rcases le_or_gt 0 r with hr | hr
    · nlinarith [mul_le_mul_of_nonneg_left c1 hr]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hr.le c0]
