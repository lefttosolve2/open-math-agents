import OMAStatements.S_mo_262348
import Mathlib
open OMA.S_mo_262348
namespace OMAAux_S_mo_262348

theorem main_aux :
    ∀ G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ), Finite G → G ≠ ⊥ →
      ¬ ∃ S : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ),
        (∀ s ∈ S, IsPseudoReflection s) ∧ Subgroup.closure S = G  := by
  rintro G hG hne ⟨S, hS, hcl⟩
  have hSe : S = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro g hg
    obtain ⟨hg1, v, hv0, hv⟩ := hS g hg
    have hgG : g ∈ G := hcl ▸ Subgroup.subset_closure hg
    haveI := hG
    have hfin : IsOfFinOrder (⟨g, hgG⟩ : G) := isOfFinOrder_of_finite _
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hgn : g ^ n = 1 := by
      have := congrArg (fun x : G => (x : Matrix.SpecialLinearGroup (Fin 2) ℂ)) hpow
      simpa using this
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M = (g : Matrix (Fin 2) (Fin 2) ℂ) := ⟨_, rfl⟩
    have hMn : M ^ n = 1 := by
      rw [hM, ← Matrix.SpecialLinearGroup.coe_pow, hgn, Matrix.SpecialLinearGroup.coe_one]
    have hdet : M.det = 1 := hM ▸ g.2
    rw [← hM] at hv
    have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hdet
    have hCH : M * M = (M 0 0 + M 1 1) • M - 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (-1 : ℂ) * hdet2
      · ring
      · ring
      · linear_combination (-1 : ℂ) * hdet2
    have htr : M 0 0 + M 1 1 = 2 := by
      have h1 : (M * M).mulVec v = v := by rw [← Matrix.mulVec_mulVec, hv, hv]
      rw [hCH, Matrix.sub_mulVec, Matrix.smul_mulVec, hv, Matrix.one_mulVec] at h1
      have h2 : (M 0 0 + M 1 1 - 2) • v = 0 := by
        rw [sub_smul, two_smul]
        have := h1
        rw [sub_eq_iff_eq_add] at this
        rw [this]; abel
      rcases smul_eq_zero.mp h2 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hv0
    obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℂ, N = M - 1 := ⟨_, rfl⟩
    have hN2 : N * N = 0 := by
      rw [hN, sub_mul, mul_sub, mul_sub, hCH, htr, mul_one, one_mul, mul_one, two_smul]
      abel
    have hMN : M = 1 + N := by rw [hN]; abel
    have hpowN : ∀ k : ℕ, (1 + N) ^ k = 1 + (k : ℂ) • N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hN2, smul_zero, add_zero,
          Nat.cast_add_one, add_smul, one_smul]
        abel
    rw [hMN, hpowN] at hMn
    have h3 : (n : ℂ) • N = 0 := by
      have := add_left_cancel (hMn.trans (add_zero 1).symm)
      exact this
    have h4 : N = 0 := (smul_eq_zero.mp h3).resolve_left (by exact_mod_cast hn.ne')
    apply hg1
    apply Subtype.ext
    show (g : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [← hM, hMN, h4, add_zero]
  rw [hSe, Subgroup.closure_empty] at hcl
  exact hne hcl.symm
end OMAAux_S_mo_262348

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by exact @OMAAux_S_mo_262348.main_aux
