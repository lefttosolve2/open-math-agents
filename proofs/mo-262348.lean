import OMAStatements.S_mo_262348
import Mathlib

-- Credit: @Oceanswave

/-!
Every pseudo-reflection `s ∈ SL(2, ℂ)` has `det s = 1` and eigenvalue `1`, which forces
`tr s = 2` and hence `(s - 1)^2 = 0`. Thus `s^k = 1 + k • (s - 1)` for all `k : ℕ`, so `s` has
infinite order in characteristic `0` and cannot lie in any finite subgroup of `SL(2, ℂ)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  intro G hfin hne
  rintro ⟨S, hS, hcl⟩
  have hS_ne : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Subgroup.closure_empty] at hcl
    exact hne hcl.symm
  obtain ⟨s, hs⟩ := hS_ne
  have hsG : s ∈ G := hcl ▸ Subgroup.subset_closure hs
  obtain ⟨hs1, v, hv0, hfix⟩ := hS s hs
  have : Finite G := hfin
  set n : ℕ := orderOf (⟨s, hsG⟩ : G)
  have hn_pos : 0 < n := orderOf_pos (⟨s, hsG⟩ : G)
  have hsn : s ^ n = 1 := by
    have h1 : (⟨s, hsG⟩ : G) ^ n = 1 := pow_orderOf_eq_one (⟨s, hsG⟩ : G)
    simpa using congrArg Subtype.val h1
  set M : Matrix (Fin 2) (Fin 2) ℂ := (s : Matrix (Fin 2) (Fin 2) ℂ)
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact s.det_coe
  have hMn : M ^ n = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_pow, hsn, Matrix.SpecialLinearGroup.coe_one]
  have hfix0 : (M 0 0 - 1) * v 0 + M 0 1 * v 1 = 0 := by
    have h0 := congr_fun hfix 0
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] at h0
    linear_combination h0
  have hfix1 : M 1 0 * v 0 + (M 1 1 - 1) * v 1 = 0 := by
    have h1 := congr_fun hfix 1
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] at h1
    linear_combination h1
  have hdet1 : (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 = 0 := by
    have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv0
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hv with hv0' | hv1'
    · have hm : ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) * v 0 = 0 := by
        linear_combination (M 1 1 - 1) * hfix0 - M 0 1 * hfix1
      exact (mul_eq_zero.mp hm).resolve_right hv0'
    · have hm : ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) * v 1 = 0 := by
        linear_combination -M 1 0 * hfix0 + (M 0 0 - 1) * hfix1
      exact (mul_eq_zero.mp hm).resolve_right hv1'
  have htr : M 0 0 + M 1 1 = 2 := by
    linear_combination hdet - hdet1
  set N : Matrix (Fin 2) (Fin 2) ℂ := M - 1
  have hN2 : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · linear_combination M 0 0 * htr - hdet
    · linear_combination M 0 1 * htr
    · linear_combination M 1 0 * htr
    · linear_combination M 1 1 * htr - hdet
  have hpow : ∀ k : ℕ, M ^ k = 1 + (k : ℂ) • N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hM : M = 1 + N := by dsimp only [N]; abel
      rw [pow_succ, ih, hM, mul_add, mul_one, add_mul, one_mul,
        smul_mul_assoc, hN2, smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul, add_assoc]
  have hN0 : N = 0 := by
    ext i j
    have hij := congr_fun (congr_fun (hMn.symm.trans (hpow n)) i) j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
    have hmul : (n : ℂ) * N i j = 0 := add_left_cancel (by rw [add_zero]; exact hij.symm)
    exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne')
  apply hs1
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact sub_eq_zero.mp hN0
