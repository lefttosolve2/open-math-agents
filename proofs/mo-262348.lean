import OMAStatements.S_mo_262348
import Mathlib

open OMA.S_mo_262348

namespace OMA.X_mo_262348

theorem key (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hgv : (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v) (k : ℕ) (hk : 0 < k) (hgk : g ^ k = 1) :
    g = 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) with hM
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  have e0 : M 0 0 * v 0 + M 0 1 * v 1 = v 0 := by
    have := congrFun hgv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have e1 : M 1 0 * v 0 + M 1 1 * v 1 = v 1 := by
    have := congrFun hgv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  -- the matrix M - 1 is singular, hence the trace is 2
  have hsing : (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 = 0 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv; ext i; fin_cases i <;> simp [h0, h1]
      have a : M 0 1 * v 1 = 0 := by rw [h0] at e0; linear_combination e0
      have b : (M 1 1 - 1) * v 1 = 0 := by rw [h0] at e1; linear_combination e1
      have a' : M 0 1 = 0 := (mul_eq_zero.mp a).resolve_right h1
      have b' : M 1 1 - 1 = 0 := (mul_eq_zero.mp b).resolve_right h1
      rw [a', b']; ring
    · have := congrArg (· * v 0) (show (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 =
        (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 from rfl)
      have h2 : ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) * v 0 = 0 := by
        linear_combination (M 1 1 - 1) * e0 - M 0 1 * e1
      exact (mul_eq_zero.mp h2).resolve_right h0
  have htr : M 0 0 + M 1 1 = 2 := by linear_combination hdet - hsing
  set N : Matrix (Fin 2) (Fin 2) ℂ := M - 1 with hN
  have hN2 : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · linear_combination -hsing + (M 0 0 - 1) * htr
    · linear_combination M 0 1 * htr
    · linear_combination M 1 0 * htr
    · linear_combination -hsing + (M 1 1 - 1) * htr
  have hMN : M = 1 + N := by rw [hN]; abel
  have hpow : ∀ j : ℕ, M ^ j = 1 + (j : ℂ) • N := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, hMN]
      have : (1 + (j : ℂ) • N) * (1 + N) = 1 + N + (j : ℂ) • N + (j : ℂ) • (N * N) := by
        rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, Matrix.smul_mul]
        abel
      rw [this, hN2, smul_zero, add_zero]
      push_cast
      rw [add_smul, one_smul]
      abel
  have hMk : M ^ k = 1 := by
    rw [hM, ← Matrix.SpecialLinearGroup.coe_pow, hgk]
    rfl
  rw [hpow k] at hMk
  have hkN : (k : ℂ) • N = 0 := by
    have := congrArg (fun X => X - 1) hMk
    simpa using this
  have hN0 : N = 0 := (smul_eq_zero.mp hkN).resolve_left (by exact_mod_cast hk.ne')
  apply Subtype.ext
  show M = 1
  rw [hMN, hN0, add_zero]

end OMA.X_mo_262348

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  rintro G hfin hne ⟨S, hS, hcl⟩
  have hSempty : S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro s hs
    have hsG : s ∈ G := hcl ▸ Subgroup.subset_closure hs
    have hfo : IsOfFinOrder (⟨s, hsG⟩ : G) := isOfFinOrder_of_finite _
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfo
    have hsk : s ^ k = 1 := by
      have := congrArg Subtype.val hpow
      simpa using this
    obtain ⟨hne1, v, hv, hsv⟩ := hS s hs
    exact hne1 (OMA.X_mo_262348.key s v hv hsv k hk hsk)
  rw [hSempty, Subgroup.closure_empty] at hcl
  exact hne hcl.symm
