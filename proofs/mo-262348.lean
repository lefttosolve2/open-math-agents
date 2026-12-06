import OMAStatements.S_mo_262348
import Mathlib

namespace P14J6M262348

theorem unip_pow (A N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N * N = 0) (hA : A = 1 + N) :
    ∀ n : ℕ, A ^ n = 1 + (n : ℂ) • N := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, hA]
    have : (1 + (k : ℂ) • N) * (1 + N) = 1 + ((k : ℂ) + 1) • N := by
      rw [mul_add, add_mul, add_mul, mul_one, one_mul, mul_one, Matrix.smul_mul, hN, smul_zero,
        add_zero, add_smul, one_smul]
      abel
    rw [this]
    push_cast
    rfl

theorem fixed_finite_order (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hfix : (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v) (n : ℕ) (hn : 0 < n) (hpow : g ^ n = 1) :
    g = 1 := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) with hAdef
  have hdet : A.det = 1 := g.2
  rw [Matrix.det_fin_two] at hdet
  have h0 := congrFun hfix 0
  have h1 := congrFun hfix 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hdetN : (A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0 = 0 := by
    by_contra hne
    apply hv
    have e0 : (A 0 0 - 1) * v 0 + A 0 1 * v 1 = 0 := by linear_combination h0
    have e1 : A 1 0 * v 0 + (A 1 1 - 1) * v 1 = 0 := by linear_combination h1
    have hv0 : v 0 = 0 := by
      have : ((A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0) * v 0 = 0 := by
        linear_combination (A 1 1 - 1) * e0 - A 0 1 * e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hne
      · exact h
    have hv1 : v 1 = 0 := by
      have : ((A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0) * v 1 = 0 := by
        linear_combination (A 0 0 - 1) * e1 - A 1 0 * e0
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hne
      · exact h
    funext i; fin_cases i <;> simp [hv0, hv1]
  have htr : A 0 0 + A 1 1 - 2 = 0 := by linear_combination -hdetN + hdet
  have hN : (A - 1) * (A - 1) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      linear_combination A 0 0 * htr - hdet
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      linear_combination A 0 1 * htr
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      linear_combination A 1 0 * htr
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      linear_combination A 1 1 * htr - hdet
  have hpowA : A ^ n = 1 := by
    have := congrArg (fun h : Matrix.SpecialLinearGroup (Fin 2) ℂ => (h : Matrix (Fin 2) (Fin 2) ℂ)) hpow
    simpa [Matrix.SpecialLinearGroup.coe_pow] using this
  have hform := unip_pow A (A - 1) hN (by abel) n
  rw [hpowA] at hform
  have hz : (n : ℂ) • (A - 1) = 0 := by
    have := congrArg (fun M => M - 1) hform
    simpa using this.symm
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hA1 : A - 1 = 0 := by
    rcases smul_eq_zero.1 hz with h | h
    · exact absurd h hn'
    · exact h
  apply Subtype.ext
  simpa [hAdef, sub_eq_zero] using hA1

end P14J6M262348

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  intro G hfin hne hex
  obtain ⟨S, hS, hcl⟩ := hex
  apply hne
  have hSe : S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro s hs
    have hsG : s ∈ G := hcl ▸ Subgroup.subset_closure hs
    obtain ⟨hne1, v, hv, hfix⟩ := hS s hs
    let x : G := ⟨s, hsG⟩
    have hfo : IsOfFinOrder x := isOfFinOrder_of_finite x
    have hpos := hfo.orderOf_pos
    have hp : x ^ orderOf x = 1 := pow_orderOf_eq_one x
    have hp' : s ^ orderOf x = 1 := by
      have := congrArg Subtype.val hp
      simpa [x] using this
    exact hne1 (P14J6M262348.fixed_finite_order s v hv hfix _ hpos hp')
  rw [← hcl, hSe, Subgroup.closure_empty]
