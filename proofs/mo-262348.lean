import OMAStatements.S_mo_262348
import Mathlib

lemma OMA.pr_pow (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det = 1) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hMv : M.mulVec v = v) (n : ℕ) : M ^ n = 1 + (n : ℂ) • (M - 1) := by
  have h1 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hdet
    exact hdet
  have e0 : M 0 0 * v 0 + M 0 1 * v 1 = v 0 := by
    have := congrFun hMv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have e1 : M 1 0 * v 0 + M 1 1 * v 1 = v 1 := by
    have := congrFun hMv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h3 : (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 = 0 := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        apply hv
        funext i
        fin_cases i
        · simpa using hv0
        · simpa using hv1
      rw [hv0] at e0 e1
      have hb : M 0 1 = 0 := by
        have h : M 0 1 * v 1 = 0 := by linear_combination e0
        rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h hv1
      have hd : M 1 1 = 1 := by
        have h : (M 1 1 - 1) * v 1 = 0 := by linear_combination e1
        rcases mul_eq_zero.mp h with h | h
        · linear_combination h
        · exact absurd h hv1
      rw [hb, hd]
      ring
    · apply mul_left_cancel₀ hv0
      linear_combination (M 1 1 - 1) * e0 - M 0 1 * e1
  have h2 : M 0 0 + M 1 1 = 2 := by linear_combination h1 - h3
  have hNN : (M - 1) * (M - 1) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination M 0 0 * h2 - h1
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination M 0 1 * h2
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination M 1 0 * h2
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination M 1 1 * h2 - h1
  have key : ∀ N : Matrix (Fin 2) (Fin 2) ℂ, N * N = 0 →
      ∀ k : ℕ, (1 + N) ^ k = 1 + (k : ℂ) • N := by
    intro N hN k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [mul_add, add_mul, smul_mul_assoc, hN, mul_one, one_mul, smul_zero, add_zero]
      push_cast
      rw [add_smul, one_smul]
      abel
  have h := key (M - 1) hNN n
  have hM : 1 + (M - 1) = M := by abel
  rwa [hM] at h

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  intro G hfin hne ⟨S, hS, hcl⟩
  apply hne
  have hSe : S = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨hs1, v, hv, hMv⟩ := hS s hs
    have hsG : s ∈ G := hcl ▸ Subgroup.subset_closure hs
    obtain ⟨n, hn, hpow⟩ :=
      isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨s, hsG⟩ : G))
    have hpow' : s ^ n = 1 := by
      have := congrArg Subtype.val hpow
      simpa using this
    have hpowM : (s : Matrix (Fin 2) (Fin 2) ℂ) ^ n = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_pow, hpow', Matrix.SpecialLinearGroup.coe_one]
    rw [OMA.pr_pow _ s.det_coe v hv hMv n] at hpowM
    have h0 : (n : ℂ) • ((s : Matrix (Fin 2) (Fin 2) ℂ) - 1) = 0 := by
      simpa using hpowM
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd (Nat.cast_eq_zero.mp h) hn.ne'
    · apply hs1
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_one]
      exact sub_eq_zero.mp h
  rw [← hcl, hSe, Subgroup.closure_empty]
