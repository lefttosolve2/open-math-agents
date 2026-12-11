import OMAStatements.S_mo_498169

open MvPolynomial OMA.S_mo_498169

namespace OMA.S_mo_498169_Proof

private noncomputable def F : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 4 + X 1 ^ 4 - X 2 ^ 4

private lemma F_homog : F.IsHomogeneous 4 := by
  unfold F
  exact (((isHomogeneous_X ℂ (0 : Fin 3)).pow 4).add
    ((isHomogeneous_X ℂ (1 : Fin 3)).pow 4)).sub
    ((isHomogeneous_X ℂ (2 : Fin 3)).pow 4)

private lemma F_smooth : IsSmoothPlaneCurve F := by
  intro v hv
  have hex : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  fin_cases i
  · change eval v (pderiv (0 : Fin 3) F) ≠ 0
    have hpd : pderiv (0 : Fin 3) F = 4 * X 0 ^ 3 := by simp [F, pderiv_X]
    rw [hpd]
    simp
    exact hi
  · change eval v (pderiv (1 : Fin 3) F) ≠ 0
    have hpd : pderiv (1 : Fin 3) F = 4 * X 1 ^ 3 := by simp [F, pderiv_X]
    rw [hpd]
    simp
    exact hi
  · change eval v (pderiv (2 : Fin 3) F) ≠ 0
    have hpd : pderiv (2 : Fin 3) F = -(4 * X 2 ^ 3) := by simp [F, pderiv_X]
    rw [hpd]
    simp
    exact hi

private lemma diag_no_fixed (a b : Fin 3 → ℂ)
    (h01 : a 0 * b 1 ≠ a 1 * b 0)
    (h02 : a 0 * b 2 ≠ a 2 * b 0)
    (h12 : a 1 * b 2 ≠ a 2 * b 1)
    (v : Fin 3 → ℂ) (hv : v ≠ 0) (hF : v 0 ^ 4 + v 1 ^ 4 - v 2 ^ 4 = 0)
    (c : ℂ)
    (h0 : a 0 * v 0 = c * (b 0 * v 0))
    (h1 : a 1 * v 1 = c * (b 1 * v 1))
    (h2 : a 2 * v 2 = c * (b 2 * v 2)) : False := by
  have hpair : ∀ {i j : Fin 3},
      a i * b j ≠ a j * b i →
      a i * v i = c * (b i * v i) →
      a j * v j = c * (b j * v j) →
      v i = 0 ∨ v j = 0 := by
    intro i j hij hi hj
    by_contra hboth
    push Not at hboth
    have hmul : (a i * b j - a j * b i) * (v i * v j) = 0 := by
      linear_combination b j * v j * hi - b i * v i * hj
    rcases mul_eq_zero.mp hmul with h | h
    · exact hij (sub_eq_zero.mp h)
    · exact mul_ne_zero hboth.1 hboth.2 h
  have h01' := hpair h01 h0 h1
  have h02' := hpair h02 h0 h2
  have h12' := hpair h12 h1 h2
  rcases h01' with hv0 | hv1
  · rcases h12' with hv1 | hv2
    · rw [hv0, hv1] at hF
      simp only [zero_pow (by norm_num : 4 ≠ 0), add_zero, zero_sub, neg_eq_zero,
        pow_eq_zero_iff (by norm_num : 4 ≠ 0)] at hF
      exact hv (funext fun i => by fin_cases i <;> assumption)
    · rw [hv0, hv2] at hF
      simp only [zero_pow (by norm_num : 4 ≠ 0), zero_add, sub_zero,
        pow_eq_zero_iff (by norm_num : 4 ≠ 0)] at hF
      exact hv (funext fun i => by fin_cases i <;> assumption)
  · rcases h02' with hv0 | hv2
    · rw [hv0, hv1] at hF
      simp only [zero_pow (by norm_num : 4 ≠ 0), add_zero, zero_sub, neg_eq_zero,
        pow_eq_zero_iff (by norm_num : 4 ≠ 0)] at hF
      exact hv (funext fun i => by fin_cases i <;> assumption)
    · rw [hv1, hv2] at hF
      simp only [zero_pow (by norm_num : 4 ≠ 0), add_zero, sub_zero,
        pow_eq_zero_iff (by norm_num : 4 ≠ 0)] at hF
      exact hv (funext fun i => by fin_cases i <;> assumption)

private def diagVec : Fin 3 → Fin 3 → ℂ
  | 0 => ![1, 1, 1]
  | 1 => ![1, Complex.I, -1]
  | 2 => ![1, -1, Complex.I]

private def σ : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun k => Matrix.diagonal (diagVec k)

private lemma hasDisjoint : HasDisjointGraphs F σ := by
  have hI4 : Complex.I ^ 4 = 1 := by
    have : Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    rw [this, Complex.I_sq]
    norm_num
  constructor
  · intro k
    constructor
    · rw [isUnit_iff_ne_zero]
      fin_cases k <;> simp [σ, diagVec, Matrix.det_diagonal, Fin.prod_univ_three, Complex.I_ne_zero]
    · intro v
      fin_cases k <;> simp [σ, diagVec, F, Matrix.mulVec_diagonal, mul_pow, hI4] <;> ring
  · intro k l hkl v hv hFv c heq
    have hF : v 0 ^ 4 + v 1 ^ 4 - v 2 ^ 4 = 0 := by simpa [F] using hFv
    have hc0 : diagVec k 0 * v 0 = c * (diagVec l 0 * v 0) := by
      simpa [σ, Matrix.mulVec_diagonal] using congrFun heq 0
    have hc1 : diagVec k 1 * v 1 = c * (diagVec l 1 * v 1) := by
      simpa [σ, Matrix.mulVec_diagonal] using congrFun heq 1
    have hc2 : diagVec k 2 * v 2 = c * (diagVec l 2 * v 2) := by
      simpa [σ, Matrix.mulVec_diagonal] using congrFun heq 2
    fin_cases k <;> fin_cases l
    · exact hkl rfl
    · exact diag_no_fixed _ _ (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        (by simp [diagVec]; norm_num)
        (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        v hv hF c hc0 hc1 hc2
    · exact diag_no_fixed _ _ (by simp [diagVec]; norm_num)
        (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        v hv hF c hc0 hc1 hc2
    · exact diag_no_fixed _ _ (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        (by simp [diagVec]; norm_num)
        (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        v hv hF c hc0 hc1 hc2
    · exact hkl rfl
    · exact diag_no_fixed _ _ (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        (by simp [diagVec]; intro h; have := congrArg Complex.re h; norm_num at this)
        v hv hF c hc0 hc1 hc2
    · exact diag_no_fixed _ _ (by simp [diagVec]; norm_num)
        (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        v hv hF c hc0 hc1 hc2
    · exact diag_no_fixed _ _ (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        (by simp [diagVec]; intro h; have := congrArg Complex.im h; norm_num at this)
        (by simp [diagVec]; intro h; have := congrArg Complex.re h; norm_num at this)
        v hv hF c hc0 hc1 hc2
    · exact hkl rfl

end OMA.S_mo_498169_Proof

theorem OMA.solution : type_of% @OMA.S_mo_498169.main := by
  refine ⟨4, OMA.S_mo_498169_Proof.F, by norm_num, OMA.S_mo_498169_Proof.F_homog,
    OMA.S_mo_498169_Proof.F_smooth, ?_, 3, OMA.S_mo_498169_Proof.σ, by norm_num,
    OMA.S_mo_498169_Proof.hasDisjoint⟩
  refine ⟨![1, 0, 1], ?_, by simp [OMA.S_mo_498169_Proof.F]⟩
  intro h
  have h0 := congrFun h 0
  simp at h0
