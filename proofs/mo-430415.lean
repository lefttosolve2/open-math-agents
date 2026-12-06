import OMAStatements.S_mo_430415

/-!
# Disproof for MathOverflow 430415

Disproves `OMA.S_mo_430415.main`: a normalized `C^∞` generating functional cannot realize
arbitrary non-symmetric sequences of Dirac product kernels.

At order `n = 2`, choose two distinct points `p₀ = 0` and `p₁ = e₀` in `ℝ⁴` and put
`a 2 0 = p₀`, `a 2 1 = p₁`, with `C^∞_c` bump functions `b₀, b₁` supported in `ball pᵢ (1 / 2)`
satisfying `bᵢ pᵢ = 1` and `bᵢ pⱼ = 0` for `i ≠ j`. Since `normalizedCylinder Z ![b₀, b₁]` is
`C^∞` at `0`, its second Fréchet derivative `iteratedFDeriv ℝ 2` at `0` is symmetric by Schwarz's
theorem (`ContDiffAt.isSymmSndFDerivAt`). Evaluating at `(e₀, e₁)` yields `1` whereas
evaluating at `(e₁, e₀)` yields `0`, a contradiction.
-/

namespace OMA.P_mo_430415

open OMA.S_mo_430415
open scoped ContDiff

private noncomputable def p0 : Space := 0

private noncomputable def p1 : Space :=
  WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then (1 : ℝ) else 0)

private lemma dist_p0_p1 : (1 / 2 : ℝ) ≤ dist p0 p1 := by
  have hp0 : p0 = 0 := rfl
  rw [dist_comm, dist_eq_norm, hp0, sub_zero]
  have h0 : ‖p1 0‖ ≤ ‖p1‖ := PiLp.norm_apply_le p1 0
  have hval : p1 0 = 1 := by simp [p1, PiLp.toLp_apply]
  rw [hval, norm_one] at h0
  linarith

private lemma dist_p1_p0 : (1 / 2 : ℝ) ≤ dist p1 p0 := by
  simpa [dist_comm] using dist_p0_p1

private noncomputable def b0 : ContDiffBump p0 :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def b1 : ContDiffBump p1 :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def fPair : Fin 2 → Space → ℝ :=
  ![fun x => b0 x, fun x => b1 x]

private lemma fPair_test : ∀ j : Fin 2, Test (fPair j) := by
  intro j
  fin_cases j
  · exact ⟨b0.contDiff, b0.hasCompactSupport⟩
  · exact ⟨b1.contDiff, b1.hasCompactSupport⟩

private lemma b0_p0 : b0 p0 = 1 :=
  b0.one_of_mem_closedBall (Metric.mem_closedBall_self b0.rIn_pos.le)

private lemma b1_p1 : b1 p1 = 1 :=
  b1.one_of_mem_closedBall (Metric.mem_closedBall_self b1.rIn_pos.le)

private lemma b0_p1 : b0 p1 = 0 :=
  b0.zero_of_le_dist (by simpa [b0] using dist_p1_p0)

private lemma b1_p0 : b1 p0 = 0 :=
  b1.zero_of_le_dist (by simpa [b1] using dist_p0_p1)

private noncomputable def aSeq : (n : ℕ) → Fin n → Space :=
  fun _ i => if i.val = 0 then p0 else p1

end OMA.P_mo_430415

/-- Disproves `OMA.S_mo_430415.main` by Schwarz symmetry of the second Fréchet derivative on a
2-function bump cylinder evaluated at two distinct points `p₀ ≠ p₁`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro h
  obtain ⟨Z, _, hZ⟩ := h OMA.P_mo_430415.aSeq
  obtain ⟨hCont, hDeriv⟩ := hZ 2 OMA.P_mo_430415.fPair OMA.P_mo_430415.fPair_test
  have hSymm :
      IsSymmSndFDerivAt ℝ (OMA.S_mo_430415.normalizedCylinder Z OMA.P_mo_430415.fPair) 0 := by
    apply hCont.isSymmSndFDerivAt
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  have hSymmEq :
      iteratedFDeriv ℝ 2 (OMA.S_mo_430415.normalizedCylinder Z OMA.P_mo_430415.fPair) 0 ![e0, e1] =
        iteratedFDeriv ℝ 2 (OMA.S_mo_430415.normalizedCylinder Z OMA.P_mo_430415.fPair) 0
          ![e1, e0] :=
    hSymm.iteratedFDeriv_cons
  have h01 := hDeriv 2 ![e0, e1]
  have h10 := hDeriv 2 ![e1, e0]
  have hrhs01 :
      (∏ i : Fin 2,
          ((∑ j : Fin 2, (![e0, e1] : Fin 2 → Fin 2 → ℝ) i j *
            OMA.P_mo_430415.fPair j (OMA.P_mo_430415.aSeq 2 i) : ℝ) : ℂ)) = 1 := by
    simp [Fin.prod_univ_two, Fin.sum_univ_two, e0, e1, OMA.P_mo_430415.aSeq,
      OMA.P_mo_430415.fPair, OMA.P_mo_430415.b0_p0, OMA.P_mo_430415.b1_p1,
      OMA.P_mo_430415.b0_p1, OMA.P_mo_430415.b1_p0]
  have hrhs10 :
      (∏ i : Fin 2,
          ((∑ j : Fin 2, (![e1, e0] : Fin 2 → Fin 2 → ℝ) i j *
            OMA.P_mo_430415.fPair j (OMA.P_mo_430415.aSeq 2 i) : ℝ) : ℂ)) = 0 := by
    simp [Fin.prod_univ_two, Fin.sum_univ_two, e0, e1, OMA.P_mo_430415.aSeq,
      OMA.P_mo_430415.fPair, OMA.P_mo_430415.b0_p0, OMA.P_mo_430415.b1_p1,
      OMA.P_mo_430415.b0_p1, OMA.P_mo_430415.b1_p0]
  rw [h01, h10, hrhs01, hrhs10] at hSymmEq
  exact one_ne_zero hSymmEq
