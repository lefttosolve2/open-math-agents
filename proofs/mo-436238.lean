import OMAStatements.S_mo_436238

open Set OMA.S_mo_436238

namespace OMA.S_mo_436238_Disproof

private lemma smoothBoundary_Icc : SmoothBoundary (Icc (-2 : ℝ) 2) := by
  intro x hx
  rw [frontier_Icc (by norm_num : (-2 : ℝ) ≤ 2)] at hx
  rcases hx with rfl | rfl
  · refine ⟨Ioo (-3 : ℝ) (-1), isOpen_Ioo, by norm_num, fun y => y + 2,
      (contDiff_id.add contDiff_const).contDiffOn, ?_, ?_⟩
    · intro h0
      have hd : HasFDerivAt (fun y : ℝ => y + 2) (ContinuousLinearMap.id ℝ ℝ) (-2) :=
        (hasFDerivAt_id (𝕜 := ℝ) (-2 : ℝ)).add_const (2 : ℝ)
      have h1 : (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = 0 := by
        rw [← hd.fderiv, h0]
        rfl
      simp at h1
    · intro y hy
      rw [frontier_Icc (by norm_num : (-2 : ℝ) ≤ 2)]
      simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · norm_num
        · linarith [hy.2]
      · intro h0
        left
        linarith
  · refine ⟨Ioo (1 : ℝ) 3, isOpen_Ioo, by norm_num, fun y => y - 2,
      (contDiff_id.sub contDiff_const).contDiffOn, ?_, ?_⟩
    · intro h0
      have hd : HasFDerivAt (fun y : ℝ => y - 2) (ContinuousLinearMap.id ℝ ℝ) (2 : ℝ) :=
        (hasFDerivAt_id (𝕜 := ℝ) (2 : ℝ)).sub_const (2 : ℝ)
      have h1 : (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = 0 := by
        rw [← hd.fderiv, h0]
        rfl
      simp at h1
    · intro y hy
      rw [frontier_Icc (by norm_num : (-2 : ℝ) ≤ 2)]
      simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · linarith [hy.1]
        · norm_num
      · intro h0
        right
        linarith

private lemma hess_sq (x v w : ℝ) : Hess (fun y : ℝ => y ^ 2) x v w = 2 * v * w := by
  unfold Hess
  have hinner : ∀ t : ℝ,
      deriv (fun s : ℝ => (x + t • v + s • w) ^ 2) 0 = 2 * (x + t * v) * w := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x + t * v + s * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add (x + t * v)
    have h2 : HasDerivAt (fun s : ℝ => (x + t * v + s * w) ^ 2)
        (2 * (x + t * v + 0 * w) ^ 1 * w) 0 := h1.pow 2
    have hd := h2.deriv
    simp only [smul_eq_mul, zero_mul, add_zero, pow_one] at hd ⊢
    exact hd
  simp_rw [hinner]
  have h3 : HasDerivAt (fun t : ℝ => 2 * (x + t * v) * w) (2 * v * w) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
    have hmul := (hlin.const_mul (2 : ℝ)).mul_const w
    exact hmul
  exact h3.deriv

private lemma morse_sq : Morse (fun y : ℝ => y ^ 2) := by
  refine ⟨contDiff_id.pow 2, fun x _ v hv => ?_⟩
  have h1 := hv 1
  rw [hess_sq] at h1
  linarith

end OMA.S_mo_436238_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436238.main) := by
  intro h
  have hhe := h ℝ (Icc (-2 : ℝ) 2) (fun y => y ^ 2) isCompact_Icc
    OMA.S_mo_436238_Disproof.smoothBoundary_Icc OMA.S_mo_436238_Disproof.morse_sq
    (-1) 1 (by norm_num) ?_
  · obtain ⟨e⟩ := hhe
    let y := e.invFun ⟨0, by norm_num, by norm_num⟩
    linarith [y.2.2, sq_nonneg (y : ℝ)]
  · rintro x ⟨hx, _⟩
    rw [frontier_Icc (by norm_num : (-2 : ℝ) ≤ 2)] at hx
    rcases hx with rfl | rfl <;> norm_num
