import OMAStatements.S_mo_42850

namespace OMA.P_mo_42850

open OMA.S_mo_42850

private noncomputable def pt (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma pt_apply0 (x y : ℝ) : pt x y 0 = x := rfl
private lemma pt_apply1 (x y : ℝ) : pt x y 1 = y := rfl

private lemma dist_pt_ge_one (s₀ s₁ : ℝ) : 1 ≤ dist (pt s₀ 0) (pt s₁ 1) := by
  have h1 : |pt s₀ 0 1 - pt s₁ 1 1| ≤ dist (pt s₀ 0) (pt s₁ 1) := by
    rw [dist_eq_norm]
    have := PiLp.norm_apply_le (pt s₀ 0 - pt s₁ 1) (1 : Fin 2)
    simpa [Real.norm_eq_abs] using this
  simp only [pt_apply1, zero_sub, abs_neg, abs_one] at h1
  exact h1

theorem disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro hall
  let left : Fin 2 → Plane := ![pt 0 0, pt 0 1]
  let right : Fin 2 → Plane := ![pt 1 0, pt 1 1]
  have hne : ∀ i : Fin 2, i ≠ 0 → i ≠ Fin.last 1 → left i ≠ right i := by
    intro i hi0 hi1
    fin_cases i
    · exact (hi0 rfl).elim
    · exact (hi1 rfl).elim
  have hiff := hall 1 Nat.one_pos left right hne
  -- Show for any p fitting left and right, 1 ≤ edgeLength p 0
  have hedge_ge : ∀ p : Fin 2 → Plane, fits left right p → 1 ≤ edgeLength p 0 := by
    intro p hfit
    rcases hfit 0 with ⟨s₀, _, hs₀⟩
    rcases hfit 1 with ⟨s₁, _, hs₁⟩
    have hp0 : p 0 = pt s₀ 0 := by
      rw [hs₀]
      ext k; fin_cases k <;> simp [left, right, pt]
    have hp1 : p 1 = pt s₁ 1 := by
      rw [hs₁]
      ext k; fin_cases k <;> simp [left, right, pt]
    unfold edgeLength
    change 1 ≤ dist (p 0) (p 1)
    rw [hp0, hp1]
    exact dist_pt_ge_one s₀ s₁
  -- Exhibit critical path p₀ = ![pt 0 0, pt 0 1] with t = 1
  let p₀ : Fin 2 → Plane := ![pt 0 0, pt 0 1]
  let p₁ : Fin 2 → Plane := ![pt 1 0, pt 1 1]
  have hp0_fit : fits left right p₀ := by
    intro i; fin_cases i
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [p₀, left]⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [p₀, left]⟩
  have hp1_fit : fits left right p₁ := by
    intro i; fin_cases i
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [p₁, right]⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [p₁, right]⟩
  have hp0_len : ∀ i : Fin 1, edgeLength p₀ i = 1 := by
    intro i; fin_cases i
    unfold edgeLength
    change dist (pt 0 0) (pt 0 1) = 1
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, pt]
  have hp1_len : ∀ i : Fin 1, edgeLength p₁ i = 1 := by
    intro i; fin_cases i
    unfold edgeLength
    change dist (pt 1 0) (pt 1 1) = 1
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, pt]
  have hcrit : ∃ p t, critical left right p t := by
    refine ⟨p₀, 1, hp0_fit, hp0_len, fun other ⟨hother_fit, hother_le⟩ i => ?_⟩
    fin_cases i
    exact le_antisymm (hother_le 0) (hedge_ge other hother_fit)
  rcases hiff.mpr hcrit with ⟨q, _, huniq⟩
  have hmin0 : minimax left right (p₀, 1) := by
    refine ⟨⟨hp0_fit, fun i => (hp0_len i).le⟩, fun p t ⟨hp_fit, hp_le⟩ => ?_⟩
    exact (hedge_ge p hp_fit).trans (hp_le 0)
  have hmin1 : minimax left right (p₁, 1) := by
    refine ⟨⟨hp1_fit, fun i => (hp1_len i).le⟩, fun p t ⟨hp_fit, hp_le⟩ => ?_⟩
    exact (hedge_ge p hp_fit).trans (hp_le 0)
  have heq : (p₀, (1 : ℝ)) = (p₁, (1 : ℝ)) := (huniq _ hmin0).trans (huniq _ hmin1).symm
  have hp01 : p₀ 0 0 = p₁ 0 0 := congrArg (fun x : (Fin 2 → Plane) × ℝ => x.1 0 0) heq
  simp [p₀, p₁, pt_apply0] at hp01

end OMA.P_mo_42850

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) :=
  OMA.P_mo_42850.disproof
