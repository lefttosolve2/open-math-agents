import OMAStatements.S_mo_472626

open OMA.S_mo_472626

theorem OMA.solution : type_of% @OMA.S_mo_472626.main := by
  intro a γ ρ ha hγ hρ K hK hKρ f g hf hg hbf hbg
  set h : ℂ → ℂ := fun z => f z - g z with hh
  have hhd : Differentiable ℂ h := hf.sub hg
  have hRh : (fun z => R K f z - R K g z) = Kᶜ.indicator h := by
    funext z
    by_cases hz : z ∈ K
    · simp [R, hz]
    · simp [R, hz, hh]
  have hw0 : ∀ z, 0 < weight a γ z := fun z => Real.exp_pos _
  have hw1 : ∀ z, weight a γ z ≤ 1 := by
    intro z
    unfold weight
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ‖z‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith
  have hbh : BddAbove (Set.range fun z => ‖h z‖ * weight a γ z) := by
    obtain ⟨A, hA⟩ := hbf
    obtain ⟨B, hB⟩ := hbg
    refine ⟨A + B, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h1 := hA ⟨z, rfl⟩
    have h2 := hB ⟨z, rfl⟩
    simp only at h1 h2 ⊢
    calc ‖h z‖ * weight a γ z ≤ (‖f z‖ + ‖g z‖) * weight a γ z := by
          apply mul_le_mul_of_nonneg_right _ (hw0 z).le
          exact norm_sub_le _ _
      _ = ‖f z‖ * weight a γ z + ‖g z‖ * weight a γ z := by ring
      _ ≤ A + B := add_le_add h1 h2
  have hpt : ∀ z, ‖Kᶜ.indicator h z‖ * weight a γ z ≤ ‖h z‖ * weight a γ z := by
    intro z
    apply mul_le_mul_of_nonneg_right _ (hw0 z).le
    by_cases hz : z ∈ Kᶜ
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  have hbR : BddAbove (Set.range fun z => ‖Kᶜ.indicator h z‖ * weight a γ z) := by
    obtain ⟨A, hA⟩ := hbh
    exact ⟨A, by rintro _ ⟨z, rfl⟩; exact (hpt z).trans (hA ⟨z, rfl⟩)⟩
  rw [hRh]
  unfold wnorm
  set M : ℝ := ⨆ z : ℂ, ‖Kᶜ.indicator h z‖ * weight a γ z with hM
  have hMle : ∀ z, ‖Kᶜ.indicator h z‖ * weight a γ z ≤ M := fun z => le_ciSup hbR z
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (norm_nonneg _) (hw0 0).le) (hMle 0)
  have hout : ∀ z, z ∉ K → ‖h z‖ ≤ M * Real.exp (a * ‖z‖ ^ γ) := by
    intro z hz
    have := hMle z
    rw [Set.indicator_of_mem (show z ∈ Kᶜ from hz)] at this
    have hwz : weight a γ z = (Real.exp (a * ‖z‖ ^ γ))⁻¹ := by
      unfold weight; rw [Real.exp_neg]
    rw [hwz] at this
    have hpos := Real.exp_pos (a * ‖z‖ ^ γ)
    rw [← div_eq_mul_inv, div_le_iff₀ hpos] at this
    exact this
  have hcl : IsClosed {z : ℂ | ‖h z‖ ≤ M * Real.exp (a * ‖z‖ ^ γ)} := by
    apply isClosed_le
    · exact hhd.continuous.norm
    · have : Continuous fun z : ℂ => ‖z‖ ^ γ :=
        continuous_norm.rpow_const (fun _ => Or.inr hγ.le)
      fun_prop
  have hsub : closure Kᶜ ⊆ {z : ℂ | ‖h z‖ ≤ M * Real.exp (a * ‖z‖ ^ γ)} :=
    closure_minimal (fun z hz => hout z hz) hcl
  have hfront : ∀ w ∈ frontier K, ‖h w‖ ≤ M * Real.exp (a * ρ ^ γ) := by
    intro w hw
    have hwK : w ∈ K := hK.isClosed.frontier_subset hw
    have h1 : ‖h w‖ ≤ M * Real.exp (a * ‖w‖ ^ γ) := by
      apply hsub
      rw [frontier_eq_closure_inter_closure] at hw
      exact hw.2
    have hwρ : ‖w‖ ≤ ρ := by simpa using hKρ hwK
    have h2 : ‖w‖ ^ γ ≤ ρ ^ γ := Real.rpow_le_rpow (norm_nonneg _) hwρ hγ.le
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left _ hM0
    exact Real.exp_le_exp.2 (by nlinarith)
  have hC1 : 1 ≤ Real.exp (a * ρ ^ γ) := by
    rw [Real.one_le_exp_iff]
    have : 0 ≤ ρ ^ γ := Real.rpow_nonneg hρ _
    positivity
  apply ciSup_le
  intro z
  by_cases hz : z ∈ K
  · have hmax : ‖h z‖ ≤ M * Real.exp (a * ρ ^ γ) := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := K)
      · exact (hK.isBounded)
      · exact hhd.diffContOnCl
      · exact hfront
      · rw [hK.isClosed.closure_eq]; exact hz
    calc ‖h z‖ * weight a γ z ≤ ‖h z‖ * 1 :=
          mul_le_mul_of_nonneg_left (hw1 z) (norm_nonneg _)
      _ ≤ M * Real.exp (a * ρ ^ γ) := by rw [mul_one]; exact hmax
      _ = Real.exp (a * ρ ^ γ) * M := mul_comm _ _
  · have := hMle z
    rw [Set.indicator_of_mem (show z ∈ Kᶜ from hz)] at this
    calc ‖h z‖ * weight a γ z ≤ M := this
      _ = 1 * M := (one_mul _).symm
      _ ≤ Real.exp (a * ρ ^ γ) * M := mul_le_mul_of_nonneg_right hC1 hM0
