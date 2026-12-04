import OMAStatements.S_arxiv_2309_01893

namespace OMA.P_arxiv_2309_01893

open OMA.S_arxiv_2309_01893 Set

theorem solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  have hmono_case : ∀ (f : ℝ × ℝ → ℝ) (g₁ g₂ : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ),
      x₁ ≤ x₂ → y₁ ≤ y₂ → Continuous f →
      ContinuousOn g₁ (Icc y₁ y₂) → ContinuousOn g₂ (Icc x₁ x₂) →
      StrictMonoOn g₁ (Icc y₁ y₂) → StrictMonoOn g₂ (Icc x₁ x₂) →
      g₁ y₁ = g₂ x₁ → g₁ y₂ = g₂ x₂ →
      f (x₁, y₁) * f (x₂, y₂) < 0 →
      ∃ x ∈ Ioo x₁ x₂, ∃ y ∈ Ioo y₁ y₂, f (x, y) = 0 ∧ g₂ x - g₁ y = 0 := by
    intro f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hg₁ hg₂ hm₁ hm₂ he₁ he₂ hprod
    have hx_lt : x₁ < x₂ := by
      rcases eq_or_lt_of_le hx with rfl | h
      · have hy_eq : y₁ = y₂ := by
          by_contra hne
          have hylt : y₁ < y₂ := lt_of_le_of_ne hy hne
          have hlt := hm₁ ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hylt
          linarith
        subst hy_eq
        nlinarith [sq_nonneg (f (x₁, y₁))]
      · exact h
    have hy_lt : y₁ < y₂ := by
      rcases eq_or_lt_of_le hy with rfl | h
      · have hlt := hm₂ ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx_lt
        linarith
      · exact h
    have hmap₁ : ∀ y : Icc y₁ y₂, g₁ y.1 ∈ Icc (g₁ y₁) (g₁ y₂) := by
      intro ⟨y, hy1, hy2⟩
      exact ⟨hm₁.monotoneOn ⟨le_rfl, hy⟩ ⟨hy1, hy2⟩ hy1,
        hm₁.monotoneOn ⟨hy1, hy2⟩ ⟨hy, le_rfl⟩ hy2⟩
    let toG₁ : Icc y₁ y₂ → Icc (g₁ y₁) (g₁ y₂) := fun y => ⟨g₁ y.1, hmap₁ y⟩
    have htoG₁_cont : Continuous toG₁ :=
      (hg₁.domRestrict).subtype_mk hmap₁
    have htoG₁_bij : Function.Bijective toG₁ := by
      constructor
      · intro a b hab
        apply Subtype.ext
        exact hm₁.injOn a.2 b.2 (congrArg Subtype.val hab)
      · intro ⟨z, hz1, hz2⟩
        have hmem : z ∈ g₁ '' Icc y₁ y₂ := intermediate_value_Icc hy hg₁ ⟨hz1, hz2⟩
        obtain ⟨y, hy_mem, rfl⟩ := hmem
        exact ⟨⟨y, hy_mem⟩, rfl⟩
    let eqv : Icc y₁ y₂ ≃ Icc (g₁ y₁) (g₁ y₂) := Equiv.ofBijective toG₁ htoG₁_bij
    let e : Icc y₁ y₂ ≃ₜ Icc (g₁ y₁) (g₁ y₂) :=
      Continuous.homeoOfEquivCompactToT2 (f := eqv) htoG₁_cont
    have hmap₂ : ∀ x : Icc x₁ x₂, g₂ x.1 ∈ Icc (g₁ y₁) (g₁ y₂) := by
      intro ⟨x, hx1, hx2⟩
      rw [he₁, he₂]
      exact ⟨hm₂.monotoneOn ⟨le_rfl, hx⟩ ⟨hx1, hx2⟩ hx1,
        hm₂.monotoneOn ⟨hx1, hx2⟩ ⟨hx, le_rfl⟩ hx2⟩
    let γ : Icc x₁ x₂ → ℝ := fun x => (e.symm ⟨g₂ x.1, hmap₂ x⟩).1
    have hγ_cont : Continuous γ :=
      continuous_subtype_val.comp (e.symm.continuous.comp ((hg₂.domRestrict).subtype_mk hmap₂))
    have hγ_mem : ∀ x : Icc x₁ x₂, γ x ∈ Icc y₁ y₂ := fun x => (e.symm ⟨g₂ x.1, hmap₂ x⟩).2
    have hγ_eq : ∀ x : Icc x₁ x₂, g₁ (γ x) = g₂ x.1 := by
      intro x
      have h := congrArg Subtype.val (e.apply_symm_apply ⟨g₂ x.1, hmap₂ x⟩)
      exact h
    have hγ_x1 : γ ⟨x₁, le_rfl, hx⟩ = y₁ := by
      apply hm₁.injOn (hγ_mem _) ⟨le_rfl, hy⟩
      rw [hγ_eq, he₁]
    have hγ_x2 : γ ⟨x₂, hx, le_rfl⟩ = y₂ := by
      apply hm₁.injOn (hγ_mem _) ⟨hy, le_rfl⟩
      rw [hγ_eq, he₂]
    let H : Icc x₁ x₂ → ℝ := fun x => f (x.1, γ x)
    have hH_cont : Continuous H :=
      hf.comp (continuous_subtype_val.prodMk hγ_cont)
    have hH1 : H ⟨x₁, le_rfl, hx⟩ = f (x₁, y₁) := by simp [H, hγ_x1]
    have hH2 : H ⟨x₂, hx, le_rfl⟩ = f (x₂, y₂) := by simp [H, hγ_x2]
    -- Extend H to ℝ via projIcc to apply intermediate_value_Icc!
    let proj : ℝ → Icc x₁ x₂ := Set.projIcc x₁ x₂ hx
    let φ : ℝ → ℝ := fun x => H (proj x)
    have hφ_cont : ContinuousOn φ (Icc x₁ x₂) :=
      (hH_cont.comp continuous_projIcc).continuousOn
    have hφ1 : φ x₁ = f (x₁, y₁) := by
      have : proj x₁ = ⟨x₁, le_rfl, hx⟩ := Set.projIcc_left hx
      simp [φ, this, hH1]
    have hφ2 : φ x₂ = f (x₂, y₂) := by
      have : proj x₂ = ⟨x₂, hx, le_rfl⟩ := Set.projIcc_right hx
      simp [φ, this, hH2]
    have hzero : ∃ x ∈ Icc x₁ x₂, φ x = 0 := by
      rcases lt_or_gt_of_ne (show f (x₁, y₁) ≠ 0 by intro h0; rw [h0, zero_mul] at hprod; exact lt_irrefl _ hprod) with hneg | hpos
      · have hpos2 : 0 < f (x₂, y₂) := by nlinarith
        exact intermediate_value_Icc hx hφ_cont ⟨by linarith [hφ1], by linarith [hφ2]⟩
      · have hneg2 : f (x₂, y₂) < 0 := by nlinarith
        exact intermediate_value_Icc' hx hφ_cont ⟨by linarith [hφ2], by linarith [hφ1]⟩
    obtain ⟨x, hx_mem, hφx⟩ := hzero
    have hx_ne1 : x ≠ x₁ := by
      intro h; subst h; rw [hφ1] at hφx; rw [hφx, zero_mul] at hprod; exact lt_irrefl _ hprod
    have hx_ne2 : x ≠ x₂ := by
      intro h; subst h; rw [hφ2] at hφx; rw [hφx, mul_zero] at hprod; exact lt_irrefl _ hprod
    have hx_oo : x ∈ Ioo x₁ x₂ := ⟨lt_of_le_of_ne hx_mem.1 hx_ne1.symm, lt_of_le_of_ne hx_mem.2 hx_ne2⟩
    have hproj_x : proj x = ⟨x, hx_mem⟩ := Set.projIcc_of_mem hx hx_mem
    let y : ℝ := γ ⟨x, hx_mem⟩
    have hfy : f (x, y) = 0 := by simpa [φ, H, y, hproj_x] using hφx
    have hgy : g₂ x - g₁ y = 0 := sub_eq_zero.mpr (hγ_eq ⟨x, hx_mem⟩).symm
    have hy_mem : y ∈ Icc y₁ y₂ := hγ_mem ⟨x, hx_mem⟩
    have hy_ne1 : y ≠ y₁ := by
      intro h
      have hlt := hm₂ ⟨le_rfl, hx⟩ hx_mem hx_oo.1
      have hEq : g₂ x = g₂ x₁ := by rw [← hγ_eq ⟨x, hx_mem⟩, show γ ⟨x, hx_mem⟩ = y₁ from h, he₁]
      linarith
    have hy_ne2 : y ≠ y₂ := by
      intro h
      have hlt := hm₂ hx_mem ⟨hx, le_rfl⟩ hx_oo.2
      have hEq : g₂ x = g₂ x₂ := by rw [← hγ_eq ⟨x, hx_mem⟩, show γ ⟨x, hx_mem⟩ = y₂ from h, he₂]
      linarith
    exact ⟨x, hx_oo, y, ⟨lt_of_le_of_ne hy_mem.1 hy_ne1.symm, lt_of_le_of_ne hy_mem.2 hy_ne2⟩, hfy, hgy⟩
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hg₁ hg₂ hm₁ hm₂ he₁ he₂ hprod
  have hne : x₁ < x₂ ∧ y₁ < y₂ := by
    have h1 : x₁ ≠ x₂ := by
      intro h; subst h
      have hy_eq : y₁ = y₂ := by
        by_contra hne
        have hylt : y₁ < y₂ := lt_of_le_of_ne hy hne
        rcases hm₁ with hm₁ | ha₁
        · linarith [hm₁ ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hylt]
        · linarith [ha₁ ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hylt]
      subst hy_eq
      nlinarith [sq_nonneg (f (x₁, y₁))]
    have h2 : y₁ ≠ y₂ := by
      intro h; subst h
      have hxlt : x₁ < x₂ := lt_of_le_of_ne hx h1
      rcases hm₂ with hm₂ | ha₂
      · linarith [hm₂ ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hxlt]
      · linarith [ha₂ ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hxlt]
    exact ⟨lt_of_le_of_ne hx h1, lt_of_le_of_ne hy h2⟩
  rcases hm₁ with hm₁ | ha₁
  · rcases hm₂ with hm₂ | ha₂
    · exact hmono_case f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hg₁ hg₂ hm₁ hm₂ he₁ he₂ hprod
    · exfalso
      have h1 := hm₁ ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hne.2
      have h2 := ha₂ ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hne.1
      linarith
  · rcases hm₂ with hm₂ | ha₂
    · exfalso
      have h1 := ha₁ ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hne.2
      have h2 := hm₂ ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hne.1
      linarith
    · obtain ⟨x, hxoo, y, hyoo, hfy, hgy⟩ :=
        hmono_case f (fun t => -g₁ t) (fun t => -g₂ t) x₁ x₂ y₁ y₂ hx hy hf
          hg₁.neg hg₂.neg ha₁.neg ha₂.neg (by linarith) (by linarith) hprod
      exact ⟨x, hxoo, y, hyoo, hfy, by linarith⟩

end OMA.P_arxiv_2309_01893

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main :=
  OMA.P_arxiv_2309_01893.solution
