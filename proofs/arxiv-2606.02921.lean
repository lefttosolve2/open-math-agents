import OMAStatements.S_arxiv_2606_02921

namespace OMA.P_arxiv_2606_02921

open OMA.S_arxiv_2606_02921

theorem solution : type_of% @OMA.S_arxiv_2606_02921.main := by
  intro V _ _ _ B hAlt hNondeg K
  have hRefl : B.IsRefl := hAlt.isRefl
  constructor
  · intro hCoiso
    -- Consider all isotropic subspaces S with B.orthogonal K ≤ S ≤ K
    let P : Submodule ℂ V → Prop := fun S => B.orthogonal K ≤ S ∧ S ≤ K ∧ S ≤ B.orthogonal S
    have hKperp : P (B.orthogonal K) := by
      refine ⟨le_rfl, hCoiso, ?_⟩
      intro x hx y hy
      exact hx y (hCoiso hy)
    -- Pick S ∈ P of maximal finrank (bounded above by finrank ℂ V)
    let dims : Set ℕ := {d | ∃ S : Submodule ℂ V, P S ∧ Module.finrank ℂ S = d}
    have hne : dims.Nonempty := ⟨Module.finrank ℂ (B.orthogonal K), B.orthogonal K, hKperp, rfl⟩
    have hbdd : BddAbove dims := ⟨Module.finrank ℂ V, by
      rintro d ⟨S, _, rfl⟩
      exact Submodule.finrank_le S⟩
    obtain ⟨S, ⟨hKperp_le, hS_le_K, hS_iso⟩, hS_max⟩ := Nat.sSup_mem hne hbdd
    have hmax : ∀ T : Submodule ℂ V, P T → Module.finrank ℂ T ≤ Module.finrank ℂ S := fun T hT => by
      rw [hS_max]
      exact le_csSup hbdd ⟨T, hT, rfl⟩
    refine ⟨S, hS_le_K, le_antisymm hS_iso ?_⟩
    -- Suppose there exists v ∈ B.orthogonal S \ S
    by_contra hnot
    rw [SetLike.not_le_iff_exists] at hnot
    obtain ⟨v, hv_perp, hv_not⟩ := hnot
    -- First show B.orthogonal S ≤ K using B.orthogonal (B.orthogonal K) = K
    have hSperp_le_K : B.orthogonal S ≤ K := by
      have h1 : B.orthogonal S ≤ B.orthogonal (B.orthogonal K) :=
        LinearMap.BilinForm.orthogonal_le hKperp_le
      have h2 : K = B.orthogonal (B.orthogonal K) := by
        apply Submodule.eq_of_le_of_finrank_eq
        · exact LinearMap.BilinForm.le_orthogonal_orthogonal hRefl
        · -- finrank K + finrank K⊥ = finrank V, and finrank K⊥ + finrank K⊥⊥ = finrank V
          have hB_surj : Function.Surjective B := by
            have hkerB : LinearMap.ker B = ⊥ := LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp hNondeg
            have hinjB : Function.Injective B := LinearMap.ker_eq_bot.mp hkerB
            exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (Subspace.dual_finrank_eq (K := ℂ) (V := V)).symm).mp hinjB
          have hdim : ∀ W : Submodule ℂ V,
              Module.finrank ℂ W + Module.finrank ℂ (B.orthogonal W) = Module.finrank ℂ V := by
            intro W
            have hker : B.orthogonal W = LinearMap.ker (W.subtype.dualMap.comp B) := by
              ext x
              simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker,
                LinearMap.comp_apply]
              constructor
              · intro h; ext ⟨y, hy⟩; exact hRefl.eq_iff.mp (h y hy)
              · intro h y hy
                have := congrArg (fun f : Module.Dual ℂ W => f ⟨y, hy⟩) h
                exact hRefl.eq_iff.mp this
            have hdual_surj : Function.Surjective W.subtype.dualMap := by
              obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
              intro f
              refine ⟨f.comp π, ?_⟩
              ext x
              exact congrArg f (LinearMap.congr_fun hπ x)
            have hsurj : Function.Surjective (W.subtype.dualMap.comp B) :=
              hdual_surj.comp hB_surj
            have hrank := LinearMap.finrank_range_add_finrank_ker (W.subtype.dualMap.comp B)
            rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, ← hker] at hrank
            exact hrank
          have hdim1 := hdim K
          have hdim2 := hdim (B.orthogonal K)
          omega
      exact h1.trans h2.ge
    have hvK : v ∈ K := hSperp_le_K hv_perp
    let T : Submodule ℂ V := S ⊔ Submodule.span ℂ {v}
    have hTP : P T := by
      refine ⟨hKperp_le.trans le_sup_left,
        sup_le hS_le_K (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK)), ?_⟩
      intro x hx y hy
      rw [Submodule.mem_sup] at hx hy
      rcases hx with ⟨s₁, hs₁, _, ht₁, rfl⟩
      rcases hy with ⟨s₂, hs₂, _, ht₂, rfl⟩
      rw [Submodule.mem_span_singleton] at ht₁ ht₂
      rcases ht₁ with ⟨c₁, rfl⟩
      rcases ht₂ with ⟨c₂, rfl⟩
      have h11 : B s₂ s₁ = 0 := hS_iso hs₁ s₂ hs₂
      have h21 : B v s₁ = 0 := hRefl.eq_iff.mp (hv_perp s₁ hs₁)
      have h12 : B s₂ v = 0 := hv_perp s₂ hs₂
      have h22 : B v v = 0 := hAlt v
      simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h11, h12, h21, h22]
    have hlt : S < T := lt_of_le_of_ne le_sup_left fun h =>
      hv_not (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have hfin_lt : Module.finrank ℂ S < Module.finrank ℂ T := Submodule.finrank_lt_finrank_of_lt hlt
    exact absurd (hmax T hTP) (not_le.mpr hfin_lt)
  · rintro ⟨S, hSK, hS_eq⟩
    calc B.orthogonal K ≤ B.orthogonal S := LinearMap.BilinForm.orthogonal_le hSK
      _ = S := hS_eq.symm
      _ ≤ K := hSK

end OMA.P_arxiv_2606_02921

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02921.main :=
  OMA.P_arxiv_2606_02921.solution
