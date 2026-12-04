import OMAStatements.S_mo_199911

namespace OMA.P_mo_199911

open OMA.S_mo_199911

theorem solution : type_of% @OMA.S_mo_199911.main := by
  constructor
  · let U : Submodule ℂ (ℂ × ℂ) := Submodule.span ℂ {(1, 0)}
    refine ⟨U, ?_, ?_, ?_⟩
    · intro hbot
      have hmem : ((1 : ℂ), (0 : ℂ)) ∈ U := Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact one_ne_zero (congrArg Prod.fst hmem)
    · intro htop
      have hmem : ((0 : ℂ), (1 : ℂ)) ∈ U := by rw [htop]; trivial
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h2 := congrArg Prod.snd hc
      simp at h2
    · rintro ⟨g, hg⟩ x hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      have hfix : ∀ n : ℤ, (shear ^ n) (c • ((1 : ℂ), (0 : ℂ))) = c • ((1 : ℂ), (0 : ℂ)) := by
        have hstep : shear (c • ((1 : ℂ), (0 : ℂ))) = c • ((1 : ℂ), (0 : ℂ)) := by
          ext <;> simp [shear]
        have hinv : shear⁻¹ (c • ((1 : ℂ), (0 : ℂ))) = c • ((1 : ℂ), (0 : ℂ)) := by
          ext <;> simp [shear]
        have hnat : ∀ m : ℕ, (shear ^ m) (c • ((1 : ℂ), (0 : ℂ))) = c • ((1 : ℂ), (0 : ℂ)) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', LinearEquiv.mul_apply, ih, hstep]
        have hnat_inv : ∀ m : ℕ, (shear⁻¹ ^ m) (c • ((1 : ℂ), (0 : ℂ))) = c • ((1 : ℂ), (0 : ℂ)) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', LinearEquiv.mul_apply, ih, hinv]
        intro n
        cases n with
        | ofNat m => exact hnat m
        | negSucc m =>
          rw [zpow_negSucc, ← inv_pow]
          exact hnat_inv (m + 1)
      rw [Subgroup.mem_zpowers_iff] at hg
      obtain ⟨n, rfl⟩ := hg
      rw [hfix n]
      exact Submodule.smul_mem U c (Submodule.subset_span rfl)
  · intro U V hU hV hUs hVs hdisj
    have hcontains : ∀ W : Submodule ℂ (ℂ × ℂ), W ≠ ⊥ → stableUnderShear W → ((1 : ℂ), (0 : ℂ)) ∈ W := by
      intro W hW hWs
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      by_cases hv2 : v.2 = 0
      · have hv1 : v.1 ≠ 0 := fun h1 => hv0 (Prod.ext h1 hv2)
        have h1 : v.1⁻¹ • v = ((1 : ℂ), (0 : ℂ)) := by
          ext <;> simp [hv1, hv2]
        rw [← h1]
        exact W.smul_mem v.1⁻¹ hvW
      · have hdiff : shear v - v ∈ W := W.sub_mem (hWs v hvW) hvW
        have hdiff_eq : shear v - v = (v.2, 0) := by
          ext <;> simp [shear]
        rw [hdiff_eq] at hdiff
        have h1 : v.2⁻¹ • (v.2, (0 : ℂ)) = ((1 : ℂ), (0 : ℂ)) := by
          ext <;> simp [hv2]
        rw [← h1]
        exact W.smul_mem v.2⁻¹ hdiff
    have hmem : ((1 : ℂ), (0 : ℂ)) ∈ U ⊓ V := ⟨hcontains U hU hUs, hcontains V hV hVs⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)

end OMA.P_mo_199911

theorem OMA.solution : type_of% @OMA.S_mo_199911.main :=
  OMA.P_mo_199911.solution
