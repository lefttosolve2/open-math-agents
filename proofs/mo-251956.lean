import OMAStatements.S_mo_251956
import Mathlib

private lemma exists_common_eigenvector {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hcomm : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a) :
    ∀ (d : ℕ) (V : Submodule ℂ (Fin n → ℂ)),
      Module.finrank ℂ V = d → 0 < d →
      (∀ A ∈ G, ∀ v ∈ V, (A : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ V) →
      ∃ v ∈ V, v ≠ 0 ∧ ∀ A ∈ G, ∃ μ : ℂ, (A : Matrix (Fin n) (Fin n) ℂ).mulVec v = μ • v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V hdim hdpos hVinv
    by_cases hscalar : ∀ A ∈ G, ∃ μ : ℂ, ∀ v ∈ V, (A : Matrix (Fin n) (Fin n) ℂ).mulVec v = μ • v
    · have hVne : V ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hdim; omega
      obtain ⟨v, hvV, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
      refine ⟨v, hvV, hvne, fun A hA => ?_⟩
      obtain ⟨μ, hμ⟩ := hscalar A hA
      exact ⟨μ, hμ v hvV⟩
    · push Not at hscalar
      rcases hscalar with ⟨A0, hA0G, hA0ns⟩
      let T : Module.End ℂ V :=
        { toFun := fun v => ⟨(A0 : Matrix (Fin n) (Fin n) ℂ).mulVec v.1, hVinv A0 hA0G v.1 v.2⟩
          map_add' := fun u v => Subtype.ext (by
            change (A0 : Matrix (Fin n) (Fin n) ℂ).mulVec (u.1 + v.1) =
              (A0 : Matrix (Fin n) (Fin n) ℂ).mulVec u.1 + (A0 : Matrix (Fin n) (Fin n) ℂ).mulVec v.1
            exact Matrix.mulVec_add _ u.1 v.1)
          map_smul' := fun c u => Subtype.ext (by
            change (A0 : Matrix (Fin n) (Fin n) ℂ).mulVec (c • u.1) =
              c • (A0 : Matrix (Fin n) (Fin n) ℂ).mulVec u.1
            exact Matrix.mulVec_smul _ c u.1) }
      have hV_nontriv : Nontrivial V := by
        have h1 : 0 < Module.finrank ℂ V := by omega
        exact Module.nontrivial_of_finrank_pos h1
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      let W : Submodule ℂ (Fin n → ℂ) :=
        { carrier := {v | v ∈ V ∧ (A0 : Matrix (Fin n) (Fin n) ℂ).mulVec v = μ • v}
          add_mem' := fun ⟨huV, huE⟩ ⟨hvV, hvE⟩ =>
            ⟨V.add_mem huV hvV, by rw [Matrix.mulVec_add, huE, hvE, smul_add]⟩
          zero_mem' := ⟨V.zero_mem, by simp⟩
          smul_mem' := fun c v ⟨hvV, hvE⟩ =>
            ⟨V.smul_mem c hvV, by rw [Matrix.mulVec_smul, hvE, smul_comm]⟩ }
      have hWV : W ≤ V := fun _ hv => hv.1
      have hWne : W ≠ ⊥ := by
        obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
        intro hbot
        have hvW : v.1 ∈ W := ⟨v.2, congrArg Subtype.val hv.apply_eq_smul⟩
        rw [hbot, Submodule.mem_bot] at hvW
        exact hv.2 (Subtype.ext hvW)
      have hWlt : W < V := by
        refine lt_of_le_of_ne hWV fun heq => ?_
        obtain ⟨v, hvV, hvne⟩ := hA0ns μ
        have hvW : v ∈ W := heq ▸ hvV
        exact hvne hvW.2
      have hWdim_lt : Module.finrank ℂ W < d := by
        rw [← hdim]
        exact Submodule.finrank_lt_finrank_of_lt hWlt
      have hWdim_pos : 0 < Module.finrank ℂ W := by
        have hnt : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
        exact Module.finrank_pos
      have hWinv : ∀ A ∈ G, ∀ v ∈ W, (A : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W := by
        intro A hAG v ⟨hvV, hvE⟩
        refine ⟨hVinv A hAG v hvV, ?_⟩
        have hAB : (A0 : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ) =
            (A : Matrix (Fin n) (Fin n) ℂ) * (A0 : Matrix (Fin n) (Fin n) ℂ) := by
          have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
            (g : Matrix (Fin n) (Fin n) ℂ)) (hcomm A0 hA0G A hAG)
          simpa using this
        rw [Matrix.mulVec_mulVec, hAB, ← Matrix.mulVec_mulVec, hvE, Matrix.mulVec_smul]
      obtain ⟨v, hvW, hvne, hveig⟩ := ih (Module.finrank ℂ W) hWdim_lt W rfl hWdim_pos hWinv
      exact ⟨v, hWV hvW, hvne, hveig⟩

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfree
  have htop_dim : Module.finrank ℂ (⊤ : Submodule ℂ (Fin n → ℂ)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  obtain ⟨v, _, hvne, hveig⟩ :=
    exists_common_eigenvector G hcomm n ⊤ htop_dim hn (fun _ _ _ _ => trivial)
  have hunit : ∀ A : G, ∃ μ : ℂˣ, (A.1 : Matrix (Fin n) (Fin n) ℂ).mulVec v = (μ : ℂ) • v := by
    intro A
    obtain ⟨μ, hμ⟩ := hveig A.1 A.2
    have hμ0 : μ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hμ
      have hv0 : v = 0 := by
        calc v = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec v := (Matrix.one_mulVec v).symm
          _ = ((A.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec
                ((A.1 : Matrix (Fin n) (Fin n) ℂ).mulVec v) := by
                rw [Matrix.mulVec_mulVec]
                have : ((A.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
                    (A.1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
                  simp
                rw [this]
          _ = 0 := by rw [hμ, Matrix.mulVec_zero]
      exact hvne hv0
    exact ⟨Units.mk0 μ hμ0, by simpa using hμ⟩
  choose χ hχ using hunit
  let φ : G →* ℂˣ :=
    { toFun := χ
      map_one' := by
        apply Units.ext
        have h1 := hχ 1
        simp only [OneMemClass.coe_one, Units.val_one, Matrix.one_mulVec] at h1
        exact smul_left_injective ℂ hvne (by simpa using h1.symm)
      map_mul' := fun A B => by
        apply Units.ext
        have hAB := hχ (A * B)
        have hA := hχ A
        have hB := hχ B
        have hmul : (((A * B : G) : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec v =
            ((χ A : ℂ) * (χ B : ℂ)) • v := by
          change ((A.1 : Matrix (Fin n) (Fin n) ℂ) * (B.1 : Matrix (Fin n) (Fin n) ℂ)).mulVec v = _
          rw [← Matrix.mulVec_mulVec, hB, Matrix.mulVec_smul, hA, smul_smul, mul_comm]
        rw [hmul] at hAB
        exact smul_left_injective ℂ hvne (by simpa using hAB.symm) }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro A hA1
    by_contra hAne
    have hA1' : A.1 ≠ 1 := fun h => hAne (Subtype.ext h)
    have hAu : IsUnit ((A.1 : Matrix (Fin n) (Fin n) ℂ) - 1) := hfree A.1 A.2 hA1'
    have hker : ((A.1 : Matrix (Fin n) (Fin n) ℂ) - 1).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hχ A, show χ A = 1 from hA1, Units.val_one,
        one_smul, sub_self]
    rcases hAu with ⟨U, hU⟩
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (U.inv * U.val).mulVec v := by rw [U.inv_val]
        _ = U.inv.mulVec (((A.1 : Matrix (Fin n) (Fin n) ℂ) - 1).mulVec v) := by
              rw [← Matrix.mulVec_mulVec, hU]
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    exact hvne hv0
  exact isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp φ)
    (Units.val_injective.comp hφ_inj)
