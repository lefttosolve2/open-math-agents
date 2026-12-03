import OMAStatements.S_mo_251956
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.IntegralDomain

private lemma exists_common_eigenvector {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hcomm : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a)
    (W : Submodule ℂ (Fin n → ℂ)) (hWne : W ≠ ⊥)
    (hWinv : ∀ A ∈ G, ∀ w ∈ W, (A : Matrix (Fin n) (Fin n) ℂ).mulVec w ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ A ∈ G, ∃ c : ℂ, (A : Matrix (Fin n) (Fin n) ℂ).mulVec v = c • v := by
  induction hk : Module.finrank ℂ W using Nat.strong_induction_on generalizing W with
  | h k ih =>
    by_cases hscalar : ∀ A ∈ G, ∃ c : ℂ, ∀ w ∈ W, (A : Matrix (Fin n) (Fin n) ℂ).mulVec w = c • w
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
      exact ⟨v, hvW, hv0, fun A hA => let ⟨c, hc⟩ := hscalar A hA; ⟨c, hc v hvW⟩⟩
    · push_neg at hscalar
      rcases hscalar with ⟨A, hA, hA_not_scal⟩
      let fA : W →ₗ[ℂ] W :=
        { toFun := fun w => ⟨(A : Matrix (Fin n) (Fin n) ℂ).mulVec w.1, hWinv A hA w.1 w.2⟩
          map_add' := fun x y => Subtype.ext (Matrix.mulVec_add _ x.1 y.1)
          map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul _ c x.1) }
      haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue fA
      let E : Submodule ℂ W := Module.End.eigenspace fA lam
      let W' : Submodule ℂ (Fin n → ℂ) := E.map W.subtype
      have hW'_le : W' ≤ W := by
        rintro _ ⟨w, _, rfl⟩; exact w.2
      have hW'_ne : W' ≠ ⊥ := by
        have hEne : E ≠ ⊥ := hlam
        obtain ⟨w, hwE, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEne
        intro hbot
        have hw_mem : w.1 ∈ W' := ⟨w, hwE, rfl⟩
        rw [hbot, Submodule.mem_bot] at hw_mem
        exact hw0 (Subtype.ext hw_mem)
      have hW'_lt : W' < W := by
        refine lt_of_le_of_ne hW'_le ?_
        intro heq
        obtain ⟨w, hwW, hwnot⟩ := hA_not_scal lam
        have hw_in : w ∈ W' := heq.symm ▸ hwW
        rcases hw_in with ⟨⟨w', hw'W⟩, hw'E, hw'eq⟩
        dsimp at hw'eq
        subst hw'eq
        have heig : fA ⟨w', hw'W⟩ = lam • ⟨w', hw'W⟩ :=
          Module.End.mem_eigenspace_iff.mp hw'E
        exact hwnot (congrArg Subtype.val heig)
      have hW'_inv : ∀ B ∈ G, ∀ w ∈ W', (B : Matrix (Fin n) (Fin n) ℂ).mulVec w ∈ W' := by
        rintro B hB _ ⟨w, hwE, rfl⟩
        have hBwW : (B : Matrix (Fin n) (Fin n) ℂ).mulVec w.1 ∈ W := hWinv B hB w.1 w.2
        refine ⟨⟨(B : Matrix (Fin n) (Fin n) ℂ).mulVec w.1, hBwW⟩, ?_, rfl⟩
        change ⟨(B : Matrix (Fin n) (Fin n) ℂ).mulVec w.1, hBwW⟩ ∈ Module.End.eigenspace fA lam
        rw [Module.End.mem_eigenspace_iff]
        apply Subtype.ext
        change (A : Matrix (Fin n) (Fin n) ℂ).mulVec ((B : Matrix (Fin n) (Fin n) ℂ).mulVec w.1) =
          lam • (B : Matrix (Fin n) (Fin n) ℂ).mulVec w.1
        have hAB : (A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ) =
            (B : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ) := by
          have h1 := hcomm A hA B hB
          have h2 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ)) h1
          simpa using h2
        have hAw : (A : Matrix (Fin n) (Fin n) ℂ).mulVec w.1 = lam • w.1 :=
          congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hwE)
        rw [Matrix.mulVec_mulVec, hAB, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul]
      have hrank_lt : Module.finrank ℂ W' < k := by
        rw [← hk]
        exact Submodule.finrank_lt_finrank_of_lt hW'_lt
      obtain ⟨v, hvW', hv0, hveig⟩ := ih (Module.finrank ℂ W') hrank_lt W' hW'_ne hW'_inv rfl
      exact ⟨v, hW'_le hvW', hv0, hveig⟩

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hGfin hcomm hfree
  have htop_ne : (⊤ : Submodule ℂ (Fin n → ℂ)) ≠ ⊥ := by
    intro hbot
    let e0 : Fin n → ℂ := fun _ => 1
    have hmem : e0 ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := hbot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h0 := congrFun hmem ⟨0, hn⟩
    simp [e0] at h0
  obtain ⟨v, _, hv0, hveig⟩ := exists_common_eigenvector G hcomm ⊤ htop_ne (fun _ _ _ _ => trivial)
  let ev : G → ℂ := fun A => (hveig A.1 A.2).choose
  have hev_spec : ∀ A : G, (A.1 : Matrix (Fin n) (Fin n) ℂ).mulVec v = ev A • v :=
    fun A => (hveig A.1 A.2).choose_spec
  have hev_ne : ∀ A : G, ev A ≠ 0 := by
    intro A h0
    have h1 := hev_spec A
    rw [h0, zero_smul] at h1
    have h2 : (A.1⁻¹ : Matrix (Fin n) (Fin n) ℂ).mulVec ((A.1 : Matrix (Fin n) (Fin n) ℂ).mulVec v) = 0 := by
      rw [h1, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec] at h2
    have hinv : (A.1⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (A.1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      have := A.1.inv_mul
      simpa using congrArg Units.val this
    rw [hinv, Matrix.one_mulVec] at h2
    exact hv0 h2
  let χ : G →* ℂˣ :=
    { toFun := fun A => Units.mk0 (ev A) (hev_ne A)
      map_one' := by
        apply Units.ext
        change ev 1 = 1
        have h1 := hev_spec 1
        simp only [OneMemClass.coe_one, Units.val_one, Matrix.one_mulVec] at h1
        have hsub : (ev 1 - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)
      map_mul' := fun A B => by
        apply Units.ext
        change ev (A * B) = ev A * ev B
        have h1 := hev_spec (A * B)
        have h2 : ((A * B).1 : Matrix (Fin n) (Fin n) ℂ).mulVec v = (ev A * ev B) • v := by
          change ((A.1 : Matrix (Fin n) (Fin n) ℂ) * (B.1 : Matrix (Fin n) (Fin n) ℂ)).mulVec v = _
          rw [← Matrix.mulVec_mulVec, hev_spec B, Matrix.mulVec_smul, hev_spec A, smul_smul, mul_comm]
        have hsub : (ev (A * B) - ev A * ev B) • v = 0 := by
          rw [sub_smul, ← h1, ← h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0) }
  have hχ_inj : Function.Injective χ := by
    rw [injective_iff_map_eq_one]
    intro A hA1
    have hev1 : ev A = 1 := congrArg Units.val hA1
    by_contra hAne1
    have hAne1' : A.1 ≠ 1 := fun h => hAne1 (Subtype.ext h)
    have hunit : IsUnit ((A.1 : Matrix (Fin n) (Fin n) ℂ) - 1) := hfree A.1 A.2 hAne1'
    rcases hunit with ⟨U, hU⟩
    have hAv : ((A.1 : Matrix (Fin n) (Fin n) ℂ) - 1).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, hev_spec A, hev1, one_smul, Matrix.one_mulVec, sub_self]
    have h0 : ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).mulVec
        (((A.1 : Matrix (Fin n) (Fin n) ℂ) - 1).mulVec v) = 0 := by
      rw [hAv, Matrix.mulVec_zero]
    have hUinv : ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
        (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      exact_mod_cast U.inv_mul
    rw [Matrix.mulVec_mulVec, ← hU, hUinv, Matrix.one_mulVec] at h0
    exact hv0 h0
  exact isCyclic_of_subgroup_isDomain ((Units.coeHom ℂ).comp χ) (Units.val_injective.comp hχ_inj)
