import OMAStatements.S_mo_251956
import Mathlib

/-!
# Finite commutative fixed-point-free subgroups of GLₙ(ℂ) are cyclic

We prove `OMA.S_mo_251956.main` by producing a nonzero simultaneous eigenvector
`v : Fin n → ℂ` for all matrices in `G`, yielding an injective group homomorphism
`G →* ℂˣ` via the corresponding eigenvalue character. Since any finite subgroup
of `ℂˣ` is cyclic, `G` is cyclic.
-/

namespace OMA.P_mo_251956

private lemma exists_common_eigenvector {n : ℕ}
    (S : Finset (Matrix (Fin n) (Fin n) ℂ))
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    (V : Submodule ℂ (Fin n → ℂ)) (hVne : V ≠ ⊥)
    (hVinv : ∀ A ∈ S, ∀ v ∈ V, A.mulVec v ∈ V) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ A ∈ S, ∃ c : ℂ, A.mulVec v = c • v := by
  induction S using Finset.induction_on generalizing V with
  | empty =>
      obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
      exact ⟨v, hvV, hv0, fun _ h => by simp at h⟩
  | @insert A S hA ih =>
      have hcommS : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X := fun X hX Y hY =>
        hcomm X (Finset.mem_insert_of_mem hX) Y (Finset.mem_insert_of_mem hY)
      have hVinvS : ∀ X ∈ S, ∀ v ∈ V, X.mulVec v ∈ V := fun X hX v hv =>
        hVinv X (Finset.mem_insert_of_mem hX) v hv
      have hAinv : ∀ v ∈ V, A.mulVecLin v ∈ V := fun v hv =>
        hVinv A (Finset.mem_insert_self _ _) v hv
      let f : Module.End ℂ V := A.mulVecLin.restrict hAinv
      have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hVne
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
      obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
      have hu_ne : (u : Fin n → ℂ) ≠ 0 := fun h0 => hu.2 (Subtype.ext h0)
      have hu_eig : A.mulVec (u : Fin n → ℂ) = c • (u : Fin n → ℂ) := by
        have hfu := congrArg Subtype.val hu.apply_eq_smul
        simpa [f] using hfu
      let W : Submodule ℂ (Fin n → ℂ) :=
        V ⊓ LinearMap.ker (A.mulVecLin - c • LinearMap.id)
      have huW : (u : Fin n → ℂ) ∈ W := by
        refine ⟨u.2, ?_⟩
        simp [LinearMap.mem_ker, hu_eig]
      have hWne : W ≠ ⊥ := fun hbot => by
        rw [hbot] at huW
        exact hu_ne ((Submodule.mem_bot ℂ).mp huW)
      have hWinv : ∀ B ∈ S, ∀ v ∈ W, B.mulVec v ∈ W := by
        intro B hB v hv
        rcases hv with ⟨hvV, hvker⟩
        have hvA : A.mulVec v = c • v := by
          simpa [LinearMap.mem_ker, sub_eq_zero] using hvker
        refine ⟨hVinvS B hB v hvV, ?_⟩
        have hAB : A * B = B * A :=
          hcomm A (Finset.mem_insert_self _ _) B (Finset.mem_insert_of_mem hB)
        have hBvA : A.mulVec (B.mulVec v) = c • B.mulVec v := by
          rw [Matrix.mulVec_mulVec, hAB, ← Matrix.mulVec_mulVec, hvA, Matrix.mulVec_smul]
        simp [LinearMap.mem_ker, hBvA]
      obtain ⟨v, hvW, hv0, hvS⟩ := ih hcommS W hWne hWinv
      refine ⟨v, hvW.1, hv0, fun X hX => ?_⟩
      rcases Finset.mem_insert.mp hX with rfl | hXS
      · refine ⟨c, ?_⟩
        simpa [LinearMap.mem_ker, sub_eq_zero] using hvW.2
      · exact hvS X hXS

private lemma solution_aux : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfree
  have : Finite G := hfin
  let S : Finset (Matrix (Fin n) (Fin n) ℂ) :=
    (Set.finite_range fun g : G => (g.1 : Matrix (Fin n) (Fin n) ℂ)).toFinset
  have hScomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := by
    intro A hA B hB
    rw [Set.Finite.mem_toFinset, Set.mem_range] at hA hB
    rcases hA with ⟨a, rfl⟩
    rcases hB with ⟨b, rfl⟩
    rw [← Units.val_mul, ← Units.val_mul]
    exact congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      (x : Matrix (Fin n) (Fin n) ℂ)) (hcomm a.1 a.2 b.1 b.2)
  have hTop : (⊤ : Submodule ℂ (Fin n → ℂ)) ≠ ⊥ := by
    intro hbot
    let e0 : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
    have he0 : e0 ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := hbot ▸ trivial
    have h0 : e0 ⟨0, hn⟩ = 0 := congrFun ((Submodule.mem_bot ℂ).mp he0) ⟨0, hn⟩
    simp [e0] at h0
  obtain ⟨v, _, hv0, hvspec⟩ :=
    exists_common_eigenvector S hScomm ⊤ hTop (fun _ _ _ _ => trivial)
  have hspecG : ∀ g : G, ∃ c : ℂ, (g.1 : Matrix (Fin n) (Fin n) ℂ).mulVec v = c • v :=
    fun g => hvspec (g.1 : Matrix (Fin n) (Fin n) ℂ)
      ((Set.Finite.mem_toFinset _).mpr ⟨g, rfl⟩)
  let χ : G → ℂ := fun g => Classical.choose (hspecG g)
  have hχ : ∀ g : G, (g.1 : Matrix (Fin n) (Fin n) ℂ).mulVec v = χ g • v :=
    fun g => Classical.choose_spec (hspecG g)
  have hχ_uniq : ∀ (g : G) (c : ℂ),
      (g.1 : Matrix (Fin n) (Fin n) ℂ).mulVec v = c • v → χ g = c := by
    intro g c hc
    exact smul_left_injective ℂ hv0 ((hχ g).symm.trans hc)
  have hχ_one : χ 1 = 1 := hχ_uniq 1 1 (by simp)
  have hχ_mul : ∀ g h : G, χ (g * h) = χ g * χ h := by
    intro g h
    apply hχ_uniq (g * h) (χ g * χ h)
    calc
      ((g * h).1 : Matrix (Fin n) (Fin n) ℂ).mulVec v
          = ((g.1 : Matrix (Fin n) (Fin n) ℂ) * (h.1 : Matrix (Fin n) (Fin n) ℂ)).mulVec v := by
            simp
      _ = (g.1 : Matrix (Fin n) (Fin n) ℂ).mulVec ((h.1 : Matrix (Fin n) (Fin n) ℂ).mulVec v) := by
            rw [Matrix.mulVec_mulVec]
      _ = (g.1 : Matrix (Fin n) (Fin n) ℂ).mulVec (χ h • v) := by rw [hχ h]
      _ = χ h • (g.1 : Matrix (Fin n) (Fin n) ℂ).mulVec v := by rw [Matrix.mulVec_smul]
      _ = χ h • (χ g • v) := by rw [hχ g]
      _ = (χ g * χ h) • v := by rw [smul_smul, mul_comm]
  have hχ_ne : ∀ g : G, χ g ≠ 0 := fun g h0 => by
    have h1 := hχ_mul g g⁻¹
    rw [mul_inv_cancel, hχ_one, h0, zero_mul] at h1
    exact one_ne_zero h1
  let φ : G →* ℂˣ :=
    { toFun := fun g => Units.mk0 (χ g) (hχ_ne g)
      map_one' := Units.ext hχ_one
      map_mul' := fun g h => Units.ext (hχ_mul g h) }
  have hφinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    have hχg : χ g = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hg)
    have hfix : ((g.1 : Matrix (Fin n) (Fin n) ℂ) - 1).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hχ g, hχg, one_smul, sub_self]
    by_contra hgne
    have hg1ne : g.1 ≠ 1 := fun h => hgne (Subtype.ext h)
    have hunit : IsUnit ((g.1 : Matrix (Fin n) (Fin n) ℂ) - 1) := hfree g.1 g.2 hg1ne
    rcases isUnit_iff_exists_inv'.mp hunit with ⟨M, hM⟩
    have hvzero : v = 0 := by
      calc
        v = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (M * ((g.1 : Matrix (Fin n) (Fin n) ℂ) - 1)).mulVec v := by rw [hM]
        _ = M.mulVec (((g.1 : Matrix (Fin n) (Fin n) ℂ) - 1).mulVec v) := by
              rw [Matrix.mulVec_mulVec]
        _ = M.mulVec 0 := by rw [hfix]
        _ = 0 := Matrix.mulVec_zero M
    exact hv0 hvzero
  exact isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp φ)
    (Units.val_injective.comp hφinj)

end OMA.P_mo_251956

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := OMA.P_mo_251956.solution_aux
