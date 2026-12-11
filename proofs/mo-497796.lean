import OMAStatements.S_mo_497796
import Mathlib.Tactic

namespace OMA.P_mo_497796

lemma main_proof : type_of% @OMA.S_mo_497796.main := by
  intro K P M W H BC U V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    conjDim q hq D L boundary i π pure liftable
  -- Step 1: Construct δ : U × V →ₗ[K] W ⧸ L.range
  have hker : q.ker ≤ (L.range.mkQ.comp D).ker := by
    intro p hp
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact boundary hp
  let qEquiv : (P ⧸ q.ker) ≃ₗ[K] U × V := q.quotKerEquivOfSurjective hq
  let δbar : P ⧸ q.ker →ₗ[K] W ⧸ L.range := Submodule.liftQ q.ker (L.range.mkQ.comp D) hker
  let δ : U × V →ₗ[K] W ⧸ L.range := δbar.comp qEquiv.symm.toLinearMap
  have hδ_eq : ∀ p, δ (q p) = L.range.mkQ (D p) := by
    intro p
    change δbar (qEquiv.symm (q p)) = L.range.mkQ (D p)
    have h1 : qEquiv.symm (q p) = q.ker.mkQ p := by
      apply qEquiv.injective
      rw [qEquiv.apply_symm_apply]
      rfl
    rw [h1]
    rfl
  have hδ_ker : δ.ker = π.range := by
    ext y
    rw [LinearMap.mem_ker, liftable]
    constructor
    · intro hy
      rcases hq y with ⟨p, rfl⟩
      rw [hδ_eq p, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
      exact ⟨p, rfl, hy⟩
    · rintro ⟨p, rfl, hp⟩
      rw [hδ_eq p, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hp
  -- Step 2: Dimension inequalities via rank-nullity
  have hUV : Module.finrank K (U × V) = 2 * Module.finrank K V := by
    rw [Module.finrank_prod, conjDim, two_mul]
  have hRN_π : Module.finrank K π.range + Module.finrank K π.ker = Module.finrank K H :=
    LinearMap.finrank_range_add_finrank_ker π
  have hle_UV : Module.finrank K π.range ≤ Module.finrank K (U × V) :=
    Submodule.finrank_le π.range
  have hineq1 : Module.finrank K H ≤ Module.finrank K π.ker + 2 * Module.finrank K V := by
    omega
  have hD_iff : D.range ≤ L.range ↔ π.range = ⊤ := by
    constructor
    · intro hDL
      rw [← hδ_ker, eq_top_iff]
      intro y _
      rcases hq y with ⟨p, rfl⟩
      rw [LinearMap.mem_ker, hδ_eq p, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hDL ⟨p, rfl⟩
    · intro htop
      rintro w ⟨p, rfl⟩
      have hmem : q p ∈ δ.ker := by rw [hδ_ker, htop]; trivial
      rw [LinearMap.mem_ker, hδ_eq p, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
      exact hmem
  have heq1 : Module.finrank K π.ker + 2 * Module.finrank K V = Module.finrank K H ↔ D.range ≤ L.range := by
    rw [hD_iff]
    constructor
    · intro h
      have hfr : Module.finrank K π.range = Module.finrank K (U × V) := by omega
      exact Submodule.eq_top_of_finrank_eq hfr
    · intro htop
      have hfr : Module.finrank K π.range = Module.finrank K (U × V) := by
        rw [htop, finrank_top]
      omega
  have hRN_i : Module.finrank K i.range + Module.finrank K i.ker = Module.finrank K BC :=
    LinearMap.finrank_range_add_finrank_ker i
  have hker_le_BC : Module.finrank K π.ker ≤ Module.finrank K BC := by
    rw [← pure]
    omega
  have hineq2 : Module.finrank K H ≤ Module.finrank K BC + 2 * Module.finrank K V := by
    omega
  have heq2 : Module.finrank K BC + 2 * Module.finrank K V = Module.finrank K H ↔
      Function.Injective i ∧ D.range ≤ L.range := by
    constructor
    · intro h
      have hker_eq : Module.finrank K π.ker = Module.finrank K BC := by omega
      have hfr1 : Module.finrank K π.ker + 2 * Module.finrank K V = Module.finrank K H := by omega
      have hkeri0 : Module.finrank K i.ker = 0 := by rw [← pure] at hker_eq; omega
      have hkeri_bot : i.ker = ⊥ := Submodule.finrank_eq_zero.mp hkeri0
      exact ⟨LinearMap.ker_eq_bot.mp hkeri_bot, heq1.mp hfr1⟩
    · rintro ⟨hinj, hDL⟩
      have hkeri_bot : i.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
      have hkeri0 : Module.finrank K i.ker = 0 := by rw [hkeri_bot, finrank_bot]
      have hfr1 : Module.finrank K π.ker + 2 * Module.finrank K V = Module.finrank K H := heq1.mpr hDL
      rw [pure] at hRN_i
      omega
  exact ⟨⟨δ, hδ_eq, hδ_ker⟩, hineq1, heq1, hineq2, heq2⟩

end OMA.P_mo_497796

theorem OMA.solution : type_of% @OMA.S_mo_497796.main :=
  OMA.P_mo_497796.main_proof
