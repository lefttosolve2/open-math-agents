import OMAStatements.S_mo_194849
import Mathlib

/-!
The first two parts are coordinate computations. For the third, an invariant vector has its
last two coordinates zero (use g = (1,0) and g = (0,1)), so the invariants embed in ℝ through
the first coordinate and have finrank at most 1. The coordinate functionals of indices 1 and 2
are fixed by every dual map and are linearly independent, so the dual invariants have finrank
at least 2.
-/

open OMA.S_mo_194849 in
theorem OMA.solution : type_of% @OMA.S_mo_194849.main := by
  refine ⟨fun g h => ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    funext i
    fin_cases i
    · simp [rho, rhoFun]
      ring
    · simp [rho, rhoFun]
    · simp [rho, rhoFun]
  · apply LinearMap.ext
    intro v
    funext i
    fin_cases i <;> simp [rho, rhoFun]
  · have hinv : ∀ v : V, v ∈ invariants rho → v 1 = 0 ∧ v 2 = 0 := by
      intro v hv
      have hv' : v ∈ ⨅ g : Multiplicative (ℝ × ℝ), LinearMap.ker (rho g - LinearMap.id) := hv
      have key : ∀ g, rho g v = v := fun g => by
        have h0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv' g)
        rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h0
        exact h0
      have h1 := congrFun (key (Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ)))) 0
      have h2 := congrFun (key (Multiplicative.ofAdd ((0 : ℝ), (1 : ℝ)))) 0
      simp [rho, rhoFun] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hle : Module.finrank ℝ (invariants rho) ≤ 1 := by
      let f : invariants rho →ₗ[ℝ] ℝ :=
        (LinearMap.proj 0 : V →ₗ[ℝ] ℝ).comp (invariants rho).subtype
      have hf : Function.Injective f := by
        intro x y hxy
        obtain ⟨hx1, hx2⟩ := hinv x.1 x.2
        obtain ⟨hy1, hy2⟩ := hinv y.1 y.2
        apply Subtype.ext
        funext i
        fin_cases i
        exacts [hxy, hx1.trans hy1.symm, hx2.trans hy2.symm]
      have hfr := LinearMap.finrank_le_finrank_of_injective hf
      rwa [Module.finrank_self] at hfr
    have hm1 : (LinearMap.proj 1 : V →ₗ[ℝ] ℝ) ∈ dualInvariants rho := by
      show (LinearMap.proj 1 : V →ₗ[ℝ] ℝ) ∈
        ⨅ g : Multiplicative (ℝ × ℝ), LinearMap.ker (dualMap (rho g⁻¹) - LinearMap.id)
      rw [Submodule.mem_iInf]
      intro g
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      apply LinearMap.ext
      intro v
      simp [dualMap, rho, rhoFun]
    have hm2 : (LinearMap.proj 2 : V →ₗ[ℝ] ℝ) ∈ dualInvariants rho := by
      show (LinearMap.proj 2 : V →ₗ[ℝ] ℝ) ∈
        ⨅ g : Multiplicative (ℝ × ℝ), LinearMap.ker (dualMap (rho g⁻¹) - LinearMap.id)
      rw [Submodule.mem_iInf]
      intro g
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      apply LinearMap.ext
      intro v
      simp [dualMap, rho, rhoFun]
    let F : (Fin 2 → ℝ) →ₗ[ℝ] Module.Dual ℝ V :=
      (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).smulRight (LinearMap.proj 1 : V →ₗ[ℝ] ℝ) +
        (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).smulRight (LinearMap.proj 2 : V →ₗ[ℝ] ℝ)
    have hF : ∀ c, F c ∈ dualInvariants rho := fun c =>
      add_mem (Submodule.smul_mem _ _ hm1) (Submodule.smul_mem _ _ hm2)
    let G : (Fin 2 → ℝ) →ₗ[ℝ] dualInvariants rho := LinearMap.codRestrict _ F hF
    have hG : Function.Injective G := by
      intro c d hcd
      have hv : F c = F d := congrArg Subtype.val hcd
      have e1 := LinearMap.congr_fun hv ![0, 1, 0]
      have e2 := LinearMap.congr_fun hv ![0, 0, 1]
      simp [F] at e1 e2
      apply funext
      rw [Fin.forall_fin_two]
      exact ⟨by linarith, by linarith⟩
    have hge := LinearMap.finrank_le_finrank_of_injective hG
    rw [Module.finrank_fin_fun] at hge
    omega
