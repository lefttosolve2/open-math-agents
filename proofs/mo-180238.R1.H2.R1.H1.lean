import OMAReductions.R_mo_180238_R1_H2_R1

namespace OMA.P_mo_180238_domain

open OMA.S_mo_180238

private theorem domain_dimension (R M : Type) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Nontrivial M]
    (he : Function.Injective (Module.Dual.eval R M)) :
    ringKrullDim R ≤ Module.supportDim R M := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have heval : (Module.Dual.eval R M) m ≠ 0 := by
    intro hz
    exact hm (he (by simpa using hz))
  have hdual : ∃ f : Module.Dual R M, f m ≠ 0 := by
    by_contra hf
    push Not at hf
    apply heval
    apply LinearMap.ext
    intro f
    simpa only [Module.Dual.eval_apply, LinearMap.zero_apply] using hf f
  obtain ⟨f, hf⟩ := hdual
  let i : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
  have hi : Function.Injective i := by
    intro a b hab
    have hu := congrArg (fun x : M => f x) hab
    change f (a • m) = f (b • m) at hu
    simp only [map_smul, smul_eq_mul] at hu
    exact mul_right_cancel₀ hf hu
  simpa only [Module.supportDim_self_eq_ringKrullDim] using
    (Module.supportDim_le_of_injective i hi)

private theorem nonnegative_dimension (R M : Type) [CommRing R]
    [AddCommGroup M] [Module R M] [Nontrivial M] :
    0 ≤ Module.supportDim R M := by
  cases hd : Module.supportDim R M with
  | bot => exact (Module.supportDim_ne_bot_of_nontrivial R M hd).elim
  | coe d => exact WithBot.coe_le_coe.mpr (zero_le : (0 : ℕ∞) ≤ d)

theorem covered : OMA.R_mo_180238_R1_H2_R1.H1 := by
  intro R _ _ _ M _ _ _ _ h hc
  rcases hc with hdom | h0
  · let _ : IsDomain R := hdom
    exact domain_dimension R M h.2.2.1
  · rw [h0]
    exact nonnegative_dimension R M

end OMA.P_mo_180238_domain

theorem OMA.solution : OMA.R_mo_180238_R1_H2_R1.H1 := OMA.P_mo_180238_domain.covered


