import OMAStatements.S_mo_404007
import Mathlib

/-!
Every functional on `V t` extends to a probe family continuous at `t` (the extendable functionals form a
subspace whose coannihilator is zero by the separation hypothesis, hence everything). Take a basis of `V t`,
lifts `g j` of it to `G` and probes extending the dual basis: the matrix of probe values is the identity at
`t` and continuous there, so its determinant stays nonzero nearby, which makes the images of the `g j`
linearly independent in `V u`. Part two: the finrank is then locally constant on a preconnected space.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_404007.main := by
  intro B _ _ V _ _ _ G _ _ r hsurj hsep
  have hW : ∀ t (φ : Module.Dual ℂ (V t)), ∃ e : ∀ u, V u →ₗ[ℂ] ℂ,
      e t = φ ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t := by
    intro t
    obtain ⟨W, hmem⟩ : ∃ W : Submodule ℂ (Module.Dual ℂ (V t)), ∀ φ, φ ∈ W ↔
        ∃ e : ∀ u, V u →ₗ[ℂ] ℂ, e t = φ ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t :=
      ⟨{ carrier := {φ | ∃ e : ∀ u, V u →ₗ[ℂ] ℂ, e t = φ ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t}
         add_mem' := by
           rintro a b ⟨e1, h1, c1⟩ ⟨e2, h2, c2⟩
           exact ⟨fun u => e1 u + e2 u, by simp only [h1, h2], fun g => (c1 g).add (c2 g)⟩
         zero_mem' := ⟨fun _ => 0, rfl, fun _ => continuousAt_const⟩
         smul_mem' := by
           rintro c a ⟨e, h, hc⟩
           exact ⟨fun u => c • e u, by simp only [h], fun g => (hc g).const_smul c⟩ },
        fun _ => Iff.rfl⟩
    have hbot : W.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      rw [Submodule.mem_bot]
      by_contra hne
      obtain ⟨e, he, hc⟩ := hsep t v hne
      exact he (hv (e t) ((hmem _).2 ⟨e, rfl, hc⟩))
    have htop : W = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hbot,
        Submodule.dualAnnihilator_bot]
    intro φ
    have : φ ∈ W := by
      rw [htop]
      exact Submodule.mem_top
    exact (hmem φ).1 this
  have hpart1 : ∀ t, ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V t) ≤ Module.finrank ℂ (V u) := by
    intro t
    let b := Module.finBasis ℂ (V t)
    choose g hg using fun j => hsurj t (b j)
    choose E hE hEc using fun i => hW t (b.coord i)
    let M : B → Matrix (Fin (Module.finrank ℂ (V t))) (Fin (Module.finrank ℂ (V t))) ℂ :=
      fun u => Matrix.of fun i j => E i u (r u (g j))
    have hMt : M t = 1 := by
      ext i j
      simp only [M, Matrix.of_apply, hE, hg, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
        Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    have hMc : ContinuousAt M t :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hEc i (g j)
    have hdc : ContinuousAt (fun u => (M u).det) t :=
      (continuous_id.matrix_det).continuousAt.comp (f := M) hMc
    have hdet : ∀ᶠ u in 𝓝 t, (M u).det ≠ 0 := by
      refine hdc.eventually_ne ?_
      show (M t).det ≠ 0
      rw [hMt, Matrix.det_one]
      exact one_ne_zero
    filter_upwards [hdet] with u hu
    have hli : LinearIndependent ℂ fun j => r u (g j) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hv : (M u).mulVec c = 0 := by
        funext i
        have := congrArg (E i u) hc
        simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hu hv) i
    have := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  refine ⟨hpart1, fun h2 t u => ?_⟩
  have hf : IsLocallyConstant fun t => Module.finrank ℂ (V t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [hpart1 x, h2 x] with y h1 h2' using le_antisymm h2' h1
  exact hf.apply_eq_of_preconnectedSpace t u
