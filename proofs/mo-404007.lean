import OMAStatements.S_mo_404007
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_404007.main := by
  intro B _ _ V _ _ _ G _ _ r hsurj hsep
  have part1 : ∀ t, ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V t) ≤ Module.finrank ℂ (V u) := by
    intro t
    let good : Submodule ℂ (∀ u, V u →ₗ[ℂ] ℂ) :=
      { carrier := {e | ∀ g, ContinuousAt (fun u => e u (r u g)) t}
        add_mem' := fun {a b} ha hb g => (ha g).add (hb g)
        zero_mem' := fun g => by simpa using continuousAt_const
        smul_mem' := fun c e he g => (he g).const_smul c }
    let W : Submodule ℂ (Module.Dual ℂ (V t)) := good.map (LinearMap.proj t)
    have hW : W = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),
        show W.dualCoannihilator = ⊥ from ?_, Submodule.dualAnnihilator_bot]
      refine eq_bot_iff.2 fun v hv => ?_
      by_contra hne
      obtain ⟨e, he1, he2⟩ := hsep t v hne
      exact he1 ((Submodule.mem_dualCoannihilator _).1 hv (e t) ⟨e, he2, rfl⟩)
    let b := Module.finBasis ℂ (V t)
    choose e he het using fun j => Submodule.eq_top_iff'.1 hW (b.dualBasis j)
    choose g hg using fun i => hsurj t (b i)
    let M : B → Matrix (Fin (Module.finrank ℂ (V t))) (Fin (Module.finrank ℂ (V t))) ℂ :=
      fun u i j => e j u (r u (g i))
    have hMt : M t = 1 := by
      ext i j
      simp [M, hg, show e j t = _ from het j, Matrix.one_apply, Finsupp.single_apply]
    filter_upwards [(((continuous_id.matrix_det).continuousAt).comp
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => he j (g i)) :
        ContinuousAt (fun u => (M u).det) t).eventually_ne (show (M t).det ≠ 0 by simp [hMt])] with u hu
    simpa using (LinearIndependent.of_comp (LinearMap.pi fun j => e j u)
      (Matrix.linearIndependent_rows_of_det_ne_zero hu) : LinearIndependent ℂ fun i => r u (g i)).fintype_card_le_finrank
  refine ⟨part1, fun hup t u => ?_⟩
  exact (IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => by
    filter_upwards [part1 x, hup x] with y h1 h2
    exact le_antisymm h2 h1).apply_eq_of_preconnectedSpace t u
