import OMAStatements.S_mo_404007
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_404007.main := by
  intro B _ _ V _ _ _ G _ _ r hsurj hprobe
  have part1 : ∀ t, ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V t) ≤ Module.finrank ℂ (V u) := by
    intro t
    -- the submodule of values at t of admissible probe families
    let W : Submodule ℂ (Module.Dual ℂ (V t)) :=
      { carrier := {φ | ∃ e : ∀ u, V u →ₗ[ℂ] ℂ,
          e t = φ ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t}
        zero_mem' := ⟨fun _ => 0, rfl, fun g => by simpa using continuousAt_const⟩
        add_mem' := by
          rintro φ ψ ⟨e, rfl, he⟩ ⟨e', rfl, he'⟩
          exact ⟨fun u => e u + e' u, rfl, fun g => by
            simp only [LinearMap.add_apply]
            exact (he g).add (he' g)⟩
        smul_mem' := by
          rintro c φ ⟨e, rfl, he⟩
          exact ⟨fun u => c • e u, rfl, fun g => by
            simp only [LinearMap.smul_apply]
            exact (he g).const_smul c⟩ }
    have hW : W = ⊤ := by
      have h1 : W.dualCoannihilator = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        by_contra hne
        obtain ⟨e, he1, he2⟩ := hprobe t v hne
        apply he1
        rw [Submodule.mem_dualCoannihilator] at hv
        exact hv (e t) ⟨e, rfl, he2⟩
      have h2 := Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)
      rw [h1] at h2
      rw [← h2]
      simp
    let b := Module.finBasis ℂ (V t)
    have hcoord : ∀ i, ∃ e : ∀ u, V u →ₗ[ℂ] ℂ,
        e t = b.coord i ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t := by
      intro i
      have hmem : b.coord i ∈ W := by rw [hW]; trivial
      exact hmem
    choose e he1 he2 using hcoord
    choose g hg using fun j => hsurj t (b j)
    let M : B → Matrix (Fin (Module.finrank ℂ (V t))) (Fin (Module.finrank ℂ (V t))) ℂ :=
      fun u => Matrix.of fun i j => e i u (r u (g j))
    have hMt : M t = 1 := by
      ext i j
      simp only [M, Matrix.of_apply, he1, hg, Module.Basis.coord_apply, Module.Basis.repr_self,
        Matrix.one_apply]
      rw [Finsupp.single_apply]
      simp [eq_comm]
    have hcont : ContinuousAt (fun u => (M u).det) t := by
      have hM : ContinuousAt M t := by
        refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
        exact he2 i (g j)
      exact (Continuous.matrix_det continuous_id).continuousAt.comp hM
    have hne : ∀ᶠ u in 𝓝 t, (M u).det ≠ 0 := by
      apply hcont.eventually_ne
      simp [hMt]
    filter_upwards [hne] with u hu
    have hli : LinearIndependent ℂ (fun j => r u (g j)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmv : (M u).mulVec c = 0 := by
        ext i
        have h := congrArg (e i u) hc
        simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
        rw [← h]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hu hmv
      intro j
      exact congrFun hc0 j
    have hcard := hli.fintype_card_le_finrank
    simpa using hcard
  refine ⟨part1, fun hup t u => ?_⟩
  have hlc : IsLocallyConstant (fun t => Module.finrank ℂ (V t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [part1 x, hup x] with y h1 h2
    exact le_antisymm h2 h1
  exact hlc.apply_eq_of_preconnectedSpace t u
