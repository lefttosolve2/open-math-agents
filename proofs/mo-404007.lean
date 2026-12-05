import OMAStatements.S_mo_404007
open OMA.S_mo_404007
open Filter Topology
namespace OMAAux_S_mo_404007

theorem main_aux : ∀ {B : Type*} [TopologicalSpace B] [PreconnectedSpace B]
 (V : B → Type*) [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)] [∀ t, FiniteDimensional ℂ (V t)]
 (G : Type*) [AddCommGroup G] [Module ℂ G] (r : ∀ t, G →ₗ[ℂ] V t),
 (∀ t, Function.Surjective (r t)) →
 (∀ t (v : V t), v ≠ 0 → ∃ e : ∀ u, V u →ₗ[ℂ] ℂ, e t v ≠ 0 ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t) →
 (∀ t, ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V t) ≤ Module.finrank ℂ (V u)) ∧
 ((∀ t, ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V u) ≤ Module.finrank ℂ (V t)) → ∀ t u, Module.finrank ℂ (V t) = Module.finrank ℂ (V u))  := by
  intro B _ _ V _ _ _ G _ _ r hr hsep
  have lower : ∀ t, ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V t) ≤ Module.finrank ℂ (V u) := by
    intro t
    obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (Module.Dual ℂ (V t)), ∀ φ, φ ∈ W ↔
        ∃ e : ∀ u, V u →ₗ[ℂ] ℂ, e t = φ ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t := by
      refine ⟨{ carrier := {φ | ∃ e : ∀ u, V u →ₗ[ℂ] ℂ, e t = φ ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t}
                add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun _ => Iff.rfl⟩
      · rintro _ _ ⟨e, rfl, he⟩ ⟨f, rfl, hf⟩
        exact ⟨fun u => e u + f u, rfl, fun g => (he g).add (hf g)⟩
      · exact ⟨fun _ => 0, rfl, fun _ => continuousAt_const⟩
      · rintro c _ ⟨e, rfl, he⟩
        exact ⟨fun u => c • e u, rfl, fun g => (he g).const_smul c⟩
    have htop : W = ⊤ := by
      have h1 : W.dualCoannihilator = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        by_contra h
        obtain ⟨e, hev, he⟩ := hsep t v h
        exact hev (Submodule.mem_dualCoannihilator _ |>.mp hv (e t) ((hW _).mpr ⟨e, rfl, he⟩))
      have := congrArg Submodule.dualAnnihilator h1
      rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
    obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank ℂ (V t) := ⟨_, rfl⟩
    obtain ⟨b, -⟩ : ∃ b : Module.Basis (Fin n) ℂ (V t), True :=
      ⟨(Module.finBasis ℂ (V t)).reindex (finCongr hn.symm), trivial⟩
    have hg : ∀ i, ∃ g, r t g = b i := fun i => hr t (b i)
    choose g hg using hg
    have he : ∀ j, ∃ e : ∀ u, V u →ₗ[ℂ] ℂ, e t = b.coord j ∧ ∀ g, ContinuousAt (fun u => e u (r u g)) t :=
      fun j => (hW _).mp (htop ▸ Submodule.mem_top)
    choose e het hec using he
    obtain ⟨M, hM⟩ : ∃ M : B → Matrix (Fin n) (Fin n) ℂ, ∀ u j i, M u j i = e j u (r u (g i)) :=
      ⟨fun u => Matrix.of fun j i => e j u (r u (g i)), fun _ _ _ => rfl⟩
    have hMt : M t = 1 := by
      ext j i
      rw [hM, het, hg, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    have hMc : ContinuousAt M t := by
      refine continuousAt_pi.mpr (fun j => continuousAt_pi.mpr (fun i => ?_))
      simp only [hM]
      exact hec j (g i)
    have hdet : ContinuousAt (fun u => (M u).det) t :=
      (Continuous.matrix_det continuous_id).continuousAt.comp hMc
    have hne : ∀ᶠ u in 𝓝 t, (M u).det ≠ 0 :=
      hdet.eventually_ne (by rw [hMt, Matrix.det_one]; exact one_ne_zero)
    refine hne.mono (fun u hu => ?_)
    have hli : LinearIndependent ℂ (fun i => r u (g i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h1 : (M u).mulVec c = 0 := by
        funext j
        have h2 := congrArg (e j u) hc
        rw [map_sum, map_zero] at h2
        simp only [map_smul, smul_eq_mul] at h2
        simp only [Matrix.mulVec, dotProduct, hM, Pi.zero_apply]
        rw [← h2]
        exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hu h1) i
    have := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, hn] at this
  refine ⟨lower, fun upper t u => ?_⟩
  have hlc : IsLocallyConstant (fun t => Module.finrank ℂ (V t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    filter_upwards [lower s, upper s] with x h1 h2
    exact le_antisymm h2 h1
  exact hlc.apply_eq_of_preconnectedSpace t u
end OMAAux_S_mo_404007

theorem OMA.solution : type_of% @OMA.S_mo_404007.main := by exact @OMAAux_S_mo_404007.main_aux
