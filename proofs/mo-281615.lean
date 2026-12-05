import OMAStatements.S_mo_281615
open OMA.S_mo_281615
open scoped unitInterval
namespace OMAAux_S_mo_281615
open scoped unitInterval
theorem main_aux :
    ∀ (V Z : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [TopologicalSpace Z] [TotallyDisconnectedSpace Z],
    IsOpenMap (fun p : C(I, V × Z) =>
      (⟨endpoints p, Set.mem_range_self p⟩ : Set.range (endpoints (X := V × Z))))  := by
  intro V Z _ _ _ _ W hW
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨p, hp, hpx⟩
  have hconst : ∀ (q : C(I, V × Z)) (t : I), (q t).2 = (q 0).2 := by
    intro q t
    have : IsPreconnected (Set.range fun t => (q t).2) :=
      isPreconnected_range (continuous_snd.comp q.continuous)
    exact this.subsingleton ⟨t, rfl⟩ ⟨0, rfl⟩
  let Φ : (V × Z) × (V × Z) → C(I, V × Z) := fun y =>
    ⟨fun t => ((p t).1 + (1 - (t : ℝ)) • (y.1.1 - (p 0).1) + (t : ℝ) • (y.2.1 - (p 1).1), y.1.2),
      by fun_prop⟩
  have hΦ : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry Φ ?_
    change Continuous fun z : ((V × Z) × (V × Z)) × I =>
      ((p z.2).1 + (1 - (z.2 : ℝ)) • (z.1.1.1 - (p 0).1) + (z.2 : ℝ) • (z.1.2.1 - (p 1).1), z.1.1.2)
    fun_prop
  refine ⟨{r | Φ r.1 ∈ W}, ?_, hW.preimage (hΦ.comp continuous_subtype_val), ?_⟩
  · intro r hr
    refine ⟨Φ r.1, hr, Subtype.ext ?_⟩
    obtain ⟨q, hq⟩ := r.2
    have hz : r.1.1.2 = r.1.2.2 := by
      rw [← hq]
      exact (hconst q 1).symm
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ hz)
    · change (p 0).1 + (1 - (0 : ℝ)) • (r.1.1.1 - (p 0).1) + (0 : ℝ) • (r.1.2.1 - (p 1).1) = r.1.1.1
      rw [sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel]
    · change (p 1).1 + (1 - (1 : ℝ)) • (r.1.1.1 - (p 0).1) + (1 : ℝ) • (r.1.2.1 - (p 1).1) = r.1.2.1
      rw [sub_self, zero_smul, add_zero, one_smul, add_sub_cancel]
  · have hx : x.1 = (p 0, p 1) := by
      rw [← hpx]
      rfl
    change Φ x.1 ∈ W
    have : Φ x.1 = p := by
      ext1 t
      change ((p t).1 + (1 - (t : ℝ)) • (x.1.1.1 - (p 0).1) + (t : ℝ) • (x.1.2.1 - (p 1).1), x.1.1.2)
        = p t
      rw [hx]
      refine Prod.ext ?_ (hconst p t).symm
      simp
    rwa [this]
end OMAAux_S_mo_281615

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by exact @OMAAux_S_mo_281615.main_aux
