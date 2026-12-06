import OMAStatements.S_arxiv_1911_03569

-- Problem: arxiv-1911.03569 (statement written in this run, statements/arxiv-1911.03569.lean)
-- Credit: @julianibarz

namespace OMA.CircuitSupport

open OMA.S_arxiv_1911_03569

variable {k E : Type*} [Field k] [Fintype E]

lemma mem_support {v : E → k} {e : E} : e ∈ coordinateSupport v ↔ v e ≠ 0 := by
  classical
  simp [coordinateSupport]

lemma circuit_support {V : Submodule k (E → k)} {S : Finset E}
    (h : circuit V S) : ∃ v ∈ V, S = coordinateSupport v := by
  obtain ⟨⟨v, hv, hne, hsub⟩, hmin⟩ := h
  refine ⟨v, hv, ?_⟩
  by_contra hneq
  exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hneq⟩)
    ⟨v, hv, hne, Finset.Subset.refl _⟩

lemma exists_circuit (V : Submodule k (E → k)) (e : E) (S : Finset E) :
    ∀ v ∈ V, e ∈ coordinateSupport v → coordinateSupport v ⊆ S →
      ∃ C : Finset E, circuit V C ∧ e ∈ C ∧ C ⊆ S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro v hv he hsub
    have hvne : v ≠ 0 := by
      intro h
      exact mem_support.mp he (congrFun h e)
    by_cases hmin : ∀ T ⊂ S, ¬ dependent V T
    · exact ⟨S, ⟨⟨v, hv, hvne, hsub⟩, hmin⟩, hsub he, Finset.Subset.refl _⟩
    · push Not at hmin
      obtain ⟨T, hTS, w, hw, hwne, hwsub⟩ := hmin
      by_cases hew : e ∈ coordinateSupport w
      · obtain ⟨C, hC, heC, hCT⟩ := ih T hTS w hw hew hwsub
        exact ⟨C, hC, heC, hCT.trans hTS.le⟩
      · have hwe : w e = 0 := not_not.mp (mt mem_support.mpr hew)
        have hne : ∃ f, w f ≠ 0 := by
          by_contra! hall
          exact hwne (funext hall)
        obtain ⟨f, hwf⟩ := hne
        let u := w f • v - v f • w
        have hu : u ∈ V := V.sub_mem (V.smul_mem _ hv) (V.smul_mem _ hw)
        have heu : e ∈ coordinateSupport u := by
          apply mem_support.mpr
          change w f * v e - v f * w e ≠ 0
          simpa [hwe] using mul_ne_zero hwf (mem_support.mp he)
        have huf : f ∉ coordinateSupport u := by
          intro hf
          apply mem_support.mp hf
          change w f * v f - v f * w f = 0
          rw [mul_comm (w f), sub_self]
        have husub : coordinateSupport u ⊆ S := by
          intro i hi
          by_contra his
          have hvi : v i = 0 := not_not.mp (fun hn => his (hsub (mem_support.mpr hn)))
          have hwi : w i = 0 :=
            not_not.mp (fun hn => his (hTS.le (hwsub (mem_support.mpr hn))))
          apply mem_support.mp hi
          change w f * v i - v f * w i = 0
          simp [hvi, hwi]
        have huS : coordinateSupport u ⊂ S :=
          (Finset.ssubset_iff_of_subset husub).mpr ⟨f, hTS.le (hwsub (mem_support.mpr hwf)), huf⟩
        obtain ⟨C, hC, heC, hCu⟩ := ih _ huS u hu heu (Finset.Subset.refl _)
        exact ⟨C, hC, heC, hCu.trans husub⟩

lemma cycle_support [Infinite k] (V : Submodule k (E → k)) (S : Finset E)
    (h : ∀ e ∈ S, ∃ C : Finset E, circuit V C ∧ e ∈ C ∧ C ⊆ S) :
    ∃ v ∈ V, coordinateSupport v = S := by
  classical
  let W : Submodule k (E → k) :=
    { carrier := {v | v ∈ V ∧ ∀ e ∉ S, v e = 0}
      zero_mem' := ⟨V.zero_mem, fun _ _ => rfl⟩
      add_mem' := fun ha hb =>
        ⟨V.add_mem ha.1 hb.1, fun e he => by
          simp [Pi.add_apply, ha.2 e he, hb.2 e he]⟩
      smul_mem' := fun c _ ha =>
        ⟨V.smul_mem c ha.1, fun e he => by
          simp [Pi.smul_apply, ha.2 e he]⟩ }
  let f (e : S) : Module.Dual k (E → k) := LinearMap.proj (e : E)
  have hwitness (e : S) : ∃ w ∈ W, f e w ≠ 0 := by
    obtain ⟨C, hC, heC, hCS⟩ := h e e.property
    obtain ⟨w, hwV, rfl⟩ := circuit_support hC
    refine ⟨w, ⟨hwV, ?_⟩, ?_⟩
    · intro i hi
      have hnot : i ∉ coordinateSupport w := fun hm => hi (hCS hm)
      exact not_not.mp (mt mem_support.mpr hnot)
    · change w e ≠ 0
      exact mem_support.mp heC
  obtain ⟨v, hv, hnonzero⟩ :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W f hwitness
  change v ∈ V ∧ (∀ e ∉ S, v e = 0) at hv
  refine ⟨v, hv.1, Finset.ext fun e => ?_⟩
  rw [mem_support]
  exact ⟨fun hn => by_contra fun he => hn (hv.2 e he), fun he => hnonzero ⟨e, he⟩⟩

end OMA.CircuitSupport

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03569.main := by
  intro k E _ _ V
  refine ⟨fun _ => OMA.CircuitSupport.circuit_support, ?_, ?_⟩
  · intro v hv e he
    exact OMA.CircuitSupport.exists_circuit V e _ v hv he (Finset.Subset.refl _)
  · intro hInfinite S hS
    exact OMA.CircuitSupport.cycle_support V S hS
