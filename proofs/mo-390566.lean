import OMAStatements.S_mo_390566

namespace OMA.S_mo_390566

theorem topLength_congr' {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    topLength (P := P) = topLength (P := Q) := by
  unfold topLength
  congr 1; funext n
  exact iSup_congr_Prop
    ⟨fun ⟨f⟩ => ⟨f.trans e.toOrderEmbedding⟩, fun ⟨f⟩ => ⟨f.trans e.symm.toOrderEmbedding⟩⟩
    (fun _ => rfl)

end OMA.S_mo_390566

open OMA.S_mo_390566 in
theorem OMA.solution : type_of% @OMA.S_mo_390566.main := by
  intro G E V S _ _ _ _ _ _ _ _ _ _ _ _ _ _ r s j hinj hjc hrc hint _ A hAc hA1 hA2 hA3 hA4
  have hrg : ∀ g, Continuous (r g) := fun g =>
    hrc.comp (Continuous.prodMk continuous_const continuous_id)
  let pre : ClosedInv r → ClosedInv s := fun U =>
    ⟨U.1.comap j, U.2.1.preimage hjc, fun g x hx => by
      simp only [Submodule.mem_comap, hint] at hx ⊢; exact U.2.2 g _ hx⟩
  let cl : ClosedInv s → ClosedInv r := fun W =>
    ⟨(W.1.map j).topologicalClosure, by
      rw [Submodule.topologicalClosure_coe]; exact isClosed_closure, fun g x hx => by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Submodule.map_coe] at hx ⊢
      refine map_mem_closure (hrg g) hx ?_
      rintro y ⟨w, hw, rfl⟩
      exact ⟨s g w, W.2.2 g w hw, hint g w⟩⟩
  have hpc : ∀ W, pre (cl W) = W := by
    intro W
    apply Subtype.ext
    ext x
    show j x ∈ (W.1.map j).topologicalClosure ↔ x ∈ W.1
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Submodule.map_coe]
    constructor
    · intro hx
      refine W.2.1.mem_of_tendsto (hA2 x) (Filter.Eventually.of_forall fun n => ?_)
      have h1 : A n (j x) ∈ closure (A n '' (j '' (W.1 : Set S))) :=
        map_mem_closure (hAc n) hx (Set.mapsTo_image _ _)
      refine closure_minimal ?_ W.2.1 h1
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine closure_minimal ?_ W.2.1 (hA4 n w)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, rfl⟩
      exact W.2.2 g w hw
    · intro hx; exact subset_closure ⟨x, hx, rfl⟩
  have hcp : ∀ U, cl (pre U) = U := by
    intro U
    apply Subtype.ext
    ext x
    show x ∈ ((U.1.comap j).map j).topologicalClosure ↔ x ∈ U.1
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Submodule.map_coe,
      Submodule.comap_coe]
    constructor
    · intro hx; exact closure_minimal (Set.image_preimage_subset _ _) U.2.1 hx
    · intro hx
      refine mem_closure_of_tendsto (hA1 x) (Filter.Eventually.of_forall fun n => ?_)
      refine ⟨A n x, ?_, rfl⟩
      show j (A n x) ∈ (U.1 : Set V)
      refine closure_minimal ?_ U.2.1 (hA3 n x)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, rfl⟩
      exact U.2.2 g x hx
  let e : ClosedInv r ≃ ClosedInv s := ⟨pre, cl, hcp, hpc⟩
  have hm1 : Monotone e := by
    intro U U' h
    exact Submodule.comap_mono (f := j) (show U.1 ≤ U'.1 from h)
  have hm2 : Monotone e.symm := by
    intro W W' h
    show (W.1.map j).topologicalClosure ≤ (W'.1.map j).topologicalClosure
    exact Submodule.topologicalClosure_mono (Submodule.map_mono (show W.1 ≤ W'.1 from h))
  exact topLength_congr' (e.toOrderIso hm1 hm2)
