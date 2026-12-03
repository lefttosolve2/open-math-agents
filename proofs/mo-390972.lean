import OMAStatements.S_mo_390972

open Set Filter TopologicalSpace Topology

namespace D8Hyperspace
open OMA.S_mo_390972

theorem injective_coinduced {A B : Type*} [t : TopologicalSpace A]
    (f : A → B) (hf : Function.Injective f) :
    @IsInducing A B t (TopologicalSpace.coinduced f t) f := by
  letI : TopologicalSpace B := TopologicalSpace.coinduced f t
  refine { eq_induced := ?_ }
  apply TopologicalSpace.ext_iff.mpr
  intro U
  rw [isOpen_induced_iff]
  constructor
  · intro hU
    refine ⟨f '' U, ?_, preimage_image_eq U hf⟩
    change IsOpen (f ⁻¹' (f '' U))
    simpa only [preimage_image_eq U hf] using hU
  · rintro ⟨V, hV, rfl⟩
    exact hV

theorem complementIndicator_injective (X : Type*) [MetricSpace X] :
    Function.Injective (complementIndicator (X := X)) := by
  intro K L h
  apply Compacts.ext
  ext x
  have hx : (x ∉ (K : Set X)) = (x ∉ (L : Set X)) := congrArg (fun f : C(X, Prop) => f x) h
  exact not_iff_not.mp (Iff.of_eq hx)

theorem whole (X : Type*) [MetricSpace X] :
    ∃ τ : TopologicalSpace C(X, Prop), ∀ (K : ℕ → Compacts X) (L : Compacts X),
      Tendsto (fun n => complementIndicator (K n)) atTop (@nhds _ τ (complementIndicator L)) ↔
        Tendsto (fun n => Metric.hausdorffEDist (K n : Set X) (L : Set X)) atTop (𝓝 0) := by
  let τ := TopologicalSpace.coinduced (complementIndicator (X := X)) inferInstance
  refine ⟨τ, ?_⟩
  letI : TopologicalSpace C(X, Prop) := τ
  intro K L
  have hf := injective_coinduced (complementIndicator (X := X)) (complementIndicator_injective X)
  exact (hf.tendsto_nhds_iff (f := K) (l := atTop) (y := L)).symm.trans
    (tendsto_iff_edist_tendsto_0 (f := K) (y := L))

end D8Hyperspace

theorem OMA.solution : type_of% @OMA.S_mo_390972.main := D8Hyperspace.whole
