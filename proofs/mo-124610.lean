import OMAStatements.S_mo_124610
import Mathlib

open Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_124610.main := by
  intro 𝕜 _ H X _ _ _ _ _ _ _ _ f hf F g
  constructor
  · rintro ⟨d, hd, hiso⟩
    have hge := @Isometry.isEmbedding H F _ d.toPseudoMetricSpace.toPseudoEMetricSpace g hiso
    have hge' : @IsEmbedding H F _ (TopologicalSpace.induced Subtype.val inferInstance) g := hd ▸ hge
    have hcomp : @IsComplete F d.toPseudoMetricSpace.toUniformSpace (range g) := by
      letI := d
      exact hiso.isUniformInducing.isComplete_range
    have hclosed := @IsComplete.isClosed F d.toPseudoMetricSpace.toUniformSpace _ _ hcomp
    have hclosed' : @IsClosed F (TopologicalSpace.induced Subtype.val inferInstance) (range g) :=
      hd ▸ hclosed
    refine ⟨IsEmbedding.subtypeVal.comp hge', ?_⟩
    obtain ⟨C, hC, hCeq⟩ := isClosed_induced_iff.mp hclosed'
    have hfC : range f ⊆ C := by
      rintro _ ⟨x, rfl⟩
      have : g x ∈ Subtype.val ⁻¹' C := by rw [hCeq]; exact ⟨x, rfl⟩
      exact this
    refine closure_subset_iff_isClosed.mp ?_
    intro y hy
    have hyC : y ∈ C := closure_minimal hfC hC hy
    have : (⟨y, hy⟩ : F) ∈ Subtype.val ⁻¹' C := hyC
    rw [hCeq] at this
    obtain ⟨x, hx⟩ := this
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨hemb, hcl⟩
    have hginj : Function.Injective g := fun a b h => hf (congrArg Subtype.val h)
    have hgsurj : Function.Surjective g := by
      rintro ⟨y, hy⟩
      rw [hcl.closure_eq] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩
    let e : H ≃ F := Equiv.ofBijective g ⟨hginj, hgsurj⟩
    have hgind : IsInducing g := by
      have : IsInducing (Subtype.val ∘ g) := hemb.isInducing
      exact (IsInducing.subtypeVal.of_comp_iff).mp this
    refine ⟨MetricSpace.induced e.symm e.symm.injective inferInstance, ?_, ?_⟩
    · change TopologicalSpace.induced e.symm _ = _
      refine (congrArg (TopologicalSpace.induced e.symm) hgind.eq_induced).trans ?_
      rw [induced_compose]
      have : g ∘ e.symm = id := funext fun y => e.apply_symm_apply y
      rw [this, induced_id]
      rfl
    · intro x y
      change edist (e.symm (g x)) (e.symm (g y)) = edist x y
      rw [show e.symm (g x) = x from e.symm_apply_apply x, show e.symm (g y) = y from e.symm_apply_apply y]

