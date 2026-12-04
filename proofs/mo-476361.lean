import OMAStatements.S_mo_476361

namespace OMA.Sol476361

open NormedSpace

theorem reflexive (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (inclusionInDoubleDual ℝ H) := by
  intro φ
  let ψ : StrongDual ℝ H := LinearMap.mkContinuous
    { toFun := fun x => φ (InnerProductSpace.toDual ℝ H x)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp } ‖φ‖ (fun x => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖φ (InnerProductSpace.toDual ℝ H x)‖ ≤ ‖φ‖ * ‖InnerProductSpace.toDual ℝ H x‖ :=
              φ.le_opNorm _
          _ = ‖φ‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map])
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ψ, ?_⟩
  ext g
  obtain ⟨z, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective g
  rw [dual_def, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  rfl

end OMA.Sol476361

open MeasureTheory NormedSpace Filter Topology OMA.Sol476361 in
theorem OMA.solution : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hY hconv
  set K : Set (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) := {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} with hK
  have hKc : IsClosed K := by
    apply isClosed_of_closure_subset
    intro f hf
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hf
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u f).mp hlim
    have hm := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (fun n => Lp.aestronglyMeasurable (u n)) (Lp.aestronglyMeasurable f) h1
    obtain ⟨ns, -, hae⟩ := hm.exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ n, u n x ∈ Y := ae_all_iff.mpr (fun n => hu n)
    filter_upwards [hae, hall] with x hx hxall
    exact hY.isClosed.mem_of_tendsto hx (Eventually.of_forall (fun i => hxall (ns i)))
  have hKconv : Convex ℝ K := by
    intro f hf g hg a b ha hb hab
    show ∀ᵐ x ∂μ, (a • f + b • g) x ∈ Y
    filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
      with x hfx hgx h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply]
    exact hconv hfx hgx ha hb hab
  have hKb : Bornology.IsBounded K := by
    obtain ⟨C, hC⟩ := hY.isBounded.exists_norm_le
    rw [isBounded_iff_forall_norm_le]
    exact ⟨_, fun f hf => Lp.norm_le_of_ae_bound (le_max_right C 0)
      ((show ∀ᵐ x ∂μ, f x ∈ Y from hf).mono fun x hx => (hC _ hx).trans (le_max_left _ _))⟩
  have hsurj := reflexive (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)
  have hJx : ∀ x : (Lp (EuclideanSpace ℝ (Fin p)) 2 μ), WeakDual.toStrongDual (inclusionInDoubleDualWeak ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) x)) =
      inclusionInDoubleDual ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) x := by
    intro x; ext f; rfl
  have hrange : ∀ φ : WeakDual ℝ (StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)), φ ∈ Set.range (inclusionInDoubleDualWeak ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)) := by
    intro φ
    obtain ⟨x, hx⟩ := hsurj (WeakDual.toStrongDual φ)
    refine ⟨toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) x, ?_⟩
    apply WeakDual.toStrongDual.injective
    rw [hJx, hx]
  have hcomp := isCompact_closure_of_isBounded ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) '' K)
    (by rw [Set.preimage_image_eq K (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)).injective]; exact hKb)
    (fun φ _ => hrange φ)
  rw [← hKconv.toWeakSpace_closure ℝ, hKc.closure_eq] at hcomp
  exact hcomp
