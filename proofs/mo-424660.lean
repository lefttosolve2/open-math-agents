import OMAStatements.S_mo_424660

open OMA.S_mo_424660 BoundedContinuousFunction Set

namespace OMA.X_mo_424660

lemma norm_evaluation {X : Type*} [TopologicalSpace X] (x : X) :
    ‖(evalCLM ℝ x : StrongDual ℝ (X →ᵇ ℝ))‖ = 1 := by
  let g : StrongDual ℝ (X →ᵇ ℝ) := evalCLM ℝ x
  letI : Nonempty X := ⟨x⟩
  apply le_antisymm
  · exact g.opNorm_le_bound zero_le_one fun f => by
      simpa only [g,evalCLM_apply,one_mul] using f.norm_coe_le_norm x
  · have h := g.le_opNorm (const X (1:ℝ))
    simpa [g,norm_const_eq] using h

end OMA.X_mo_424660

open OMA.X_mo_424660

namespace OMA.X_mo_424660

theorem extend {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B]
    (i : A →ₗᵢ[ℝ] B) (l : StrongDual ℝ A) :
    ∃ L : StrongDual ℝ B, (∀ a, L (i a) = l a) ∧ ‖L‖ = ‖l‖ := by
  let E := i.equivRange
  let l' := l.comp (E.symm : i.range →L[ℝ] A)
  obtain ⟨L,hL,hn⟩ := exists_extension_norm_eq i.range l'
  refine ⟨L,?_ ,?_⟩
  · intro a
    have h := hL (E a)
    change L (i a) = l (E.symm (E a)) at h
    rwa [E.symm_apply_apply] at h
  · rw [hn]
    exact l.opNorm_comp_linearIsometryEquiv E.symm

end OMA.X_mo_424660

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by
  constructor
  · intro X Y _ _ e he l
    let f := compContinuousCLM ℝ ℝ e
    let i : (X →ᵇ ℝ) →ₗᵢ[ℝ] (Y →ᵇ ℝ) :=
      ⟨f.toLinearMap,fun p => by
        apply le_antisymm (norm_compContinuous_le p e)
        apply (BoundedContinuousFunction.norm_le (norm_nonneg (p.compContinuous e))).mpr
        intro x
        obtain ⟨y,rfl⟩ := he.2 x
        exact (p.compContinuous e).norm_coe_le_norm y⟩
    exact extend i l
  · let l : StrongDual ℝ (CoarseReal →ᵇ ℝ) := evalCLM ℝ (forgetTopology 0)
    let L₀ : StrongDual ℝ (ℝ →ᵇ ℝ) := evalCLM ℝ 0
    let L₁ : StrongDual ℝ (ℝ →ᵇ ℝ) := evalCLM ℝ 1
    refine ⟨l,L₀,L₁,?_,?_,(norm_evaluation _).trans (norm_evaluation _).symm,
      (norm_evaluation _).trans (norm_evaluation _).symm⟩
    · let F : C(ℝ,ℝ) := ⟨fun x => max 0 (min x 1),by fun_prop⟩
      let p : ℝ →ᵇ ℝ := mkOfBound F 1 (fun x y => by
        change dist (max 0 (min x 1)) (max 0 (min y 1)) ≤ 1
        rw [Real.dist_eq, abs_le]
        have h (t : ℝ) : 0 ≤ max 0 (min t 1) ∧ max 0 (min t 1) ≤ 1 :=
          ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
        constructor <;> linarith [(h x).1,(h x).2,(h y).1,(h y).2])
      intro he
      have h := congrArg (fun g : StrongDual ℝ (ℝ →ᵇ ℝ) => g p) he
      change max 0 (min (0:ℝ) 1) = max 0 (min (1:ℝ) 1) at h
      norm_num at h
    · intro p
      refine ⟨rfl,?_⟩
      change p (forgetTopology 1) = p (forgetTopology 0)
      by_contra hn
      let U := p ⁻¹' ({p (forgetTopology 0)}ᶜ : Set ℝ)
      have hopen : IsOpen U := isOpen_compl_singleton.preimage p.continuous
      rcases (IndiscreteTopology.isOpen_iff U).mp hopen with h|h
      · have he : forgetTopology 1 ∈ U := by simpa [U] using hn
        simp [h] at he
      · have he : forgetTopology 0 ∈ U := h.symm ▸ mem_univ _
        simpa [U] using he
