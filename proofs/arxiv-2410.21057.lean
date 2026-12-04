import OMAStatements.S_arxiv_2410_21057
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057.main := by
  intro P N _ _ _ _ _ _ _ _ γP γM h1 h2 F
  have memF : ∀ x : P × N, x ∈ F ↔ (-(γM x.2) = x.1 ∧ γP x.1 = x.2) := by
    intro x
    show _ = (0 : P × N) ↔ _
    simp only [LinearMap.sub_apply, LinearMap.prod_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, LinearMap.id_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_eq_zero,
      Function.prod]
    rfl
  have e1 : (F : Set (P × N)) = {x | x.2 = γP x.1} := by
    ext x
    simp only [SetLike.mem_coe, memF, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h⟩; exact h.symm
    · intro h; refine ⟨?_, h.symm⟩; rw [h, h1, neg_neg]
  have e2 : (F : Set (P × N)) = {x | x.1 = -(γM x.2)} := by
    ext x
    simp only [SetLike.mem_coe, memF, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, _⟩; exact h.symm
    · intro h; refine ⟨h.symm, ?_⟩; rw [h, map_neg, h2, neg_neg]
  refine ⟨e1, e2, ?_⟩
  have hF1 : ∀ x : F, x.val.2 = γP x.val.1 := fun x => ((memF x.val).mp x.prop).2.symm
  have hF2 : ∀ x : F, x.val.1 = -(γM x.val.2) := fun x => ((memF x.val).mp x.prop).1.symm
  have inP : ∀ p : P, (p, γP p) ∈ F := fun p => (memF _).mpr ⟨by simp [h1], rfl⟩
  have inN : ∀ y : N, (-(γM y), y) ∈ F := fun y => (memF _).mpr ⟨rfl, by simp [h2]⟩
  let ePlus : F ≃ₗ[ℝ] P :=
    { toFun := fun x => x.val.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨(p, γP p), inP p⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (hF1 x).symm)
      right_inv := fun p => rfl }
  let eMinus : F ≃ₗ[ℝ] N :=
    { toFun := fun x => x.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(-(γM y), y), inN y⟩
      left_inv := fun x => Subtype.ext (Prod.ext (hF2 x).symm rfl)
      right_inv := fun y => rfl }
  exact ⟨ePlus, eMinus, fun _ => rfl, fun _ => rfl⟩
