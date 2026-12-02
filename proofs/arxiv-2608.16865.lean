import OMAStatements.S_arxiv_2608_16865

-- Problem: Unitary Yang--Baxter Operators: Towards a Classification
-- Upstream: formal-conjectures statements/arxiv-2608.16865.lean:0 (declaration OMA.S_arxiv_2608_16865.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)

open TensorProduct

namespace Arxiv260816865

open OMA.S_arxiv_2608_16865

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

section box

variable (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)

theorem box_vv (a c : V) :
    boxSum R S (((a, 0) : V × W) ⊗ₜ[ℂ] ((c, 0) : V × W)) =
      TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) (R (a ⊗ₜ[ℂ] c)) := by
  simp [boxSum, Prod.mk_zero_zero]

theorem box_ww (b d : W) :
    boxSum R S (((0, b) : V × W) ⊗ₜ[ℂ] ((0, d) : V × W)) =
      TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) (S (b ⊗ₜ[ℂ] d)) := by
  simp [boxSum, Prod.mk_zero_zero]

theorem box_vw (a : V) (d : W) :
    boxSum R S (((a, 0) : V × W) ⊗ₜ[ℂ] ((0, d) : V × W)) =
      ((0, d) : V × W) ⊗ₜ[ℂ] ((a, 0) : V × W) := by
  simp [boxSum, Prod.mk_zero_zero]

theorem box_wv (b : W) (c : V) :
    boxSum R S (((0, b) : V × W) ⊗ₜ[ℂ] ((c, 0) : V × W)) =
      ((c, 0) : V × W) ⊗ₜ[ℂ] ((0, b) : V × W) := by
  simp [boxSum, Prod.mk_zero_zero]

theorem box_map_vv (t : V ⊗[ℂ] V) :
    boxSum R S (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) t) =
      TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) (R t) := by
  have h : boxSum R S ∘ₗ TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) =
      TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) ∘ₗ R := by
    apply TensorProduct.ext'
    intro a c
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.inl_apply]
    exact box_vv R S a c
  exact LinearMap.congr_fun h t

theorem box_map_ww (t : W ⊗[ℂ] W) :
    boxSum R S (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) t) =
      TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) (S t) := by
  have h : boxSum R S ∘ₗ TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) =
      TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) ∘ₗ S := by
    apply TensorProduct.ext'
    intro b d
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.inr_apply]
    exact box_ww R S b d
  exact LinearMap.congr_fun h t

/-- The embedding of the all-`V` summand of the triple tensor power. -/
noncomputable def JV : (V ⊗[ℂ] V) ⊗[ℂ] V →ₗ[ℂ] ((V × W) ⊗[ℂ] (V × W)) ⊗[ℂ] (V × W) :=
  TensorProduct.map (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W))
    (LinearMap.inl ℂ V W)

/-- The embedding of the all-`W` summand of the triple tensor power. -/
noncomputable def JW : (W ⊗[ℂ] W) ⊗[ℂ] W →ₗ[ℂ] ((V × W) ⊗[ℂ] (V × W)) ⊗[ℂ] (V × W) :=
  TensorProduct.map (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W))
    (LinearMap.inr ℂ V W)

theorem r12_JV (t : (V ⊗[ℂ] V) ⊗[ℂ] V) :
    R12 (boxSum R S) (JV t) = JV (W := W) (R12 R t) := by
  have h : R12 (boxSum R S) ∘ₗ JV = JV (W := W) ∘ₗ R12 R := by
    apply TensorProduct.ext_threefold
    intro a c e
    simp only [R12, JV, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.inl_apply, box_vv]
  exact LinearMap.congr_fun h t

theorem r23_JV (t : (V ⊗[ℂ] V) ⊗[ℂ] V) :
    R23 (boxSum R S) (JV t) = JV (W := W) (R23 R t) := by
  have h : R23 (boxSum R S) ∘ₗ JV = JV (W := W) ∘ₗ R23 R := by
    apply TensorProduct.ext_threefold
    intro a c e
    simp only [R23, JV, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.inl_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, box_vv]
    generalize R (c ⊗ₜ[ℂ] e) = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  exact LinearMap.congr_fun h t

theorem r12_JW (t : (W ⊗[ℂ] W) ⊗[ℂ] W) :
    R12 (boxSum R S) (JW t) = JW (V := V) (R12 S t) := by
  have h : R12 (boxSum R S) ∘ₗ JW = JW (V := V) ∘ₗ R12 S := by
    apply TensorProduct.ext_threefold
    intro a c e
    simp only [R12, JW, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.inr_apply, box_ww]
  exact LinearMap.congr_fun h t

theorem r23_JW (t : (W ⊗[ℂ] W) ⊗[ℂ] W) :
    R23 (boxSum R S) (JW t) = JW (V := V) (R23 S t) := by
  have h : R23 (boxSum R S) ∘ₗ JW = JW (V := V) ∘ₗ R23 S := by
    apply TensorProduct.ext_threefold
    intro a c e
    simp only [R23, JW, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.inr_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, box_ww]
    generalize S (c ⊗ₜ[ℂ] e) = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  exact LinearMap.congr_fun h t

theorem case_vvv (hR : IsYB R) (a c e : V) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
        ((((a, 0) : V × W) ⊗ₜ[ℂ] ((c, 0) : V × W)) ⊗ₜ[ℂ] ((e, 0) : V × W)) =
      (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
        ((((a, 0) : V × W) ⊗ₜ[ℂ] ((c, 0) : V × W)) ⊗ₜ[ℂ] ((e, 0) : V × W)) := by
  have hJ : (((a, 0) : V × W) ⊗ₜ[ℂ] ((c, 0) : V × W)) ⊗ₜ[ℂ] ((e, 0) : V × W) =
      JV (W := W) ((a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] e) := by
    simp [JV]
  rw [hJ]
  have h := LinearMap.congr_fun hR ((a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] e)
  simp only [LinearMap.comp_apply] at h ⊢
  rw [r12_JV, r23_JV, r12_JV, r23_JV, r12_JV, r23_JV, h]

theorem case_www (hS : IsYB S) (b d f : W) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
        ((((0, b) : V × W) ⊗ₜ[ℂ] ((0, d) : V × W)) ⊗ₜ[ℂ] ((0, f) : V × W)) =
      (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
        ((((0, b) : V × W) ⊗ₜ[ℂ] ((0, d) : V × W)) ⊗ₜ[ℂ] ((0, f) : V × W)) := by
  have hJ : (((0, b) : V × W) ⊗ₜ[ℂ] ((0, d) : V × W)) ⊗ₜ[ℂ] ((0, f) : V × W) =
      JW (V := V) ((b ⊗ₜ[ℂ] d) ⊗ₜ[ℂ] f) := by
    simp [JW]
  rw [hJ]
  have h := LinearMap.congr_fun hS ((b ⊗ₜ[ℂ] d) ⊗ₜ[ℂ] f)
  simp only [LinearMap.comp_apply] at h ⊢
  rw [r12_JW, r23_JW, r12_JW, r23_JW, r12_JW, r23_JW, h]

theorem case_vvw (a c : V) (w : W) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
        ((((a, 0) : V × W) ⊗ₜ[ℂ] ((c, 0) : V × W)) ⊗ₜ[ℂ] ((0, w) : V × W)) =
      (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
        ((((a, 0) : V × W) ⊗ₜ[ℂ] ((c, 0) : V × W)) ⊗ₜ[ℂ] ((0, w) : V × W)) := by
  simp only [R12, R23, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
    box_vv, box_ww, box_vw, box_wv]
  generalize R (a ⊗ₜ[ℂ] c) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [box_vv, box_ww, box_vw, box_wv, Prod.mk_zero_zero]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

theorem case_vwv (a : V) (w : W) (c : V) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
        ((((a, 0) : V × W) ⊗ₜ[ℂ] ((0, w) : V × W)) ⊗ₜ[ℂ] ((c, 0) : V × W)) =
      (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
        ((((a, 0) : V × W) ⊗ₜ[ℂ] ((0, w) : V × W)) ⊗ₜ[ℂ] ((c, 0) : V × W)) := by
  simp only [R12, R23, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
    box_vv, box_ww, box_vw, box_wv]
  generalize R (a ⊗ₜ[ℂ] c) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [box_vv, box_ww, box_vw, box_wv, Prod.mk_zero_zero]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

theorem case_wvv (w : W) (a c : V) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
        ((((0, w) : V × W) ⊗ₜ[ℂ] ((a, 0) : V × W)) ⊗ₜ[ℂ] ((c, 0) : V × W)) =
      (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
        ((((0, w) : V × W) ⊗ₜ[ℂ] ((a, 0) : V × W)) ⊗ₜ[ℂ] ((c, 0) : V × W)) := by
  simp only [R12, R23, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
    box_vv, box_ww, box_vw, box_wv]
  generalize R (a ⊗ₜ[ℂ] c) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [box_vv, box_ww, box_vw, box_wv, Prod.mk_zero_zero]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

theorem case_wwv (b d : W) (a : V) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
        ((((0, b) : V × W) ⊗ₜ[ℂ] ((0, d) : V × W)) ⊗ₜ[ℂ] ((a, 0) : V × W)) =
      (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
        ((((0, b) : V × W) ⊗ₜ[ℂ] ((0, d) : V × W)) ⊗ₜ[ℂ] ((a, 0) : V × W)) := by
  simp only [R12, R23, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
    box_vv, box_ww, box_vw, box_wv]
  generalize S (b ⊗ₜ[ℂ] d) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [box_vv, box_ww, box_vw, box_wv, Prod.mk_zero_zero]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

theorem case_wvw (b : W) (a : V) (d : W) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
        ((((0, b) : V × W) ⊗ₜ[ℂ] ((a, 0) : V × W)) ⊗ₜ[ℂ] ((0, d) : V × W)) =
      (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
        ((((0, b) : V × W) ⊗ₜ[ℂ] ((a, 0) : V × W)) ⊗ₜ[ℂ] ((0, d) : V × W)) := by
  simp only [R12, R23, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
    box_vv, box_ww, box_vw, box_wv]
  generalize S (b ⊗ₜ[ℂ] d) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [box_vv, box_ww, box_vw, box_wv, Prod.mk_zero_zero]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

theorem case_vww (a : V) (b d : W) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
        ((((a, 0) : V × W) ⊗ₜ[ℂ] ((0, b) : V × W)) ⊗ₜ[ℂ] ((0, d) : V × W)) =
      (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
        ((((a, 0) : V × W) ⊗ₜ[ℂ] ((0, b) : V × W)) ⊗ₜ[ℂ] ((0, d) : V × W)) := by
  simp only [R12, R23, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
    box_vv, box_ww, box_vw, box_wv]
  generalize S (b ⊗ₜ[ℂ] d) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [box_vv, box_ww, box_vw, box_wv, Prod.mk_zero_zero]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hx, hy]

theorem split_pair (x : V × W) : x = ((x.1, 0) : V × W) + ((0, x.2) : V × W) := by
  ext <;> simp

theorem yb_box (hR : IsYB R) (hS : IsYB S) : IsYB (boxSum R S) := by
  unfold IsYB
  apply TensorProduct.ext_threefold
  intro x y z
  rw [split_pair x, split_pair y, split_pair z]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
  rw [case_vvv R S hR, case_vvw, case_vwv, case_vww, case_wvv, case_wvw, case_wwv,
    case_www R S hS]

theorem box_comp (R₁ : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S₁ : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (hR : ∀ t, R₁ (R t) = t) (hS : ∀ t, S₁ (S t) = t) (z : (V × W) ⊗[ℂ] (V × W)) :
    boxSum R₁ S₁ (boxSum R S z) = z := by
  have h : boxSum R₁ S₁ ∘ₗ boxSum R S = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    rw [split_pair x, split_pair y]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.comp_apply,
      LinearMap.id_apply, box_vv, box_ww, box_vw, box_wv, box_map_vv, box_map_ww, hR, hS,
      TensorProduct.map_tmul, LinearMap.inl_apply, LinearMap.inr_apply]
  exact LinearMap.congr_fun h z

theorem bij_box (hR : Function.Bijective R) (hS : Function.Bijective S) :
    Function.Bijective (boxSum R S) := by
  let eR := LinearEquiv.ofBijective R hR
  let eS := LinearEquiv.ofBijective S hS
  have h1 : ∀ t, (eR.symm : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (R t) = t :=
    fun t => eR.symm_apply_apply t
  have h2 : ∀ t, (eS.symm : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W) (S t) = t :=
    fun t => eS.symm_apply_apply t
  have h3 : ∀ t, R ((eR.symm : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) t) = t :=
    fun t => eR.apply_symm_apply t
  have h4 : ∀ t, S ((eS.symm : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W) t) = t :=
    fun t => eS.apply_symm_apply t
  refine Function.bijective_iff_has_inverse.mpr
    ⟨boxSum (eR.symm : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (eS.symm : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W),
      ?_, ?_⟩
  · exact fun z => box_comp R S _ _ h1 h2 z
  · exact fun z => box_comp _ _ R S h3 h4 z

end box

end Arxiv260816865

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16865.main := by
  intro V W _ _ _ _ R S hR hS
  exact ⟨Arxiv260816865.yb_box R S hR hS, fun h1 h2 => Arxiv260816865.bij_box R S h1 h2⟩
