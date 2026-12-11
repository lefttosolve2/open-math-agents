import OMAStatements.S_mo_509133

namespace OMA.P_mo_509133

open LieAlgebra LieModule LieAlgebra.IsKilling Module Finset Submodule

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSemisimple ℂ g]
  {V : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]

lemma bx (z a b : g) :
    killingForm ℂ g ⁅z, a⁆ b = - killingForm ℂ g ⁅z, b⁆ a := by
  have h1 := LieModule.traceForm_apply_lie_apply' ℂ g g z a b
  have h2 := LieModule.traceForm_comm ℂ g g a ⁅z, b⁆
  rw [killingForm]
  rw [h1, h2]

lemma ba {ι : Type} [Fintype ι] (X Y : ι → g)
    (h1 : ∀ z : g, ∑ i, killingForm ℂ g z (X i) • Y i = z)
    (h2 : ∀ z : g, ∑ i, killingForm ℂ g z (Y i) • X i = z) (z : g) (m : V) :
    ⁅z, ∑ i, ⁅X i, ⁅Y i, m⁆⁆⁆ = ∑ i, ⁅X i, ⁅Y i, ⁅z, m⁆⁆⁆ := by
  have e1 : ∀ i, ⁅z, ⁅X i, ⁅Y i, m⁆⁆⁆ =
      ⁅⁅z, X i⁆, ⁅Y i, m⁆⁆ + ⁅X i, ⁅⁅z, Y i⁆, m⁆⁆ + ⁅X i, ⁅Y i, ⁅z, m⁆⁆⁆ := by
    intro i
    rw [leibniz_lie z (X i), leibniz_lie z (Y i), lie_add]
    abel
  have A : ∑ i, ⁅⁅z, X i⁆, ⁅Y i, m⁆⁆ =
      ∑ i, ∑ j, killingForm ℂ g ⁅z, X i⁆ (Y j) • ⁅X j, ⁅Y i, m⁆⁆ := by
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← h2 ⁅z, X i⁆]
    rw [sum_lie]
    simp_rw [smul_lie]
  have B : ∑ i, ⁅X i, ⁅⁅z, Y i⁆, m⁆⁆ =
      ∑ i, ∑ j, killingForm ℂ g ⁅z, Y i⁆ (X j) • ⁅X i, ⁅Y j, m⁆⁆ := by
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← h1 ⁅z, Y i⁆]
    rw [sum_lie, lie_sum]
    simp_rw [smul_lie, lie_smul]
  rw [lie_sum]
  simp_rw [e1, sum_add_distrib]
  rw [A, B, sum_comm (f := fun i j => killingForm ℂ g ⁅z, Y i⁆ (X j) • ⁅X i, ⁅Y j, m⁆⁆),
    ← sum_add_distrib]
  have Z : ∀ i, (∑ j, killingForm ℂ g ⁅z, X i⁆ (Y j) • ⁅X j, ⁅Y i, m⁆⁆ +
      ∑ j, killingForm ℂ g ⁅z, Y j⁆ (X i) • ⁅X j, ⁅Y i, m⁆⁆) = 0 := by
    intro i
    rw [← sum_add_distrib]
    refine sum_eq_zero fun j _ => ?_
    rw [bx z (Y j) (X i), neg_smul, add_neg_cancel]
  rw [sum_congr rfl fun i _ => Z i]
  simp

variable (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]

lemma ax (α : H.root) : ∃ h e f : g, IsSl2Triple h e f ∧
    e ∈ rootSpace H (α.1 : H → ℂ) ∧ f ∈ rootSpace H (-(α.1 : H → ℂ)) :=
  exists_isSl2Triple_of_weight_isNonZero (LieSubalgebra.isNonZero_coe_root α)

noncomputable def hR (α : H.root) : g := (ax H α).choose
noncomputable def eR (α : H.root) : g := (ax H α).choose_spec.choose
noncomputable def fR (α : H.root) : g := (ax H α).choose_spec.choose_spec.choose

lemma bj (α : H.root) : IsSl2Triple (hR H α) (eR H α) (fR H α) :=
  (ax H α).choose_spec.choose_spec.choose_spec.1
lemma ae (α : H.root) : eR H α ∈ rootSpace H (α.1 : H → ℂ) :=
  (ax H α).choose_spec.choose_spec.choose_spec.2.1
lemma aj (α : H.root) : fR H α ∈ rootSpace H (-(α.1 : H → ℂ)) :=
  (ax H α).choose_spec.choose_spec.choose_spec.2.2
lemma bm (α : H.root) : hR H α = (coroot α.1 : g) :=
  IsSl2Triple.h_eq_coroot (LieSubalgebra.isNonZero_coe_root α) (bj H α) (ae H α)
    (aj H α)

/-- the element `t_α` of `H` dual to the root `α`. -/
noncomputable def tR (α : H.root) : H := (cartanEquivDual H).symm (α.1 : H →ₗ[ℂ] ℂ)

lemma ao (α : H.root) (x : H) : killingForm ℂ g (tR H α) x = α.1 x := by
  have : cartanEquivDual H ((cartanEquivDual H).symm (α.1 : H →ₗ[ℂ] ℂ)) x = α.1 x := by
    rw [LinearEquiv.apply_symm_apply, Weight.toLinear_apply]
  exact this

lemma ak (α : H.root) :
    (coroot α.1 : g) = killingForm ℂ g (eR H α) (fR H α) • (tR H α : g) := by
  rw [← bm, ← (bj H α).lie_e_f]
  exact lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg (ae H α) (aj H α)

lemma ap (α : H.root) : killingForm ℂ g (eR H α) (fR H α) ≠ 0 := by
  intro h0
  have h := ak H α
  rw [h0, zero_smul] at h
  have h2 := root_apply_coroot (LieSubalgebra.isNonZero_coe_root α)
  have h3 : coroot α.1 = 0 := by exact_mod_cast h
  rw [h3] at h2
  simp at h2

noncomputable def bH : Basis (Fin (finrank ℂ H)) ℂ H := Module.finBasis ℂ H

noncomputable def dH : Basis (Fin (finrank ℂ H)) ℂ H :=
  (traceForm ℂ H g).dualBasis (traceForm_cartan_nondegenerate ℂ g H) (bH H)

lemma tf_eq (x y : H) : traceForm ℂ H g x y = killingForm ℂ g (x : g) (y : g) := rfl

lemma ce (x : H) : ∑ i, killingForm ℂ g (x : g) (bH H i : g) • dH H i = x := by
  conv_rhs => rw [← (dH H).sum_repr x]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  exact (LinearMap.BilinForm.dualBasis_repr_apply (traceForm_cartan_nondegenerate ℂ g H)
    (bH H) x i).symm

lemma cf (x : H) : ∑ i, killingForm ℂ g (x : g) (dH H i : g) • bH H i = x := by
  have hd : (traceForm ℂ H g).dualBasis (traceForm_cartan_nondegenerate ℂ g H) (dH H) = bH H :=
    LinearMap.BilinForm.dualBasis_dualBasis _ ⟨fun x y => LieModule.traceForm_comm ℂ H g x y⟩ _
  have h := fun i => LinearMap.BilinForm.dualBasis_repr_apply
    (traceForm_cartan_nondegenerate ℂ g H) (dH H) x i
  rw [hd] at h
  conv_rhs => rw [← (bH H).sum_repr x]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  exact (h i).symm

lemma an (x : g) (hx : x ∈ H) (χ : H → ℂ) (hχ : χ ≠ 0) (y : g)
    (hy : y ∈ rootSpace H χ) : killingForm ℂ g x y = 0 := by
  refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℂ g H (α := 0) ?_ hy ?_
  · rw [rootSpace_zero_eq ℂ g H]
    exact hx
  · rw [zero_add]
    exact hχ

lemma ag (α : H.root) : (α.1 : H → ℂ) ≠ 0 :=
  fun h => LieSubalgebra.isNonZero_coe_root α h

lemma ac (T : g →ₗ[ℂ] g) (hH : ∀ z ∈ H, T z = z)
    (hR : ∀ α : H.root, ∀ z ∈ rootSpace H (α.1 : H → ℂ), T z = z) (z : g) : T z = z := by
  have htop := cartan_sup_iSup_rootSpace_eq_top (K := ℂ) (L := g) H
  have h2 : (H.toLieSubmodule ⊔ ⨆ α : Weight ℂ H g, ⨆ (_ : α.IsNonZero),
      rootSpace H α : LieSubmodule ℂ H g).toSubmodule ≤ LinearMap.eqLocus T LinearMap.id := by
    simp only [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule]
    refine sup_le ?_ (iSup_le fun α => iSup_le fun hα => ?_)
    · intro x hx
      exact hH x hx
    · intro x hx
      exact hR ⟨α, by simpa [LieSubalgebra.root] using hα⟩ x hx
  have h3 : z ∈ (H.toLieSubmodule ⊔ ⨆ α : Weight ℂ H g, ⨆ (_ : α.IsNonZero),
      rootSpace H α : LieSubmodule ℂ H g).toSubmodule := by
    rw [htop]
    trivial
  exact h2 h3

noncomputable def bf (β : H.root) : H.root :=
  ⟨-β.1, by simpa [LieSubalgebra.root] using LieSubalgebra.isNonZero_coe_root β⟩

lemma bc (β : H.root) : ((bf H β).1 : H → ℂ) = -(β.1 : H → ℂ) := rfl

lemma ay (β : H.root) (x y : g) (hx : x ∈ rootSpace H (β.1 : H → ℂ))
    (hy : y ∈ rootSpace H (β.1 : H → ℂ)) (hx0 : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  have h1 := finrank_rootSpace_eq_one β.1 (LieSubalgebra.isNonZero_coe_root β)
  have hx' : (⟨x, hx⟩ : rootSpace H (β.1 : H → ℂ)) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hx').mp h1 ⟨y, hy⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

noncomputable def XC : Fin (finrank ℂ H) ⊕ H.root → g :=
  Sum.elim (fun i => (bH H i : g)) (eR H)

noncomputable def YC : Fin (finrank ℂ H) ⊕ H.root → g :=
  Sum.elim (fun i => (dH H i : g))
    (fun α => (killingForm ℂ g (eR H α) (fR H α))⁻¹ • fR H α)

lemma bb (x y : g) : killingForm ℂ g x y = killingForm ℂ g y x :=
  LieModule.traceForm_comm ℂ g g x y

lemma bz (z : g) : ∑ k, killingForm ℂ g z (XC H k) • YC H k = z := by
  have key := ac H
    (∑ k, ((killingForm ℂ g).flip (XC H k)).smulRight (YC H k)) ?_ ?_ z
  · simpa [LinearMap.sum_apply] using key
  · intro z hz
    simp only [LinearMap.sum_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.flip_apply, Fintype.sum_sum_type, XC, YC, Sum.elim_inl, Sum.elim_inr]
    have a1 : ∑ i, killingForm ℂ g z (bH H i : g) • (dH H i : g) = z := by
      have := congrArg (fun y : H => (y : g)) (ce H ⟨z, hz⟩)
      simpa using this
    have a2 : ∑ α : H.root, killingForm ℂ g z (eR H α) •
        ((killingForm ℂ g (eR H α) (fR H α))⁻¹ • fR H α) = 0 := by
      refine sum_eq_zero fun α _ => ?_
      rw [an H z hz _ (ag H α) _ (ae H α), zero_smul]
    exact (congrArg₂ HAdd.hAdd a1 a2).trans (add_zero _)
  · intro β z hz
    simp only [LinearMap.sum_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.flip_apply, Fintype.sum_sum_type, XC, YC, Sum.elim_inl, Sum.elim_inr]
    have a1 : ∑ i, killingForm ℂ g z (bH H i : g) • (dH H i : g) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [bb, an H _ (bH H i).2 _ (ag H β) _ hz, zero_smul]
    have a2 : ∑ α : H.root, killingForm ℂ g z (eR H α) •
        ((killingForm ℂ g (eR H α) (fR H α))⁻¹ • fR H α) = z := by
      rw [sum_eq_single (bf H β)]
      · have hf : fR H (bf H β) ∈ rootSpace H (β.1 : H → ℂ) := by
          have := aj H (bf H β)
          rwa [bc, neg_neg] at this
        obtain ⟨c, hc⟩ := ay H β _ z hf hz (bj H (bf H β)).f_ne_zero
        have hk := ap H (bf H β)
        rw [hc, map_smul, LinearMap.smul_apply, bb (fR H (bf H β)), smul_smul]
        congr 1
        rw [smul_eq_mul]
        field_simp
      · intro α _ hα
        have : killingForm ℂ g z (eR H α) = 0 := by
          refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℂ g H hz
            (ae H α) ?_
          intro h0
          apply hα
          apply Subtype.ext
          apply DFunLike.coe_injective
          rw [bc]
          exact eq_neg_of_add_eq_zero_right h0
        rw [this, zero_smul]
      · intro h
        exact absurd (mem_univ _) h
    exact (congrArg₂ HAdd.hAdd a1 a2).trans (zero_add _)

lemma ca (z : g) : ∑ k, killingForm ℂ g z (YC H k) • XC H k = z := by
  have key := ac H
    (∑ k, ((killingForm ℂ g).flip (YC H k)).smulRight (XC H k)) ?_ ?_ z
  · simpa [LinearMap.sum_apply] using key
  · intro z hz
    simp only [LinearMap.sum_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.flip_apply, Fintype.sum_sum_type, XC, YC, Sum.elim_inl, Sum.elim_inr]
    have a1 : ∑ i, killingForm ℂ g z (dH H i : g) • (bH H i : g) = z := by
      have := congrArg (fun y : H => (y : g)) (cf H ⟨z, hz⟩)
      simpa using this
    have a2 : ∑ α : H.root, killingForm ℂ g z
        ((killingForm ℂ g (eR H α) (fR H α))⁻¹ • fR H α) • eR H α = 0 := by
      refine sum_eq_zero fun α _ => ?_
      rw [map_smul, an H z hz _ (neg_ne_zero.mpr (ag H α)) _ (aj H α),
        smul_zero, zero_smul]
    exact (congrArg₂ HAdd.hAdd a1 a2).trans (add_zero _)
  · intro β z hz
    simp only [LinearMap.sum_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.flip_apply, Fintype.sum_sum_type, XC, YC, Sum.elim_inl, Sum.elim_inr]
    have a1 : ∑ i, killingForm ℂ g z (dH H i : g) • (bH H i : g) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [bb, an H _ (dH H i).2 _ (ag H β) _ hz, zero_smul]
    have a2 : ∑ α : H.root, killingForm ℂ g z
        ((killingForm ℂ g (eR H α) (fR H α))⁻¹ • fR H α) • eR H α = z := by
      rw [sum_eq_single β]
      · obtain ⟨c, hc⟩ := ay H β _ z (ae H β) hz (bj H β).e_ne_zero
        have hk := ap H β
        rw [hc, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        congr 1
        field_simp
      · intro α _ hα
        have : killingForm ℂ g z (fR H α) = 0 := by
          refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℂ g H hz
            (aj H α) ?_
          intro h0
          apply hα
          apply Subtype.ext
          apply DFunLike.coe_injective
          have := eq_neg_of_add_eq_zero_left h0
          rw [neg_neg] at this
          exact this.symm
        rw [map_smul, this, smul_zero, zero_smul]
      · intro h
        exact absurd (mem_univ _) h
    exact (congrArg₂ HAdd.hAdd a1 a2).trans (zero_add _)

noncomputable def aq (m : V) : V := ∑ k, ⁅XC H k, ⁅YC H k, m⁆⁆

lemma bn (z : g) (m : V) : ⁅z, aq H m⁆ = aq H ⁅z, m⁆ :=
  ba (XC H) (YC H) (bz H) (ca H) z m

lemma bu (m m' : V) : aq H (m + m') = aq H m + aq H m' := by
  simp only [aq, lie_add, sum_add_distrib]

lemma bo (a : ℂ) (m : V) : aq H (a • m) = a • aq H m := by
  simp only [aq, lie_smul, smul_sum]

/-- The eigenspace of the Casimir operator, as a Lie submodule. -/
noncomputable def bp (c : ℂ) : LieSubmodule ℂ g V where
  carrier := {m | aq H m = c • m}
  add_mem' := by
    intro a b ha hb
    have ha' : aq H a = c • a := ha
    have hb' : aq H b = c • b := hb
    show aq H (a + b) = c • (a + b)
    rw [bu, ha', hb', smul_add]
  zero_mem' := by
    show aq H (0 : V) = c • (0 : V)
    simp [aq]
  smul_mem' := by
    intro a m hm
    have hm' : aq H m = c • m := hm
    show aq H (a • m) = c • (a • m)
    rw [bo, hm', smul_comm]
  lie_mem := by
    intro z m hm
    have hm' : aq H m = c • m := hm
    show aq H ⁅z, m⁆ = c • ⁅z, m⁆
    rw [← bn, hm', lie_smul]

lemma mem_casEig (c : ℂ) (m : V) : m ∈ bp (V := V) H c ↔ aq H m = c • m := Iff.rfl

variable (b : (rootSystem H).Base)

lemma bg (α : H.root) (hα : ¬ b.IsPos α) :
    ∃ β : H.root, b.IsPos β ∧ (β.1 : H → ℂ) = -(α.1 : H → ℂ) := by
  letI := (rootSystem H).indexNeg
  rcases RootPairing.Base.IsPos.or_neg b α with h | h
  · exact absurd h hα
  · refine ⟨-α, h, ?_⟩
    have h1 : (rootSystem H).root (-α) = -(rootSystem H).root α := by
      rw [RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self]
    funext x
    exact LinearMap.congr_fun h1 x

/-- indicator of positive roots -/
noncomputable def bl (α : H.root) : ℂ := @ite _ (b.IsPos α) (Classical.propDecidable _) 1 0

lemma bh (α : H.root) (h : b.IsPos α) : bl H b α = 1 := by
  unfold bl
  exact @if_pos _ (Classical.propDecidable _) h _ _ _

lemma bi (α : H.root) (h : ¬ b.IsPos α) : bl H b α = 0 := by
  unfold bl
  exact @if_neg _ (Classical.propDecidable _) h _ _ _

/-- the scalar by which the Casimir operator acts on a highest weight vector of weight `μ`. -/
noncomputable def aa (μ : Dual ℂ H) : ℂ :=
  ∑ i, μ (bH H i) * μ (dH H i) +
    ∑ α : H.root, bl H b α * ((killingForm ℂ g (eR H α) (fR H α))⁻¹ * μ (coroot α.1))

lemma bq (w : V) (μ : Dual ℂ H) (hw : ∀ h : H, ⁅(h : g), w⁆ = μ h • w)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ e ∈ rootSpace H (α.1 : H → ℂ), ⁅e, w⁆ = 0) :
    aq H w = aa H b μ • w := by
  rw [aq, Fintype.sum_sum_type, aa, add_smul, sum_smul, sum_smul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [XC, YC, Sum.elim_inl]
    rw [hw, lie_smul, hw, smul_smul, mul_comm]
  · refine sum_congr rfl fun α _ => ?_
    simp only [XC, YC, Sum.elim_inr]
    by_cases hα : b.IsPos α
    · rw [bh H b α hα, one_mul, smul_lie, lie_smul, leibniz_lie,
        hpos α hα _ (ae H α), lie_zero, add_zero, (bj H α).lie_e_f, bm, hw, smul_smul]
    · obtain ⟨β, hβ, hβα⟩ := bg H b α hα
      have h0 : ⁅fR H α, w⁆ = 0 := hpos β hβ _ (by rw [hβα]; exact aj H α)
      rw [bi H b α hα, zero_mul, zero_smul, smul_lie, h0, smul_zero, lie_zero]

lemma af (α : H.root) :
    coroot α.1 = killingForm ℂ g (eR H α) (fR H α) • tR H α :=
  Subtype.ext (by simpa using ak H α)

lemma cg (α : H.root) (ν : Dual ℂ H) : ∑ i, α.1 (bH H i) * ν (dH H i) =
    (killingForm ℂ g (eR H α) (fR H α))⁻¹ * ν (coroot α.1) := by
  have ht : ν (tR H α) = ∑ i, α.1 (bH H i) * ν (dH H i) := by
    conv_lhs => rw [← ce H (tR H α)]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, ao]
  rw [← ht, af H α, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ap H α),
    one_mul]

lemma ch (α : H.root) (ν : Dual ℂ H) : ∑ i, ν (bH H i) * α.1 (dH H i) =
    (killingForm ℂ g (eR H α) (fR H α))⁻¹ * ν (coroot α.1) := by
  have ht : ν (tR H α) = ∑ i, ν (bH H i) * α.1 (dH H i) := by
    conv_lhs => rw [← cf H (tR H α)]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, ao, mul_comm]
  rw [← ht, af H α, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ap H α),
    one_mul]

lemma F3 (α : H.root) :
    ∃ q : ℝ, 0 < q ∧ (killingForm ℂ g (eR H α) (fR H α))⁻¹ = (q : ℂ) := by
  have hk := ap H α
  have hc := af H α
  have hcg := ak H α
  have h2 : killingForm ℂ g (eR H α) (fR H α) * α.1 (tR H α) = 2 := by
    have := root_apply_coroot (LieSubalgebra.isNonZero_coe_root α)
    rw [hc, map_smul, smul_eq_mul] at this
    exact this
  have hkk : killingForm ℂ g (coroot α.1 : g) (coroot α.1 : g) =
      2 * killingForm ℂ g (eR H α) (fR H α) := by
    rw [hcg]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ao]
    linear_combination killingForm ℂ g (eR H α) (fR H α) * h2
  have hsum : killingForm ℂ g (coroot α.1 : g) (coroot α.1 : g) =
      ∑ β ∈ H.root, (β (coroot α.1)) ^ 2 := by
    have := LinearMap.congr_fun (LinearMap.congr_fun (restrict_killingForm_eq_sum (H := H))
      (coroot α.1)) (coroot α.1)
    simp [LinearMap.sum_apply] at this
    rw [this]
    exact sum_congr rfl fun β _ => (pow_two _).symm
  have hint : ∑ β ∈ H.root, (β (coroot α.1)) ^ 2 =
      ((∑ β ∈ H.root, (chainBotCoeff α.1 β - chainTopCoeff α.1 β : ℤ) ^ 2 : ℤ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun β _ => ?_
    rw [apply_coroot_eq_cast α.1 β]
    push_cast
    ring
  have hN0 : 0 ≤ ∑ β ∈ H.root, (chainBotCoeff α.1 β - chainTopCoeff α.1 β : ℤ) ^ 2 :=
    sum_nonneg fun β _ => sq_nonneg _
  generalize (∑ β ∈ H.root, (chainBotCoeff α.1 β - chainTopCoeff α.1 β : ℤ) ^ 2) = N at hint hN0
  have hN : (N : ℂ) = 2 * killingForm ℂ g (eR H α) (fR H α) := by
    rw [← hint, ← hsum, hkk]
  have hNne : N ≠ 0 := by
    intro h
    rw [h] at hN
    simp at hN
    exact hk hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_ne hN0 (Ne.symm hNne)
  refine ⟨2 / (N : ℝ), by positivity, ?_⟩
  have hkN : killingForm ℂ g (eR H α) (fR H α) = (N : ℂ) / 2 := by
    rw [hN]
    ring
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNne
  rw [hkN]
  push_cast
  field_simp

/-- `∑ m_j α_j`, a combination of the simple roots with natural coefficients. -/
noncomputable def sr (m : b.support → ℕ) : Dual ℂ H :=
  ∑ j, (m j : ℂ) • Weight.toLinear ℂ H g j.1.1

lemma ar (m : b.support → ℕ) (x : H) :
    sr H b m x = ∑ j, (m j : ℂ) * j.1.1 x := by
  simp [sr, LinearMap.sum_apply]

lemma br (m m' : b.support → ℕ) : sr H b (m + m') = sr H b m + sr H b m' := by
  simp [sr, add_smul, sum_add_distrib]

lemma ah : sr H b 0 = 0 := by simp [sr]

lemma bs (m m' : b.support → ℕ) (h : sr H b m = sr H b m') : m = m' := by
  have key : ∀ m : b.support → ℕ, ∀ j, b.toWeightBasis.repr (sr H b m) j = (m j : ℂ) := by
    intro m j
    have h1 : sr H b m = ∑ j, (m j : ℂ) • b.toWeightBasis j := by
      simp [sr]
    rw [h1, Basis.repr_sum_self]
  funext j
  have h2 := key m j
  rw [h, key m' j] at h2
  exact_mod_cast h2.symm

lemma az (α : H.root) (hα : b.IsPos α) :
    ∃ c : b.support → ℕ, c ≠ 0 ∧ Weight.toLinear ℂ H g α.1 = sr H b c := by
  obtain ⟨f, -, hf⟩ := b.exists_root_eq_sum_nat_or_neg α
  rcases hf with hf | hf
  · have heq : Weight.toLinear ℂ H g α.1 = sr H b (fun j => f j) := by
      calc Weight.toLinear ℂ H g α.1
          = ∑ j ∈ b.support, f j • (rootSystem H).root j := hf
        _ = ∑ j : b.support, f j • (rootSystem H).root j :=
            (sum_coe_sort b.support (fun j => f j • (rootSystem H).root j)).symm
        _ = sr H b (fun j => f j) := by
            rw [sr]
            refine sum_congr rfl fun j _ => ?_
            rw [Nat.cast_smul_eq_nsmul ℂ]
            rfl
    refine ⟨fun j => f j, ?_, heq⟩
    intro h0
    rw [h0, ah] at heq
    exact ag H α (by funext x; exact LinearMap.congr_fun heq x)
  · exfalso
    have h1 : (rootSystem H).root α = ∑ j ∈ b.support, (-(f j : ℤ)) • (rootSystem H).root j := by
      rw [hf, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [neg_smul, natCast_zsmul]
    have h2 := RootPairing.Base.height_eq_sum h1
    have h3 : 0 < b.height α := hα
    rw [h2] at h3
    have h4 : ∑ j ∈ b.support, (-(f j : ℤ)) ≤ 0 :=
      sum_nonpos fun j _ => by simp
    exact absurd h3 (not_lt.mpr h4)

lemma F2 (j : H.root) (hj : j ∈ b.support) :
    ∑ α : H.root, bl H b α * α.1 (coroot j.1) = 2 := by
  classical
  have hjpos : b.IsPos j := RootPairing.Base.isPos_of_mem_support hj
  have e1 : ∀ α : H.root, bl H b α * α.1 (coroot j.1) =
      if b.IsPos α then (rootSystem H).pairing α j else 0 := by
    intro α
    by_cases h : b.IsPos α
    · rw [bh H b α h, one_mul, if_pos h]
      rfl
    · rw [bi H b α h, zero_mul, if_neg h]
  rw [sum_congr rfl fun α _ => e1 α, ← sum_filter,
    ← add_sum_erase _ _ (mem_filter.mpr ⟨mem_univ j, hjpos⟩)]
  have hsj : ¬ b.IsPos ((rootSystem H).reflectionPerm j j) := by
    letI := (rootSystem H).indexNeg
    have h1 := RootPairing.Base.IsPos.neg_iff_not b j
    rw [RootPairing.indexNeg_neg] at h1
    exact fun h => h1.mp h hjpos
  have hmem : ∀ α : H.root, α ∈ (univ.filter fun α : H.root => b.IsPos α).erase j →
      (rootSystem H).reflectionPerm j α ∈
        (univ.filter fun α : H.root => b.IsPos α).erase j := by
    intro α hα
    rw [mem_erase, mem_filter] at hα ⊢
    refine ⟨?_, mem_univ _, hα.2.2.reflectionPerm hj hα.1⟩
    intro h
    apply hsj
    have h2 : α = (rootSystem H).reflectionPerm j j := by
      have h9 := (rootSystem H).reflectionPerm_self (i := j) (j := α)
      rw [h] at h9
      exact h9.symm
    rw [← h2]
    exact hα.2.2
  have hsum : ∑ α ∈ (univ.filter fun α : H.root => b.IsPos α).erase j,
      (rootSystem H).pairing α j =
      ∑ α ∈ (univ.filter fun α : H.root => b.IsPos α).erase j,
        -(rootSystem H).pairing α j := by
    refine sum_equiv ((rootSystem H).reflectionPerm j) ?_ ?_
    · intro α
      refine ⟨hmem α, fun h => ?_⟩
      have h3 := hmem _ h
      rwa [(rootSystem H).reflectionPerm_self] at h3
    · intro α _
      rw [← (rootSystem H).pairing_reflectionPerm,
        (rootSystem H).pairing_reflectionPerm_self_right, neg_neg]
  have h0 : ∑ α ∈ (univ.filter fun α : H.root => b.IsPos α).erase j,
      (rootSystem H).pairing α j = 0 := by
    rw [sum_neg_distrib] at hsum
    linear_combination (1 / 2 : ℂ) * hsum
  rw [h0, add_zero]
  exact (rootSystem H).pairing_same j

lemma ci (m : b.support → ℕ) (ν : Dual ℂ H) :
    ∑ i, sr H b m (bH H i) * ν (dH H i) =
      ∑ j, (m j : ℂ) * ((killingForm ℂ g (eR H j.1) (fR H j.1))⁻¹ * ν (coroot j.1.1)) := by
  simp_rw [ar, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← cg H j.1 ν, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma cj (m : b.support → ℕ) (ν : Dual ℂ H) :
    ∑ i, ν (bH H i) * sr H b m (dH H i) =
      ∑ j, (m j : ℂ) * ((killingForm ℂ g (eR H j.1) (fR H j.1))⁻¹ * ν (coroot j.1.1)) := by
  simp_rw [ar, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← ch H j.1 ν, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma cd (m : b.support → ℕ) :
    ∑ α : H.root, bl H b α *
        ((killingForm ℂ g (eR H α) (fR H α))⁻¹ * sr H b m (coroot α.1)) =
      ∑ j, (m j : ℂ) * ((killingForm ℂ g (eR H j.1) (fR H j.1))⁻¹ * 2) := by
  have e : ∀ (α : H.root) (j : b.support),
      (killingForm ℂ g (eR H α) (fR H α))⁻¹ * j.1.1 (coroot α.1) =
        (killingForm ℂ g (eR H j.1) (fR H j.1))⁻¹ * α.1 (coroot j.1.1) := by
    intro α j
    have h1 := cg H α (Weight.toLinear ℂ H g j.1.1)
    have h2 := ch H j.1 (Weight.toLinear ℂ H g α.1)
    exact h1.symm.trans h2
  simp_rw [ar, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← F2 H b j.1 j.2, mul_sum, mul_sum]
  refine sum_congr rfl fun α _ => ?_
  have h3 := e α j
  linear_combination (bl H b α * (m j : ℂ)) * h3

lemma bd (lam μ : Dual ℂ H) (m : b.support → ℕ) (h : lam = μ + sr H b m) :
    aa H b lam - aa H b μ =
      ∑ j, (m j : ℂ) * ((killingForm ℂ g (eR H j.1) (fR H j.1))⁻¹ *
        (lam (coroot j.1.1) + μ (coroot j.1.1) + 2)) := by
  have q1 := ci H b m lam
  have q2 := cj H b m μ
  have q3 := cd H b m
  have hx : ∀ x, lam x = μ x + sr H b m x := fun x => by rw [h]; rfl
  simp only [aa]
  have s1 : ∑ i, lam (bH H i) * lam (dH H i) = ∑ i, μ (bH H i) * μ (dH H i) +
      ∑ i, sr H b m (bH H i) * lam (dH H i) + ∑ i, μ (bH H i) * sr H b m (dH H i) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hx (bH H i), hx (dH H i)]
    ring
  have s2 : ∑ α : H.root, bl H b α *
        ((killingForm ℂ g (eR H α) (fR H α))⁻¹ * lam (coroot α.1)) =
      ∑ α : H.root, bl H b α * ((killingForm ℂ g (eR H α) (fR H α))⁻¹ * μ (coroot α.1)) +
      ∑ α : H.root, bl H b α *
        ((killingForm ℂ g (eR H α) (fR H α))⁻¹ * sr H b m (coroot α.1)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun α _ => ?_
    rw [hx]
    ring
  have s3 : ∑ j, (m j : ℂ) * ((killingForm ℂ g (eR H j.1) (fR H j.1))⁻¹ *
        (lam (coroot j.1.1) + μ (coroot j.1.1) + 2)) =
      ∑ j, (m j : ℂ) * ((killingForm ℂ g (eR H j.1) (fR H j.1))⁻¹ * lam (coroot j.1.1)) +
      ∑ j, (m j : ℂ) * ((killingForm ℂ g (eR H j.1) (fR H j.1))⁻¹ * μ (coroot j.1.1)) +
      ∑ j, (m j : ℂ) * ((killingForm ℂ g (eR H j.1) (fR H j.1))⁻¹ * 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [s1, s2, q1, q2, q3, s3]
  ring

lemma cb (lam μ : Dual ℂ H) (m : b.support → ℕ) (h : lam = μ + sr H b m)
    (heq : aa H b lam = aa H b μ)
    (hl : ∀ j : b.support, ∃ n : ℕ, lam (coroot j.1.1) = n)
    (hm : ∀ j : b.support, ∃ n : ℕ, μ (coroot j.1.1) = n) : m = 0 := by
  have hd := bd H b lam μ m h
  rw [heq, sub_self] at hd
  choose q hq0 hq using fun j : b.support => F3 H j.1
  choose n hn using hl
  choose n' hn' using hm
  have hreal : ∑ j, (m j : ℝ) * (q j * ((n j : ℝ) + n' j + 2)) = 0 := by
    have hc : ((∑ j, (m j : ℝ) * (q j * ((n j : ℝ) + n' j + 2)) : ℝ) : ℂ) = 0 := by
      push_cast
      refine Eq.trans ?_ hd.symm
      refine sum_congr rfl fun j _ => ?_
      rw [hq j, hn j, hn' j]
    exact_mod_cast hc
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (Nat.cast_nonneg (m j)) (mul_nonneg (hq0 j).le (by positivity)))).mp hreal
  funext j
  have h1 := hz j (mem_univ j)
  have hpos : 0 < q j * ((n j : ℝ) + n' j + 2) := mul_pos (hq0 j) (by positivity)
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact_mod_cast h2
  · exact absurd h2 (ne_of_gt hpos)

lemma al (U : Submodule ℂ g) (hH : ∀ z ∈ H, z ∈ U)
    (hR : ∀ α : H.root, ∀ z ∈ rootSpace H (α.1 : H → ℂ), z ∈ U) (z : g) : z ∈ U := by
  have htop := cartan_sup_iSup_rootSpace_eq_top (K := ℂ) (L := g) H
  have h2 : (H.toLieSubmodule ⊔ ⨆ α : Weight ℂ H g, ⨆ (_ : α.IsNonZero),
      rootSpace H α : LieSubmodule ℂ H g).toSubmodule ≤ U := by
    simp only [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule]
    refine sup_le ?_ (iSup_le fun α => iSup_le fun hα => ?_)
    · intro x hx
      exact hH x hx
    · intro x hx
      exact hR ⟨α, by simpa [LieSubalgebra.root] using hα⟩ x hx
  have h3 : z ∈ (H.toLieSubmodule ⊔ ⨆ α : Weight ℂ H g, ⨆ (_ : α.IsNonZero),
      rootSpace H α : LieSubmodule ℂ H g).toSubmodule := by
    rw [htop]
    trivial
  exact h2 h3

variable (v : V) (lam : Dual ℂ H)

/-- The span of `v` plus all weight spaces of weight `lam - ∑ m_j α_j` with `m ≠ 0`. -/
noncomputable def au : Submodule ℂ V :=
  span ℂ {v} ⊔ ⨆ (m : b.support → ℕ) (_ : m ≠ 0),
    (genWeightSpace V (⇑(lam - sr H b m) : H → ℂ)).toSubmodule

lemma am (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v) :
    v ∈ genWeightSpace V (⇑lam : H → ℂ) :=
  weightSpace_le_genWeightSpace V _ ((mem_weightSpace _ _).mpr hv)

lemma be (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v) (α : H.root) (hα : b.IsPos α)
    (f : g) (hf : f ∈ rootSpace H (-(α.1 : H → ℂ))) (x : V) (hx : x ∈ au H b v lam) :
    ⁅f, x⁆ ∈ au H b v lam := by
  obtain ⟨c, hc0, hc⟩ := az H b α hα
  have shift : ∀ (m : b.support → ℕ) (y : V),
      y ∈ genWeightSpace V (⇑(lam - sr H b m) : H → ℂ) → ⁅f, y⁆ ∈ au H b v lam := by
    intro m y hy
    have h1 := lie_mem_genWeightSpace_of_mem_genWeightSpace hf hy
    have h2 : (-(α.1 : H → ℂ) + ⇑(lam - sr H b m)) = ⇑(lam - sr H b (m + c)) := by
      funext t
      have h3 : α.1 t = sr H b c t := LinearMap.congr_fun hc t
      rw [br]
      simp only [Pi.add_apply, Pi.neg_apply, LinearMap.sub_apply, LinearMap.add_apply]
      rw [h3]
      ring
    rw [h2] at h1
    have hne : m + c ≠ 0 := by
      intro h0
      apply hc0
      funext j
      have h4 := congrFun h0 j
      simp only [Pi.add_apply, Pi.zero_apply] at h4 ⊢
      omega
    exact mem_sup_right
      (mem_iSup_of_mem (m + c) (mem_iSup_of_mem hne h1))
  have hle : au H b v lam ≤ (au H b v lam).comap (toEnd ℂ g V f) := by
    refine sup_le ?_ (iSup_le fun m => iSup_le fun _ => ?_)
    · rw [span_le, Set.singleton_subset_iff]
      refine shift 0 v ?_
      rw [ah, sub_zero]
      exact am H v lam hv
    · intro y hy
      exact shift m y hy
  exact hle hx

/-- The smallest subspace containing `v` and stable under all negative root vectors. -/
noncomputable def ai : Submodule ℂ V :=
  sInf {U : Submodule ℂ V | v ∈ U ∧ ∀ α : H.root, b.IsPos α →
    ∀ f ∈ rootSpace H (-(α.1 : H → ℂ)), ∀ x ∈ U, ⁅f, x⁆ ∈ U}

lemma ab : v ∈ ai H b v := mem_sInf.mpr fun _ hU => hU.1

lemma av (α : H.root) (hα : b.IsPos α) (f : g)
    (hf : f ∈ rootSpace H (-(α.1 : H → ℂ))) (x : V) (hx : x ∈ ai H b v) :
    ⁅f, x⁆ ∈ ai H b v :=
  mem_sInf.mpr fun U hU => hU.2 α hα f hf x (mem_sInf.mp hx U hU)

lemma aw (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ e ∈ rootSpace H (α.1 : H → ℂ), ⁅e, v⁆ = 0) (z : g) :
    ⁅z, v⁆ ∈ ai H b v := by
  let T : g →ₗ[ℂ] V :=
    { toFun := fun z => ⁅z, v⁆
      map_add' := fun x y => add_lie x y v
      map_smul' := fun a x => smul_lie a x v }
  refine al H ((ai H b v).comap T) ?_ ?_ z
  · intro z hz
    show ⁅z, v⁆ ∈ ai H b v
    have h1 : ⁅z, v⁆ = lam ⟨z, hz⟩ • v := hv ⟨z, hz⟩
    rw [h1]
    exact smul_mem _ _ (ab H b v)
  · intro α z hz
    show ⁅z, v⁆ ∈ ai H b v
    by_cases hα : b.IsPos α
    · rw [hpos α hα z hz]
      exact zero_mem _
    · obtain ⟨β, hβ, hβα⟩ := bg H b α hα
      refine av H b v β hβ z ?_ v (ab H b v)
      rw [hβα, neg_neg]
      exact hz

lemma bt (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ e ∈ rootSpace H (α.1 : H → ℂ), ⁅e, v⁆ = 0)
    (z : g) (x : V) (hx : x ∈ ai H b v) : ⁅z, x⁆ ∈ ai H b v := by
  let T : Submodule ℂ V :=
    { carrier := {x | x ∈ ai H b v ∧ ∀ z : g, ⁅z, x⁆ ∈ ai H b v}
      add_mem' := fun {a c} ha hc => ⟨add_mem ha.1 hc.1, fun z => by
        rw [lie_add]
        exact add_mem (ha.2 z) (hc.2 z)⟩
      zero_mem' := ⟨zero_mem _, fun z => by
        rw [lie_zero]
        exact zero_mem _⟩
      smul_mem' := fun a {x} hx => ⟨smul_mem _ a hx.1, fun z => by
        rw [lie_smul]
        exact smul_mem _ a (hx.2 z)⟩ }
  have hT : T ∈ {U : Submodule ℂ V | v ∈ U ∧ ∀ α : H.root, b.IsPos α →
      ∀ f ∈ rootSpace H (-(α.1 : H → ℂ)), ∀ x ∈ U, ⁅f, x⁆ ∈ U} := by
    refine ⟨⟨ab H b v, aw H b v lam hv hpos⟩, ?_⟩
    intro α hα f hf y hy
    refine ⟨av H b v α hα f hf y hy.1, fun z => ?_⟩
    rw [leibniz_lie]
    exact add_mem (hy.2 ⁅z, f⁆) (av H b v α hα f hf _ (hy.2 z))
  have hST : ai H b v ≤ T := sInf_le hT
  exact (hST hx).2 z

lemma ad (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ e ∈ rootSpace H (α.1 : H → ℂ), ⁅e, v⁆ = 0)
    (x : V) (hx : x ∈ LieSubmodule.lieSpan ℂ g ({v} : Set V)) : x ∈ au H b v lam := by
  let SL : LieSubmodule ℂ g V :=
    { ai H b v with
      lie_mem := fun {z y} hy => bt H b v lam hv hpos z y hy }
  have h1 : LieSubmodule.lieSpan ℂ g ({v} : Set V) ≤ SL :=
    LieSubmodule.lieSpan_le.mpr (by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact ab H b v)
  have h2 : ai H b v ≤ au H b v lam :=
    sInf_le ⟨mem_sup_left (mem_span_singleton_self v),
      fun α hα f hf y hy => be H b v lam hv α hα f hf y hy⟩
  exact h2 (h1 hx)

lemma bv (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v) (χ : H → ℂ)
    (hχ : ∀ m : b.support → ℕ, (⇑(lam - sr H b m) : H → ℂ) ≠ χ) :
    au H b v lam ≤ ⨆ ψ : H → ℂ, ⨆ (_ : ψ ≠ χ), (genWeightSpace V ψ).toSubmodule := by
  refine sup_le ?_ (iSup_le fun m => iSup_le fun _ => ?_)
  · rw [span_le, Set.singleton_subset_iff]
    have h0 := hχ 0
    rw [ah, sub_zero] at h0
    exact mem_iSup_of_mem _ (mem_iSup_of_mem h0 (am H v lam hv))
  · exact le_iSup₂_of_le _ (hχ m) le_rfl

lemma bw (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v) (χ : H → ℂ) (x : V)
    (hx : x ∈ au H b v lam) (hxχ : x ∈ genWeightSpace V χ) (hx0 : x ≠ 0) :
    ∃ m : b.support → ℕ, χ = ⇑(lam - sr H b m) := by
  by_contra hcon
  push_neg at hcon
  have h1 := bv H b v lam hv χ (fun m h => hcon m h.symm) hx
  have hind := (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H V)) χ
  exact hx0 (disjoint_def.mp hind x hxχ h1)

lemma cc (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v) (x : V)
    (hx : x ∈ au H b v lam) (hxl : x ∈ genWeightSpace V (⇑lam : H → ℂ)) :
    ∃ a : ℂ, x = a • v := by
  obtain ⟨y, hy, r, hr, rfl⟩ := mem_sup.mp hx
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hy
  refine ⟨a, ?_⟩
  have hr2 : r ∈ genWeightSpace V (⇑lam : H → ℂ) := by
    have h1 := sub_mem hxl ((genWeightSpace V (⇑lam : H → ℂ)).smul_mem a (am H v lam hv))
    rwa [add_sub_cancel_left] at h1
  have hr3 : r ∈ ⨆ ψ : H → ℂ, ⨆ (_ : ψ ≠ (⇑lam : H → ℂ)),
      (genWeightSpace V ψ).toSubmodule := by
    have hle : (⨆ (m : b.support → ℕ) (_ : m ≠ 0),
        (genWeightSpace V (⇑(lam - sr H b m) : H → ℂ)).toSubmodule) ≤
        ⨆ ψ : H → ℂ, ⨆ (_ : ψ ≠ (⇑lam : H → ℂ)), (genWeightSpace V ψ).toSubmodule := by
      refine iSup_le fun m => iSup_le fun hm => ?_
      refine le_iSup₂_of_le _ ?_ le_rfl
      intro h
      apply hm
      apply bs H b
      rw [ah]
      have h1 : lam - sr H b m = lam := DFunLike.coe_injective h
      exact sub_eq_self.mp h1
    exact hle hr
  have hind := (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H V))
    (⇑lam : H → ℂ)
  have hr0 : r = 0 := disjoint_def.mp hind r hr2 hr3
  rw [hr0, add_zero]

lemma bk [FiniteDimensional ℂ V] (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ e ∈ rootSpace H (α.1 : H → ℂ), ⁅e, v⁆ = 0)
    (N : LieSubmodule ℂ g V) (hN : N ≠ ⊥)
    (hle : N ≤ LieSubmodule.lieSpan ℂ g ({v} : Set V)) :
    ∃ (w : V) (m : b.support → ℕ), w ∈ N ∧ w ≠ 0 ∧
      (∀ h : H, ⁅(h : g), w⁆ = (lam - sr H b m) h • w) ∧
      ∀ α : H.root, b.IsPos α → ∀ e ∈ rootSpace H (α.1 : H → ℂ), ⁅e, w⁆ = 0 := by
  have hNR : ∀ x : N, (x : V) ∈ au H b v lam :=
    fun x => ad H b v lam hv hpos _ (hle x.2)
  have hform : ∀ χ : H → ℂ, genWeightSpace N χ ≠ ⊥ →
      ∃ m : b.support → ℕ, χ = ⇑(lam - sr H b m) := by
    intro χ hχ
    rw [Ne, LieSubmodule.eq_bot_iff] at hχ
    push_neg at hχ
    obtain ⟨x, hx, hx0⟩ := hχ
    refine bw H b v lam hv χ (x : V) (hNR x) ?_ (fun h => hx0 (Subtype.ext h))
    exact map_genWeightSpace_le (f := (N.incl.restrictLie H))
      ((LieSubmodule.mem_map _).mpr ⟨x, hx, rfl⟩)
  have : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot ℂ g V).mpr hN
  have : Nonempty (Weight ℂ H N) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have htop := iSup_genWeightSpace_eq_top' ℂ H N
    rw [iSup_of_empty] at htop
    obtain ⟨x, hx⟩ := exists_ne (0 : N)
    have h1 : x ∈ (⊥ : LieSubmodule ℂ H N) := by
      rw [htop]
      trivial
    exact hx ((LieSubmodule.mem_bot x).mp h1)
  choose mm hmm using fun χ : Weight ℂ H N => hform χ χ.genWeightSpace_ne_bot
  obtain ⟨χ₀, hmin⟩ := Finite.exists_min (fun χ : Weight ℂ H N => ∑ j, mm χ j)
  obtain ⟨w0, hw0, hw⟩ := exists_forall_lie_eq_smul ℂ H N χ₀
  refine ⟨(w0 : V), mm χ₀, w0.2, fun h => hw0 (Subtype.ext h), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun y : N => (y : V)) (hw h)
    have h2 : χ₀ h = (lam - sr H b (mm χ₀)) h := congrFun (hmm χ₀) h
    rw [← h2]
    exact h1
  · intro α hα e he
    have hw0g : w0 ∈ genWeightSpace N (χ₀ : H → ℂ) :=
      weightSpace_le_genWeightSpace N _ ((mem_weightSpace _ _).mpr hw)
    have h1 := lie_mem_genWeightSpace_of_mem_genWeightSpace he hw0g
    by_contra hne
    have hne' : ⁅e, w0⁆ ≠ 0 := fun h => hne (congrArg (fun y : N => (y : V)) h)
    have hbot : genWeightSpace N ((α.1 : H → ℂ) + (⇑χ₀ : H → ℂ)) ≠ ⊥ := by
      intro hb
      rw [hb] at h1
      exact hne' ((LieSubmodule.mem_bot _).mp h1)
    obtain ⟨c, hc0, hc⟩ := az H b α hα
    have e1 : (⇑(lam - sr H b (mm ⟨(α.1 : H → ℂ) + (⇑χ₀ : H → ℂ), hbot⟩)) : H → ℂ) =
        (α.1 : H → ℂ) + ⇑(lam - sr H b (mm χ₀)) := by
      rw [← hmm ⟨(α.1 : H → ℂ) + (⇑χ₀ : H → ℂ), hbot⟩, ← hmm χ₀]
      rfl
    have e2 : sr H b (mm χ₀) = sr H b (mm ⟨(α.1 : H → ℂ) + (⇑χ₀ : H → ℂ), hbot⟩ + c) := by
      rw [br, ← hc]
      ext t
      have h3 := congrFun e1 t
      simp only [Pi.add_apply, LinearMap.sub_apply] at h3
      simp only [LinearMap.add_apply]
      have h4 : Weight.toLinear ℂ H g α.1 t = α.1 t := rfl
      rw [h4]
      linear_combination h3
    have e3 := bs H b _ _ e2
    have h5 := hmin ⟨(α.1 : H → ℂ) + (⇑χ₀ : H → ℂ), hbot⟩
    have h6 : ∑ j, mm χ₀ j = ∑ j, mm ⟨(α.1 : H → ℂ) + (⇑χ₀ : H → ℂ), hbot⟩ j + ∑ j, c j := by
      rw [e3, ← sum_add_distrib]
      rfl
    have hcpos : 0 < ∑ j, c j := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      apply hc0
      funext j
      exact (sum_eq_zero_iff.mp h0) j (mem_univ j)
    have h7 : ∑ j, mm χ₀ j ≤ ∑ j, mm ⟨(α.1 : H → ℂ) + (⇑χ₀ : H → ℂ), hbot⟩ j := h5
    omega

lemma core [FiniteDimensional ℂ V] (hv0 : v ≠ 0) (hv : ∀ h : H, ⁅(h : g), v⁆ = lam h • v)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ e ∈ rootSpace H (α.1 : H → ℂ), ⁅e, v⁆ = 0)
    (N : LieSubmodule ℂ g V) (hN : N ≠ ⊥)
    (hle : N ≤ LieSubmodule.lieSpan ℂ g ({v} : Set V)) : v ∈ N := by
  obtain ⟨w, m, hwN, hw0, hw, hwpos⟩ := bk H b v lam hv hpos N hN hle
  have hcv := bq H b v lam hv hpos
  have hcw := bq H b w (lam - sr H b m) hw hwpos
  have hspan : LieSubmodule.lieSpan ℂ g ({v} : Set V) ≤ bp (V := V) H (aa H b lam) :=
    LieSubmodule.lieSpan_le.mpr (by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hcv)
  have heq : aa H b lam = aa H b (lam - sr H b m) := by
    have h1 : aq H w = aa H b lam • w := hspan (hle hwN)
    rw [hcw] at h1
    exact (smul_left_injective ℂ hw0 h1).symm
  have dom : ∀ (u : V) (μ : Dual ℂ H), u ≠ 0 → (∀ h : H, ⁅(h : g), u⁆ = μ h • u) →
      (∀ α : H.root, b.IsPos α → ∀ e ∈ rootSpace H (α.1 : H → ℂ), ⁅e, u⁆ = 0) →
      ∀ j : b.support, ∃ n : ℕ, μ (coroot j.1.1) = n := by
    intro u μ hu0 hu hupos j
    have hP : IsSl2Triple.HasPrimitiveVectorWith (bj H j.1) u (μ (coroot j.1.1)) :=
      ⟨hu0, by rw [bm]; exact hu _,
        hupos j.1 (RootPairing.Base.isPos_of_mem_support j.2) _ (ae H j.1)⟩
    exact hP.exists_nat
  have hm0 := cb H b lam (lam - sr H b m) m (by abel) heq (dom v lam hv0 hv hpos)
    (dom w _ hw0 hw hwpos)
  rw [hm0, ah, sub_zero] at hw
  obtain ⟨a, ha⟩ := cc H b v lam hv w (ad H b v lam hv hpos w (hle hwN))
    (weightSpace_le_genWeightSpace V _ ((mem_weightSpace _ _).mpr hw))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hw0 (by rw [ha, zero_smul])
  have hva : v = a⁻¹ • w := by
    rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  rw [hva]
  exact N.smul_mem _ hwN

end OMA.P_mo_509133

theorem OMA.solution : type_of% @OMA.S_mo_509133.main := by
  intro g _ _ _ _ V _ _ _ _ _ H _ b v hv
  unfold OMA.S_mo_509133.IsHighestWeightVector at hv
  obtain ⟨hv0, ⟨lam, hlam⟩, hpos⟩ := hv
  have : Nontrivial (LieSubmodule.lieSpan ℂ g ({v} : Set V)) :=
    ⟨⟨⟨v, LieSubmodule.subset_lieSpan rfl⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
  refine LieModule.IsIrreducible.mk (fun N hN => ?_)
  have hN' : N.map (LieSubmodule.lieSpan ℂ g ({v} : Set V)).incl ≠ ⊥ := by
    intro h0
    apply hN
    rw [LieSubmodule.eq_bot_iff] at h0 ⊢
    intro x hx
    exact Subtype.ext (h0 _ ((LieSubmodule.mem_map _).mpr ⟨x, hx, rfl⟩))
  have hle : N.map (LieSubmodule.lieSpan ℂ g ({v} : Set V)).incl ≤
      LieSubmodule.lieSpan ℂ g ({v} : Set V) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := (LieSubmodule.mem_map _).mp hy
    exact x.2
  have hvN := OMA.P_mo_509133.core H b v lam hv0 hlam hpos _ hN' hle
  have h2 : LieSubmodule.lieSpan ℂ g ({v} : Set V) ≤
      N.map (LieSubmodule.lieSpan ℂ g ({v} : Set V)).incl :=
    LieSubmodule.lieSpan_le.mpr (by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hvN)
  rw [eq_top_iff]
  intro y _
  obtain ⟨y', hy', hyy⟩ := (LieSubmodule.mem_map _).mp (h2 y.2)
  have hy2 : y' = y := Subtype.ext hyy
  rw [← hy2]
  exact hy'
