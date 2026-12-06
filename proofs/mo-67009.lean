import OMAStatements.S_mo_67009

/-!
# Proof of MathOverflow 67009 (Group-algebra complement for Ann(I) in kG / Ann(End_k(V)))

For a field `k`, finite group `G` with `(Fintype.card G : k) ≠ 0`, and finite-dimensional
`k`-representation `ρ : Representation k G V`, let `e = (|G|⁻¹ : k) • ∑ g : G, single g 1` be
the central averaging idempotent in `MonoidAlgebra k G`. Every `x : MonoidAlgebra k G` satisfies
`x * e = ε x • e` and `e * x = ε x • e`, where `ε` is the augmentation `MonoidAlgebra.lift k k G 1`.
Hence `L = {π (c • e) | c : k}` is a two-sided ideal of `QuotAlg ρ`, and `e` splits every
element `h` as `ε h • e + (h - ε h • e)`, giving `IsCompl L (annI ρ)`.
-/

namespace OMA.P_mo_67009

open OMA.S_mo_67009

private noncomputable def aug (k G : Type) [Field k] [Group G] : MonoidAlgebra k G →ₐ[k] k :=
  MonoidAlgebra.lift k k G (1 : G →* k)

private lemma aug_single {k G : Type} [Field k] [Group G] (g : G) (c : k) :
    aug k G (MonoidAlgebra.single g c) = c := by
  simp [aug, MonoidAlgebra.lift_single]

private noncomputable def avgIdem (k G : Type) [Field k] [Group G] [Fintype G] :
    MonoidAlgebra k G :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, MonoidAlgebra.single g (1 : k)

private lemma aug_avgIdem {k G : Type} [Field k] [Group G] [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) :
    aug k G (avgIdem k G) = 1 := by
  simp only [avgIdem, map_smul, map_sum, aug_single, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hcard

private lemma single_mul_avgIdem {k G : Type} [Field k] [Group G] [Fintype G] (g : G) (c : k) :
    MonoidAlgebra.single g c * avgIdem k G = c • avgIdem k G := by
  have hsmul : ∀ x : G, MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : k) := by
    intro x
    ext y
    simp
  calc MonoidAlgebra.single g c * avgIdem k G
      = (Fintype.card G : k)⁻¹ • ∑ h : G,
          MonoidAlgebra.single g c * MonoidAlgebra.single h (1 : k) := by
            dsimp [avgIdem]
            rw [mul_smul_comm, Finset.mul_sum]
    _ = (Fintype.card G : k)⁻¹ • ∑ h : G, MonoidAlgebra.single (g * h) c := by
          simp_rw [MonoidAlgebra.single_mul_single, mul_one]
    _ = (Fintype.card G : k)⁻¹ • ∑ h : G, c • MonoidAlgebra.single (g * h) (1 : k) := by
          simp_rw [hsmul]
    _ = c • ((Fintype.card G : k)⁻¹ • ∑ h : G, MonoidAlgebra.single (g * h) (1 : k)) := by
          rw [← Finset.smul_sum, smul_comm]
    _ = c • avgIdem k G := by
          dsimp [avgIdem]
          congr 2
          exact Fintype.sum_equiv (Equiv.mulLeft g) _
            (fun x => MonoidAlgebra.single x (1 : k)) (fun _ => rfl)

private lemma avgIdem_mul_single {k G : Type} [Field k] [Group G] [Fintype G] (g : G) (c : k) :
    avgIdem k G * MonoidAlgebra.single g c = c • avgIdem k G := by
  have hsmul : ∀ x : G, MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : k) := by
    intro x
    ext y
    simp
  calc avgIdem k G * MonoidAlgebra.single g c
      = (Fintype.card G : k)⁻¹ • ∑ h : G,
          MonoidAlgebra.single h (1 : k) * MonoidAlgebra.single g c := by
            dsimp [avgIdem]
            rw [smul_mul_assoc, Finset.sum_mul]
    _ = (Fintype.card G : k)⁻¹ • ∑ h : G, MonoidAlgebra.single (h * g) c := by
          simp_rw [MonoidAlgebra.single_mul_single, one_mul]
    _ = (Fintype.card G : k)⁻¹ • ∑ h : G, c • MonoidAlgebra.single (h * g) (1 : k) := by
          simp_rw [hsmul]
    _ = c • ((Fintype.card G : k)⁻¹ • ∑ h : G, MonoidAlgebra.single (h * g) (1 : k)) := by
          rw [← Finset.smul_sum, smul_comm]
    _ = c • avgIdem k G := by
          dsimp [avgIdem]
          congr 2
          exact Fintype.sum_equiv (Equiv.mulRight g) _
            (fun x => MonoidAlgebra.single x (1 : k)) (fun _ => rfl)

private lemma mul_avgIdem {k G : Type} [Field k] [Group G] [Fintype G] (x : MonoidAlgebra k G) :
    x * avgIdem k G = aug k G x • avgIdem k G := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [add_mul, map_add, add_smul, ih₁, ih₂]
  | single g c => rw [aug_single, single_mul_avgIdem]

private lemma avgIdem_mul {k G : Type} [Field k] [Group G] [Fintype G] (x : MonoidAlgebra k G) :
    avgIdem k G * x = aug k G x • avgIdem k G := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [mul_add, map_add, add_smul, ih₁, ih₂]
  | single g c => rw [aug_single, avgIdem_mul_single]

private lemma endAction_id {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id =
      aug k G h • (LinearMap.id : Module.End k V) := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
  | single g c =>
    simp only [endActionAlgHom, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
      OneHom.coe_mk, aug_single, MulOpposite.unop_smul, MulOpposite.unop_op]
    ext v
    simp [conjLinearMap]

private lemma quot_smul_mk {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (c : k) (h : MonoidAlgebra k G) :
    (annEnd ρ).ringCon.mk' (c • h) = (annEnd ρ).ringCon.mk' (algebraMap k (MonoidAlgebra k G) c * h) := by
  rw [Algebra.smul_def]

end OMA.P_mo_67009

theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hcard
  let π := (OMA.S_mo_67009.annEnd ρ).ringCon.mk'
  let e := OMA.P_mo_67009.avgIdem k G
  let L_ideal : TwoSidedIdeal (OMA.S_mo_67009.QuotAlg ρ) :=
    TwoSidedIdeal.mk'
      {x : OMA.S_mo_67009.QuotAlg ρ | ∃ c : k, x = π (c • e)}
      ⟨0, by simp [π]⟩
      (by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by rw [add_smul, map_add]⟩)
      (by
        rintro _ ⟨c, rfl⟩
        exact ⟨-c, by rw [neg_smul, map_neg]⟩)
      (by
        rintro x _ ⟨c, rfl⟩
        obtain ⟨a, rfl⟩ := (OMA.S_mo_67009.annEnd ρ).ringCon.mk'_surjective x
        refine ⟨OMA.P_mo_67009.aug k G a * c, ?_⟩
        rw [← map_mul, mul_smul_comm, OMA.P_mo_67009.mul_avgIdem, smul_smul, mul_comm])
      (by
        rintro _ y ⟨c, rfl⟩
        obtain ⟨a, rfl⟩ := (OMA.S_mo_67009.annEnd ρ).ringCon.mk'_surjective y
        refine ⟨c * OMA.P_mo_67009.aug k G a, ?_⟩
        rw [← map_mul, smul_mul_assoc, OMA.P_mo_67009.avgIdem_mul, smul_smul])
  refine ⟨L_ideal, ?_⟩
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr (le_bot_iff.mp ?_), codisjoint_iff.mpr (top_le_iff.mp ?_)⟩
  · intro x hx
    rcases hx with ⟨hxL, hxA⟩
    change x - 0 ∈ {z : OMA.S_mo_67009.QuotAlg ρ | ∃ c : k, z = π (c • e)} at hxL
    rw [sub_zero] at hxL
    rcases hxL with ⟨c, rfl⟩
    have hid : MulOpposite.unop (OMA.S_mo_67009.endActionAlgHom ρ (c • e)) LinearMap.id = 0 :=
      hxA (c • e) (by rw [sub_zero])
    rw [OMA.P_mo_67009.endAction_id, map_smul, OMA.P_mo_67009.aug_avgIdem hcard, smul_eq_mul,
      mul_one] at hid
    by_cases hnt : Nontrivial V
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hcv : (c • (LinearMap.id : Module.End k V)) v = 0 := by rw [hid]; simp
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_zero] at hcv
      rcases hcv with rfl | rfl
      · simp [π]
      · exact absurd rfl hv
    · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
      have hker : c • e ∈ OMA.S_mo_67009.annEnd ρ := by
        rw [OMA.S_mo_67009.annEnd, TwoSidedIdeal.mem_ker]
        apply MulOpposite.unop_injective
        ext f v
        exact Subsingleton.elim _ _
      have hzero : π (c • e) = 0 := by
        change (OMA.S_mo_67009.annEnd ρ).ringCon.mk' (c • e) =
          (OMA.S_mo_67009.annEnd ρ).ringCon.mk' 0
        apply Quotient.sound
        exact ((OMA.S_mo_67009.annEnd ρ).rel_iff _ _).mpr (by simpa using hker)
      rw [hzero]
      exact TwoSidedIdeal.zero_mem ⊥
  · intro x _
    obtain ⟨h, rfl⟩ := (OMA.S_mo_67009.annEnd ρ).ringCon.mk'_surjective x
    have hy : π (OMA.P_mo_67009.aug k G h • e) ∈ L_ideal := by
      change π (OMA.P_mo_67009.aug k G h • e) - 0 ∈
        {z : OMA.S_mo_67009.QuotAlg ρ | ∃ c : k, z = π (c • e)}
      rw [sub_zero]
      exact ⟨_, rfl⟩
    have hz : π (h - OMA.P_mo_67009.aug k G h • e) ∈ OMA.S_mo_67009.annI ρ := by
      intro h' hh'
      rw [sub_zero] at hh'
      have hrel : (OMA.S_mo_67009.annEnd ρ).ringCon h' (h - OMA.P_mo_67009.aug k G h • e) :=
        Quotient.exact hh'
      have hmem : h' - (h - OMA.P_mo_67009.aug k G h • e) ∈ OMA.S_mo_67009.annEnd ρ :=
        ((OMA.S_mo_67009.annEnd ρ).rel_iff _ _).mp hrel
      rw [OMA.S_mo_67009.annEnd, TwoSidedIdeal.mem_ker] at hmem
      have heq : OMA.S_mo_67009.endActionAlgHom ρ h' =
          OMA.S_mo_67009.endActionAlgHom ρ (h - OMA.P_mo_67009.aug k G h • e) :=
        sub_eq_zero.mp (by simpa [map_sub] using hmem)
      rw [heq, OMA.P_mo_67009.endAction_id, map_sub, map_smul,
        OMA.P_mo_67009.aug_avgIdem hcard, smul_eq_mul, mul_one, sub_self, zero_smul]
    have hsum : π (OMA.P_mo_67009.aug k G h • e) + π (h - OMA.P_mo_67009.aug k G h • e) = π h := by
      rw [← map_add, add_sub_cancel]
    rw [← hsum]
    have hleL : L_ideal ≤ L_ideal ⊔ OMA.S_mo_67009.annI ρ := le_sup_left
    have hleA : OMA.S_mo_67009.annI ρ ≤ L_ideal ⊔ OMA.S_mo_67009.annI ρ := le_sup_right
    exact TwoSidedIdeal.add_mem _ (hleL hy) (hleA hz)
