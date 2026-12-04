import OMAStatements.S_mo_327841
import Mathlib

namespace OMA.X_mo_327841
open OMA.S_mo_327841 Representation

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  (H : Subgroup G)

noncomputable def blk [Fintype H] (a : G) : Module.End ℂ V := ∑ h : H, ρ (a * h * a⁻¹)

lemma blk_eq [Fintype H] (a : G) : blk ρ H a = ρ a * (∑ h : H, ρ h) * ρ a⁻¹ := by
  unfold blk
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [map_mul, map_mul]

lemma blk_mul [Fintype H] (a : G) (h0 : H) : blk ρ H (a * h0) = blk ρ H a := by
  unfold blk
  refine Fintype.sum_equiv (MulAut.conj h0).toEquiv _ _ (fun h => ?_)
  congr 1
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
    Subgroup.coe_mul, Subgroup.coe_inv]
  group

lemma blk_coset [Fintype H] (a b : G) (hab : (a : G ⧸ H) = b) : blk ρ H a = blk ρ H b := by
  have hm : a⁻¹ * b ∈ H := QuotientGroup.eq.mp hab
  have : b = a * (⟨a⁻¹ * b, hm⟩ : H) := by simp
  rw [this, blk_mul]

lemma conj_blk [Fintype H] (g a : G) : ρ g * blk ρ H a * ρ g⁻¹ = blk ρ H (g * a) := by
  rw [blk_eq, blk_eq, map_mul, mul_inv_rev, map_mul]
  simp only [mul_assoc]

end OMA.X_mo_327841

open OMA.S_mo_327841 OMA.X_mo_327841 Representation Module in
theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  intro G V _ _ _ _ _ ρ _ H r hr
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  set T := ρ.asAlgebraHom (cosetAverage H r) with hT
  have hT' : T = (Nat.card H : ℂ)⁻¹ • ∑ q, blk ρ H (r q) := by
    rw [hT]
    unfold cosetAverage blk
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    exact asAlgebraHom_single_one ρ _
  have hconj : ∀ g, ρ g * T * ρ g⁻¹ = T := by
    intro g
    rw [hT', mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    simp_rw [conj_blk]
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun q => ?_)
    apply blk_coset
    rw [MulAction.toPerm_apply, hr]
    conv_rhs => rw [← hr q]
    rfl
  have hcomm : ∀ g, ρ g * T = T * ρ g := by
    intro g
    calc ρ g * T = ρ g * T * (ρ g⁻¹ * ρ g) := by
          rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = T * ρ g := by rw [← mul_assoc, hconj]
  let f : IntertwiningMap ρ ρ := LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ T
    (fun g v => by
      have := congrArg (fun F : Module.End ℂ V => F v) (hcomm g)
      simp only [Module.End.mul_apply] at this
      exact this.symm)
  obtain ⟨μ, hμ⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 f
  have hTμ : T = μ • (1 : Module.End ℂ V) := by
    ext v
    have := congrArg (fun F : IntertwiningMap ρ ρ => F v) hμ
    rw [LinearMap.smul_apply, Module.End.one_apply]
    rw [show T v = f v from rfl, ← this]
    simp [Algebra.algebraMap_eq_smul_one]
  -- the trace
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  letI : Invertible (Fintype.card H : ℂ) := invertibleOfNonzero hcard
  have hproj := isProj_averageMap (ρ.comp H.subtype)
  have htrS : LinearMap.trace ℂ V (∑ h : H, ρ h) =
      (Fintype.card H : ℂ) * finrank ℂ (invariants (ρ.comp H.subtype)) := by
    have h1 := hproj.trace
    have h2 : averageMap (ρ.comp H.subtype) = (Fintype.card H : ℂ)⁻¹ • ∑ h : H, ρ h := by
      simp only [averageMap, GroupAlgebra.average, map_smul, map_sum, asAlgebraHom_single_one,
        MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, invOf_eq_inv]
      congr 1
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [MonoidAlgebra.of_apply, asAlgebraHom_single_one]
      rfl
    rw [h2, map_smul, smul_eq_mul] at h1
    rw [← h1]
    field_simp
  have htr : LinearMap.trace ℂ V T =
      (H.index : ℂ) * finrank ℂ (invariants (ρ.comp H.subtype)) := by
    rw [hT', map_smul, map_sum]
    have : ∀ q, LinearMap.trace ℂ V (blk ρ H (r q)) = LinearMap.trace ℂ V (∑ h : H, ρ h) := by
      intro q
      rw [blk_eq, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
        one_mul]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, htrS, Subgroup.index, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, nsmul_eq_mul, smul_eq_mul]
    field_simp
  have hnt : Nontrivial V := by
    have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
    exact this
  have hdim : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [hTμ, map_smul, LinearMap.trace_one, smul_eq_mul] at htr
  rw [hTμ]
  congr 1
  field_simp
  rw [htr]
