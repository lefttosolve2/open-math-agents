import OMAStatements.S_mo_67009
import Mathlib

open OMA.S_mo_67009

theorem OMA.heps67009 {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id =
      (MonoidAlgebra.lift k k G (1 : G →* k) h) • LinearMap.id := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
  | single g c =>
    simp only [endActionAlgHom, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
      OneHom.coe_mk, MonoidHom.one_apply, MulOpposite.unop_smul, MulOpposite.unop_op,
      LinearMap.smul_apply, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp [conjLinearMap]

theorem OMA.sumL67009 {k G : Type} [Field k] [Group G] [Fintype G] (a : MonoidAlgebra k G) :
    a * (∑ g : G, MonoidAlgebra.single g (1 : k))
      = (MonoidAlgebra.lift k k G (1 : G →* k) a) • ∑ g : G, MonoidAlgebra.single g (1 : k) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [add_mul, map_add, add_smul, iha, ihb]
  | single h c =>
    rw [Finset.mul_sum, MonoidAlgebra.lift_single, Finset.smul_sum]
    simp only [MonoidAlgebra.single_mul_single, mul_one, MonoidHom.one_apply, smul_eq_mul,
      MonoidAlgebra.smul_single]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)

theorem OMA.sumR67009 {k G : Type} [Field k] [Group G] [Fintype G] (a : MonoidAlgebra k G) :
    (∑ g : G, MonoidAlgebra.single g (1 : k)) * a
      = (MonoidAlgebra.lift k k G (1 : G →* k) a) • ∑ g : G, MonoidAlgebra.single g (1 : k) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => rw [mul_add, map_add, add_smul, iha, ihb]
  | single h c =>
    rw [Finset.sum_mul, MonoidAlgebra.lift_single, Finset.smul_sum]
    simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one, MonoidHom.one_apply,
      smul_eq_mul, MonoidAlgebra.smul_single]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hcard
  classical
  obtain ⟨s, hs⟩ : ∃ s : MonoidAlgebra k G, s = ∑ g : G, MonoidAlgebra.single g (1 : k) :=
    ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : MonoidAlgebra k G, e0 = (Fintype.card G : k)⁻¹ • s := ⟨_, rfl⟩
  have hεs : MonoidAlgebra.lift k k G (1 : G →* k) s = (Fintype.card G : k) := by
    rw [hs, map_sum]
    simp
  have hεe : MonoidAlgebra.lift k k G (1 : G →* k) e0 = 1 := by
    rw [he0, map_smul, hεs, smul_eq_mul, inv_mul_cancel₀ hcard]
  have hL : ∀ a : MonoidAlgebra k G,
      a * e0 = (MonoidAlgebra.lift k k G (1 : G →* k) a) • e0 := by
    intro a
    rw [he0, mul_smul_comm, hs, OMA.sumL67009, smul_comm]
  have hR : ∀ a : MonoidAlgebra k G,
      e0 * a = (MonoidAlgebra.lift k k G (1 : G →* k) a) • e0 := by
    intro a
    rw [he0, smul_mul_assoc, hs, OMA.sumR67009, smul_comm]
  have hidem : e0 * e0 = e0 := by rw [hL, hεe, one_smul]
  have hπ : ∀ a b : MonoidAlgebra k G,
      (annEnd ρ).ringCon.mk' a = (annEnd ρ).ringCon.mk' b
        ↔ endActionAlgHom ρ a = endActionAlgHom ρ b := by
    intro a b
    constructor
    · intro hh
      have hrel : (annEnd ρ).ringCon a b := Quotient.exact hh
      have hmem : a - b ∈ annEnd ρ := ((annEnd ρ).rel_iff a b).mp hrel
      rw [annEnd, TwoSidedIdeal.mem_ker] at hmem
      exact sub_eq_zero.mp (by simpa [map_sub] using hmem)
    · intro hh
      have hmem : a - b ∈ annEnd ρ := by
        rw [annEnd, TwoSidedIdeal.mem_ker]
        simp [map_sub, hh]
      exact Quotient.sound (((annEnd ρ).rel_iff a b).mpr hmem)
  have hmemI : ∀ x : QuotAlg ρ, x ∈ annI ρ ↔ ∀ h : MonoidAlgebra k G,
      (annEnd ρ).ringCon.mk' h = x → MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = 0 := by
    intro x
    unfold annI
    simp only [TwoSidedIdeal.mem_mk', Set.mem_setOf_eq]
  obtain ⟨e, he⟩ : ∃ e : QuotAlg ρ, e = (annEnd ρ).ringCon.mk' e0 := ⟨_, rfl⟩
  have hecomm : ∀ y : QuotAlg ρ, y * e = e * y := by
    intro y
    obtain ⟨a, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective y
    rw [he, ← map_mul, ← map_mul, hL, hR]
  have heidem : e * e = e := by rw [he, ← map_mul, hidem]
  obtain ⟨L, hmemL⟩ : ∃ L : TwoSidedIdeal (QuotAlg ρ), ∀ x, x ∈ L ↔ x * e = x :=
    ⟨TwoSidedIdeal.mk' {x | x * e = x} (zero_mul e)
      (fun {x y} (hx : x * e = x) (hy : y * e = y) =>
        show (x + y) * e = x + y by rw [add_mul, hx, hy])
      (fun {x} (hx : x * e = x) => show (-x) * e = -x by rw [neg_mul, hx])
      (fun {x y} (hy : y * e = y) => show x * y * e = x * y by rw [mul_assoc, hy])
      (fun {x y} (hx : x * e = x) =>
        show x * y * e = x * y by rw [mul_assoc, hecomm y, ← mul_assoc, hx]),
      fun x => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x⟩
  refine ⟨L, ?_, ?_⟩
  · intro J hJL hJI x hx
    have hxL : x * e = x := (hmemL x).1 (hJL hx)
    have hxI := (hmemI x).1 (hJI hx)
    obtain ⟨a, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
    have h0 := hxI a rfl
    rw [OMA.heps67009] at h0
    have hx2 : (annEnd ρ).ringCon.mk' a = (annEnd ρ).ringCon.mk'
        ((MonoidAlgebra.lift k k G (1 : G →* k) a) • e0) := by
      rw [← hL a, map_mul, ← he]
      exact hxL.symm
    have h1 : ∀ w : V, (MonoidAlgebra.lift k k G (1 : G →* k) a) • w = 0 := by
      intro w
      have h2 := congrArg (fun T : Module.End k V => T w) h0
      simpa using h2
    rw [TwoSidedIdeal.mem_bot, hx2, ← map_zero ((annEnd ρ).ringCon.mk'), hπ, map_smul, map_zero]
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_smul, MulOpposite.unop_zero]
    ext f v
    simp only [LinearMap.smul_apply, LinearMap.zero_apply]
    exact h1 _
  · intro J hLJ hIJ y _
    have heL : e ∈ L := (hmemL e).2 heidem
    have h1e : (1 - e) ∈ annI ρ := by
      rw [hmemI]
      intro h hh
      have h3 : (annEnd ρ).ringCon.mk' h = (annEnd ρ).ringCon.mk' (1 - e0) := by
        rw [hh, map_sub, map_one, he]
      rw [(hπ _ _).1 h3, OMA.heps67009, map_sub, map_one, hεe, sub_self, zero_smul]
    have h1 : (1 : QuotAlg ρ) ∈ J := by
      have h4 := J.add_mem (hLJ heL) (hIJ h1e)
      rw [add_sub_cancel] at h4
      exact h4
    have h5 := J.mul_mem_left y 1 h1
    rw [mul_one] at h5
    exact h5
