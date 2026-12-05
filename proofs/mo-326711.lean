import OMAStatements.S_mo_326711
import Mathlib

/-!
# Proof for mo-326711: Homogeneous space for intersection of subgroups

1. Identifies `commonStabilizer H x` with the stabilizer of `tuplePoint H x` under the left
   diagonal action of `G`, constructing the continuous equivariant bijection from
   `G ⧸ commonStabilizer H x` onto `MulAction.orbit G (tuplePoint H x)`.
2. Characterizes transitivity of the diagonal action on `(G ⧸ H) × (G ⧸ K)` by `G = H * K`.
-/

open OMA.S_mo_326711

universe u v

private lemma mem_commonStabilizer_iff {G : Type u} [Group G] {ι : Type v}
    (H : ι → Subgroup G) (x : ι → G) (g : G) :
    g ∈ commonStabilizer H x ↔ g • tuplePoint H x = tuplePoint H x := by
  simp only [commonStabilizer, Subgroup.mem_iInf, Subgroup.mem_comap,
    MulEquiv.coe_toMonoidHom, MulAut.conj_symm_apply]
  constructor
  · intro hg
    funext i
    change QuotientGroup.mk (g * x i) = QuotientGroup.mk (x i)
    rw [QuotientGroup.eq]
    have hinv : ((g * x i)⁻¹ * x i)⁻¹ = (x i)⁻¹ * g * x i := by group
    rw [← Subgroup.inv_mem_iff, hinv]
    exact hg i
  · intro h i
    have hi := congrFun h i
    change QuotientGroup.mk (g * x i) = QuotientGroup.mk (x i) at hi
    rw [QuotientGroup.eq] at hi
    have hinv : (x i)⁻¹ * g * x i = ((g * x i)⁻¹ * x i)⁻¹ := by group
    rw [hinv, Subgroup.inv_mem_iff]
    exact hi

private lemma mk_eq_iff_orbit {G : Type u} [Group G] {ι : Type v}
    (H : ι → Subgroup G) (x : ι → G) (g₁ g₂ : G) :
    (QuotientGroup.mk g₁ : G ⧸ commonStabilizer H x) = QuotientGroup.mk g₂ ↔
      g₁ • tuplePoint H x = g₂ • tuplePoint H x := by
  rw [QuotientGroup.eq, mem_commonStabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- Proof of `OMA.S_mo_326711.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_326711.main := by
  constructor
  · intro G _ _ _ ι H x
    let S := commonStabilizer H x
    let toF : (G ⧸ S) → ↥(MulAction.orbit G (tuplePoint H x)) :=
      Quotient.lift (fun g : G => ⟨g • tuplePoint H x, g, rfl⟩) fun g₁ g₂ hrel => by
        apply Subtype.ext
        exact (mk_eq_iff_orbit H x g₁ g₂).mp (Quotient.sound hrel)
    have hbij : Function.Bijective toF := by
      constructor
      · intro z₁ z₂ h
        induction z₁ using Quotient.inductionOn' with | h g₁ =>
        induction z₂ using Quotient.inductionOn' with | h g₂ =>
        change (QuotientGroup.mk g₁ : G ⧸ S) = QuotientGroup.mk g₂
        rw [mk_eq_iff_orbit]
        exact congrArg Subtype.val h
      · rintro ⟨y, g, rfl⟩
        exact ⟨QuotientGroup.mk g, rfl⟩
    let e : (G ⧸ S) ≃ ↥(MulAction.orbit G (tuplePoint H x)) := Equiv.ofBijective toF hbij
    refine ⟨e, ?_, ?_, ?_⟩
    · refine Continuous.subtype_mk ?_ _
      rw [(@isQuotientMap_quotient_mk' G _ (QuotientGroup.leftRel S)).continuous_iff]
      change Continuous (fun g : G => g • tuplePoint H x)
      refine continuous_pi fun i => ?_
      change Continuous (fun g : G => (QuotientGroup.mk (g * x i) : G ⧸ H i))
      exact QuotientGroup.continuous_mk.comp (continuous_mul_right (x i))
    · intro g i
      rfl
    · intro g z
      induction z using Quotient.inductionOn' with | h a =>
      change (g * a) • tuplePoint H x = g • (a • tuplePoint H x)
      exact mul_smul g a (tuplePoint H x)
  · intro G _ H K
    constructor
    · intro hall g
      obtain ⟨a, ha⟩ := hall (QuotientGroup.mk g⁻¹, QuotientGroup.mk 1)
      have ha1 : (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk g⁻¹ := by
        simpa [identityPair] using congrArg Prod.fst ha
      have ha2 : (QuotientGroup.mk a : G ⧸ K) = QuotientGroup.mk 1 := by
        simpa [identityPair] using congrArg Prod.snd ha
      rw [QuotientGroup.eq] at ha1 ha2
      have hH : g * a ∈ H := by
        have hinv : (a⁻¹ * g⁻¹)⁻¹ = g * a := by group
        rw [← hinv]
        exact H.inv_mem ha1
      have hK : a⁻¹ ∈ K := by
        have ha' : a ∈ K := by simpa using K.inv_mem ha2
        exact K.inv_mem ha'
      exact ⟨g * a, hH, a⁻¹, hK, by group⟩
    · rintro hmul ⟨y₁, y₂⟩
      induction y₁ using Quotient.inductionOn' with | h g₁ =>
      induction y₂ using Quotient.inductionOn' with | h g₂ =>
      obtain ⟨h, hH, k, hK, hmul_eq⟩ := hmul (g₁⁻¹ * g₂)
      refine ⟨g₁ * h, ?_⟩
      ext
      · change QuotientGroup.mk ((g₁ * h) * 1) = QuotientGroup.mk g₁
        rw [mul_one, QuotientGroup.eq]
        have heq : (g₁ * h)⁻¹ * g₁ = h⁻¹ := by group
        rw [heq]
        exact H.inv_mem hH
      · change QuotientGroup.mk ((g₁ * h) * 1) = QuotientGroup.mk g₂
        rw [mul_one, QuotientGroup.eq]
        have heq : (g₁ * h)⁻¹ * g₂ = k := by
          calc
            (g₁ * h)⁻¹ * g₂ = h⁻¹ * (g₁⁻¹ * g₂) := by group
            _ = h⁻¹ * (h * k) := by rw [hmul_eq]
            _ = k := by group
        rw [heq]
        exact hK
