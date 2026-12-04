import OMAStatements.S_mo_326711
import Mathlib

/-!
Part A: a⁻¹ * b lies in the common stabilizer exactly when a and b move the tuple of cosets to the
same point, so the orbit map g ↦ g • tuple descends to a continuous bijection from G ⧸ S onto the
orbit, equivariant and given by the stated formula.
Part B: the product of two coset spaces is one orbit exactly when G = H * K, by comparing cosets.
-/

open OMA.S_mo_326711 in
theorem OMA.solution : type_of% @OMA.S_mo_326711.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ ι H x
    have K : ∀ a b : G, a⁻¹ * b ∈ commonStabilizer H x ↔
        a • tuplePoint H x = b • tuplePoint H x := by
      intro a b
      rw [commonStabilizer, Subgroup.mem_iInf, funext_iff]
      refine forall_congr' fun i => ?_
      rw [Subgroup.mem_comap]
      show (MulAut.conj (x i)).symm (a⁻¹ * b) ∈ H i ↔
        (QuotientGroup.mk (a * x i) : G ⧸ H i) = QuotientGroup.mk (b * x i)
      rw [QuotientGroup.eq, MulAut.conj_symm_apply]
      have : (a * x i)⁻¹ * (b * x i) = (x i)⁻¹ * (a⁻¹ * b) * x i := by group
      rw [this]
    let e0 : G ⧸ commonStabilizer H x → ↥(MulAction.orbit G (tuplePoint H x)) :=
      Quotient.lift (fun g => ⟨g • tuplePoint H x, MulAction.mem_orbit _ _⟩)
        (fun a b hab => Subtype.ext ((K a b).mp (QuotientGroup.leftRel_apply.mp hab)))
    have inj : Function.Injective e0 := by
      intro p q hpq
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      exact QuotientGroup.eq.mpr ((K a b).mpr (congrArg Subtype.val hpq))
    have surj : Function.Surjective e0 := by
      rintro ⟨y, hy⟩
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
      exact ⟨QuotientGroup.mk g, rfl⟩
    have hf : Continuous (fun g : G => g • tuplePoint H x) :=
      continuous_pi fun i => QuotientGroup.continuous_mk.comp (continuous_mul_const (x i))
    refine ⟨Equiv.ofBijective e0 ⟨inj, surj⟩, ?_, ?_, ?_⟩
    · exact (hf.subtype_mk _).quotient_lift _
    · intro g i
      rfl
    · intro g z
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
      exact mul_smul g a (tuplePoint H x)
  · intro G _ H K
    constructor
    · intro hall g
      obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp
        (hall ((QuotientGroup.mk 1 : G ⧸ H), (QuotientGroup.mk g : G ⧸ K)))
      have h1 : (QuotientGroup.mk (a * 1) : G ⧸ H) = QuotientGroup.mk 1 := congrArg Prod.fst ha
      have h2 : (QuotientGroup.mk (a * 1) : G ⧸ K) = QuotientGroup.mk g := congrArg Prod.snd ha
      rw [QuotientGroup.eq, mul_one, mul_one] at h1
      rw [QuotientGroup.eq, mul_one] at h2
      exact ⟨a, inv_mem_iff.mp h1, a⁻¹ * g, h2, mul_inv_cancel_left a g⟩
    · rintro hg ⟨p, q⟩
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨h, hh, k, hk, hhk⟩ := hg (p⁻¹ * q)
      refine MulAction.mem_orbit_iff.mpr ⟨p * h, ?_⟩
      show ((QuotientGroup.mk (p * h * 1) : G ⧸ H), (QuotientGroup.mk (p * h * 1) : G ⧸ K)) =
        ((QuotientGroup.mk p : G ⧸ H), (QuotientGroup.mk q : G ⧸ K))
      rw [Prod.mk.injEq, mul_one]
      have hq : q = p * (h * k) := by rw [hhk]; group
      refine ⟨QuotientGroup.eq.mpr ?_, QuotientGroup.eq.mpr ?_⟩
      · have e1 : (p * h)⁻¹ * p = h⁻¹ := by group
        rw [e1]
        exact H.inv_mem hh
      · have e2 : (p * h)⁻¹ * q = k := by rw [hq]; group
        rw [e2]
        exact hk
