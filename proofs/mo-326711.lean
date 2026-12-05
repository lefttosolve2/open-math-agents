import OMAStatements.S_mo_326711
import Mathlib

open OMA.S_mo_326711

universe u v

lemma OMA.mem_cs {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G) (x : ι → G) (s : G) :
    s ∈ commonStabilizer H x ↔ ∀ i, (x i)⁻¹ * s * x i ∈ H i := by
  simp [commonStabilizer, Subgroup.mem_iInf]

lemma OMA.part1 (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ι : Type v) (H : ι → Subgroup G) (x : ι → G) :
    ∃ e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)),
      Continuous e ∧
      (∀ (g : G) (i : ι), (e (QuotientGroup.mk g)).val i = QuotientGroup.mk (g * x i)) ∧
      ∀ (g : G) (z : G ⧸ commonStabilizer H x), (e (g • z)).val = g • (e z).val := by
  let F : G → ↥(MulAction.orbit G (tuplePoint H x)) :=
    fun g => ⟨fun i => QuotientGroup.mk (g * x i), ⟨g, rfl⟩⟩
  have hF : ∀ a b : G, (QuotientGroup.leftRel (commonStabilizer H x)) a b → F a = F b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply, OMA.mem_cs] at hab
    apply Subtype.ext
    funext i
    show (QuotientGroup.mk (a * x i) : G ⧸ H i) = QuotientGroup.mk (b * x i)
    rw [QuotientGroup.eq]
    have := hab i
    simpa [mul_assoc] using this
  let f : G ⧸ commonStabilizer H x → ↥(MulAction.orbit G (tuplePoint H x)) :=
    Quotient.lift F hF
  have hinj : Function.Injective f := by
    intro z w
    induction z using Quotient.inductionOn with | _ a => ?_
    induction w using Quotient.inductionOn with | _ b => ?_
    intro h
    apply Quotient.sound
    show (QuotientGroup.leftRel (commonStabilizer H x)) a b
    rw [QuotientGroup.leftRel_apply, OMA.mem_cs]
    intro i
    have h1 : (QuotientGroup.mk (a * x i) : G ⧸ H i) = QuotientGroup.mk (b * x i) :=
      congrFun (congrArg Subtype.val h) i
    rw [QuotientGroup.eq] at h1
    simpa [mul_assoc] using h1
  have hsurj : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    exact ⟨QuotientGroup.mk g, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_, ?_, ?_⟩
  · show Continuous f
    apply Continuous.quotient_lift
    exact Continuous.subtype_mk
      (continuous_pi fun i =>
        QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)) _
  · intro g i
    rfl
  · intro g z
    induction z using Quotient.inductionOn with | _ a => ?_
    funext i
    show (QuotientGroup.mk (g * a * x i) : G ⧸ H i) = QuotientGroup.mk (g * (a * x i))
    rw [mul_assoc]

lemma OMA.part2 (G : Type u) [Group G] (H K : Subgroup G) :
    (∀ y : (G ⧸ H) × (G ⧸ K), y ∈ MulAction.orbit G (identityPair H K)) ↔
      ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  constructor
  · intro hy g
    obtain ⟨g', hg'⟩ := hy (QuotientGroup.mk 1, QuotientGroup.mk g)
    have h1 : (QuotientGroup.mk (g' * 1) : G ⧸ H) = QuotientGroup.mk 1 :=
      congrArg Prod.fst hg'
    have h2 : (QuotientGroup.mk (g' * 1) : G ⧸ K) = QuotientGroup.mk g :=
      congrArg Prod.snd hg'
    rw [QuotientGroup.eq] at h1 h2
    refine ⟨g', ?_, g'⁻¹ * g, ?_, by group⟩
    · have := H.inv_mem h1
      simpa using this
    · simpa using h2
  · intro hg y
    obtain ⟨a', b'⟩ := y
    induction a' using Quotient.inductionOn with | _ a => ?_
    induction b' using Quotient.inductionOn with | _ b => ?_
    obtain ⟨h, hh, k, hk, hhk⟩ := hg (a⁻¹ * b)
    refine ⟨a * h, ?_⟩
    apply Prod.ext
    · show (QuotientGroup.mk (a * h * 1) : G ⧸ H) = QuotientGroup.mk a
      rw [QuotientGroup.eq]
      have : (a * h * 1)⁻¹ * a = h⁻¹ := by group
      rw [this]
      exact H.inv_mem hh
    · show (QuotientGroup.mk (a * h * 1) : G ⧸ K) = QuotientGroup.mk b
      rw [QuotientGroup.eq]
      have : (a * h * 1)⁻¹ * b = k := by
        rw [mul_one, mul_inv_rev, mul_assoc, ← hhk, inv_mul_cancel_left]
      rw [this]
      exact hk

theorem OMA.solution : type_of% @OMA.S_mo_326711.main := by
  exact ⟨OMA.part1, OMA.part2⟩
