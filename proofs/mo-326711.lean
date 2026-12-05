import OMAStatements.S_mo_326711

open OMA.S_mo_326711

namespace OMA.P_mo_326711

universe u v

theorem mem_cs {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G) (x : ι → G) (g : G) :
    g ∈ commonStabilizer H x ↔ ∀ i, (x i)⁻¹ * g * x i ∈ H i := by
  simp [commonStabilizer, Subgroup.mem_iInf]

theorem key {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G) (x : ι → G) (a b : G) :
    a⁻¹ * b ∈ commonStabilizer H x ↔
      ∀ i, (QuotientGroup.mk (a * x i) : G ⧸ H i) = QuotientGroup.mk (b * x i) := by
  rw [mem_cs]
  refine forall_congr' fun i => ?_
  rw [QuotientGroup.eq]
  have : (a * x i)⁻¹ * (b * x i) = (x i)⁻¹ * (a⁻¹ * b) * x i := by group
  rw [this]

def f {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G) (x : ι → G) (g : G) :
    ↥(MulAction.orbit G (tuplePoint H x)) :=
  ⟨fun i => QuotientGroup.mk (g * x i), ⟨g, rfl⟩⟩

theorem part1 (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ι : Type v) (H : ι → Subgroup G) (x : ι → G) :
    ∃ e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)),
        Continuous e ∧
        (∀ (g : G) (i : ι), (e (QuotientGroup.mk g)).val i = QuotientGroup.mk (g * x i)) ∧
        ∀ (g : G) (z : G ⧸ commonStabilizer H x), (e (g • z)).val = g • (e z).val := by
  have hf : ∀ a b : G, (QuotientGroup.leftRel (commonStabilizer H x)) a b → f H x a = f H x b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    apply Subtype.ext
    funext i
    exact (key H x a b).mp hab i
  have hbij : Function.Bijective (Quotient.lift (f H x) hf) := by
    constructor
    · intro p q
      refine Quotient.inductionOn₂ p q ?_
      intro a b hab
      apply Quotient.sound
      show (QuotientGroup.leftRel (commonStabilizer H x)) a b
      rw [QuotientGroup.leftRel_apply, key]
      intro i
      exact congrFun (congrArg Subtype.val hab) i
    · rintro ⟨y, g, rfl⟩
      exact ⟨Quotient.mk _ g, rfl⟩
  refine ⟨Equiv.ofBijective _ hbij, ?_, ?_, ?_⟩
  · show Continuous (Quotient.lift (f H x) hf)
    apply Continuous.quotient_lift
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_quot_mk.comp (continuous_mul_const (x i))
  · intro g i
    rfl
  · intro g z
    refine Quotient.inductionOn z ?_
    intro a
    funext i
    show (QuotientGroup.mk (g * a * x i) : G ⧸ H i) = QuotientGroup.mk (g * (a * x i))
    rw [mul_assoc]

theorem part2 (G : Type u) [Group G] (H K : Subgroup G) :
    (∀ y : (G ⧸ H) × (G ⧸ K), y ∈ MulAction.orbit G (identityPair H K)) ↔
        ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  constructor
  · intro hy g
    obtain ⟨a, ha⟩ := hy (QuotientGroup.mk 1, QuotientGroup.mk g)
    have h1 : (QuotientGroup.mk (a * 1) : G ⧸ H) = QuotientGroup.mk 1 :=
      congrArg Prod.fst ha
    have h2 : (QuotientGroup.mk (a * 1) : G ⧸ K) = QuotientGroup.mk g :=
      congrArg Prod.snd ha
    rw [QuotientGroup.eq] at h1 h2
    refine ⟨a, ?_, a⁻¹ * g, ?_, by group⟩
    · have := H.inv_mem h1
      simpa using this
    · simpa using h2
  · intro hg
    rintro ⟨y1, y2⟩
    induction y1 using QuotientGroup.induction_on with
    | H a =>
    induction y2 using QuotientGroup.induction_on with
    | H b =>
    obtain ⟨h, hh, k, hk, hhk⟩ := hg (a⁻¹ * b)
    refine ⟨a * h, ?_⟩
    have e1 : (QuotientGroup.mk (a * h * 1) : G ⧸ H) = QuotientGroup.mk a := by
      rw [QuotientGroup.eq]
      have : (a * h * 1)⁻¹ * a = h⁻¹ := by group
      rw [this]
      exact H.inv_mem hh
    have e2 : (QuotientGroup.mk (a * h * 1) : G ⧸ K) = QuotientGroup.mk b := by
      rw [QuotientGroup.eq]
      have : (a * h * 1)⁻¹ * b = k := by
        have hb : b = a * (h * k) := by rw [hhk]; group
        rw [hb]; group
      rw [this]
      exact hk
    exact Prod.ext e1 e2

end OMA.P_mo_326711

theorem OMA.solution : type_of% @OMA.S_mo_326711.main := by
  exact ⟨fun G _ _ _ ι H x => OMA.P_mo_326711.part1 G ι H x,
    fun G _ H K => OMA.P_mo_326711.part2 G H K⟩
