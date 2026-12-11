import OMAStatements.S_mo_409415

-- Reduction mo-409415.R1: transfer to C([0,1], ℝ), where it suffices to separate
-- the part in the closure of the forbidden set by closed convex sets.

namespace OMA.R_mo_409415_R1

open Set Cardinal

universe u

/-- The real Banach–Mazur embedding theorem for separable Banach spaces in `Type`. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X], Nonempty (X →ₗᵢ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ))

/-- Closed convex separation in the universal space, for points in the closure of the
forbidden set. There is no compactness requirement on the separating pieces. -/
def H2 : Prop :=
  ∀ (B C : Set (C(Set.Icc (0 : ℝ) 1, ℝ))), LinearIndependent ℝ (fun x : B => x.1) →
    Cardinal.mk ↥B < OMA.S_mo_409415.boundingCardinal → C ⊆ B → C.Countable →
    B ⊆ closure C →
    ∃ D : ℕ → Set (C(Set.Icc (0 : ℝ) 1, ℝ)),
      (∀ n, IsClosed (D n) ∧ Convex ℝ (D n) ∧ D n ⊆ Cᶜ) ∧
      B \ C ⊆ ⋃ n, D n

section

private theorem smallEmbedding (h : H1) (X : Type u) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X] :
    Nonempty (X →ₗᵢ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  obtain ⟨f, _, hf⟩ := exists_nat_nat_continuous_surjective_of_completeSpace X
  let : Small.{0} X := small_of_surjective hf
  let Y : Type := Shrink X
  let e : Y ≃ X := (equivShrink X).symm
  let := e.normedAddCommGroup
  let := e.normedSpace ℝ
  let ei : Y ≃ᵢ X := ⟨e, fun _ _ => rfl⟩
  let : CompleteSpace Y := ei.completeSpace
  let : TopologicalSpace.SeparableSpace Y :=
    .of_denseRange (ei.symm ∘ TopologicalSpace.denseSeq X)
      (ei.symm.surjective.denseRange.comp (TopologicalSpace.denseRange_denseSeq X)
        ei.symm.continuous)
  obtain ⟨g⟩ := h Y
  let el : Y ≃ₗᵢ[ℝ] X := ⟨e.linearEquiv ℝ, fun _ => rfl⟩
  exact ⟨g.comp el.symm.toLinearIsometry⟩

private theorem compactCover {E : Type} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [Nonempty E] (B : Set E)
    (hB : Cardinal.mk ↥B < OMA.S_mo_409415.boundingCardinal) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧ B ⊆ ⋃ n, K n := by
  classical
  obtain ⟨f, hf, hsurj⟩ := exists_nat_nat_continuous_surjective_of_completeSpace E
  let liftPoint : B → (ℕ → ℕ) := fun x => (hsurj (x : E)).choose
  have hlift (x : B) : f (liftPoint x) = (x : E) := (hsurj (x : E)).choose_spec
  have hA : Cardinal.mk ↥(range liftPoint) < OMA.S_mo_409415.boundingCardinal :=
    lt_of_le_of_lt (Cardinal.mk_range_le (f := liftPoint)) hB
  have hK : ∃ K : ℕ → Set (ℕ → ℕ), (∀ n, IsCompact (K n)) ∧
      range liftPoint ⊆ ⋃ n, K n := by
    by_contra hn
    apply not_le_of_gt hA
    unfold OMA.S_mo_409415.boundingCardinal
    exact csInf_le' ⟨range liftPoint, rfl, hn⟩
  obtain ⟨K, hKc, hKcov⟩ := hK
  refine ⟨fun n => f '' K n, fun n => (hKc n).image hf, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hKcov (mem_range_self (⟨x, hx⟩ : B)))
  exact mem_iUnion.mpr ⟨n, liftPoint ⟨x, hx⟩, hn, hlift ⟨x, hx⟩⟩

private theorem exteriorCover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (C : Set E) :
    ∃ D : ℕ → Set E, (∀ n, IsClosed (D n) ∧ Convex ℝ (D n) ∧ D n ⊆ Cᶜ) ∧
      (closure C)ᶜ ⊆ ⋃ n, D n := by
  classical
  by_cases hout : ((closure C)ᶜ : Set E).Nonempty
  · let I := {p : E × ℝ // 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ (closure C)ᶜ}
    have hball (x : E) (hx : x ∈ (closure C)ᶜ) : ∃ r, 0 < r ∧
        Metric.closedBall x r ⊆ (closure C)ᶜ := by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
      exact ⟨r / 2, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
    obtain ⟨x, hx⟩ := hout
    obtain ⟨r, hr⟩ := hball x hx
    let : Nonempty I := ⟨⟨(x, r), hr⟩⟩
    have hcov : (closure C)ᶜ ⊆ ⋃ i : I, Metric.ball i.1.1 i.1.2 := by
      intro y hy
      obtain ⟨t, ht⟩ := hball y hy
      exact mem_iUnion.mpr ⟨⟨(y, t), ht⟩, Metric.mem_ball_self ht.1⟩
    have hL : IsLindelof ((closure C)ᶜ : Set E) := HereditarilyLindelofSpace.isLindelof _
    obtain ⟨f, hf⟩ := hL.indexed_countable_subcover (fun i : I => Metric.ball i.1.1 i.1.2)
      (fun _ => Metric.isOpen_ball) hcov
    refine ⟨fun n => Metric.closedBall (f n).1.1 (f n).1.2, ?_, ?_⟩
    · intro n
      exact ⟨Metric.isClosed_closedBall, convex_closedBall _ _,
        (f n).2.2.trans (compl_subset_compl.mpr subset_closure)⟩
    · intro y hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hf hy)
      exact mem_iUnion.mpr ⟨n, Metric.ball_subset_closedBall hn⟩
  · refine ⟨fun _ => ∅, fun _ => ⟨isClosed_empty, convex_empty, empty_subset _⟩, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp hout]
    exact empty_subset _

private theorem universalCover (h : H2) (B C : Set (C(Set.Icc (0 : ℝ) 1, ℝ)))
    (hind : LinearIndependent ℝ (fun x : B => x.1))
    (hB : Cardinal.mk ↥B < OMA.S_mo_409415.boundingCardinal)
    (hCB : C ⊆ B) (hC : C.Countable) :
    ∃ K : ℕ → Set (C(Set.Icc (0 : ℝ) 1, ℝ)),
      (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧ K n ⊆ Cᶜ) ∧
      B \ C ⊆ ⋃ n, K n := by
  classical
  let B₀ := B ∩ closure C
  have hsub : B₀ ⊆ B := inter_subset_left
  have hind₀ : LinearIndependent ℝ (fun x : B₀ => x.1) :=
    hind.comp (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hB₀ := lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) hB
  obtain ⟨D, hD, hDc⟩ := h B₀ C hind₀ hB₀
    (subset_inter hCB subset_closure) hC inter_subset_right
  obtain ⟨F, hF, hFc⟩ := exteriorCover C
  obtain ⟨L, hL, hLc⟩ := compactCover B hB
  let G (n : ℕ) := if n.unpair.1 = 0 then D n.unpair.2 else F n.unpair.2
  have hG (n : ℕ) : IsClosed (G n) ∧ Convex ℝ (G n) ∧ G n ⊆ Cᶜ := by
    by_cases hn : n.unpair.1 = 0
    · simpa [G, hn] using hD n.unpair.2
    · simpa [G, hn] using hF n.unpair.2
  have hGc : B \ C ⊆ ⋃ n, G n := by
    intro x hx
    by_cases hc : x ∈ closure C
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (hDc ⟨⟨hx.1, hc⟩, hx.2⟩)
      exact mem_iUnion.mpr ⟨Nat.pair 0 n, by simpa [G] using hn⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (hFc hc)
      exact mem_iUnion.mpr ⟨Nat.pair 1 n, by simpa [G] using hn⟩
  let M (n : ℕ) := closure (convexHull ℝ (L n))
  have hMsub (n : ℕ) : L n ⊆ M n := (subset_convexHull ℝ _).trans subset_closure
  have hM (n : ℕ) : IsCompact (M n) :=
    ((hL n).totallyBounded.convexHull.closure).isCompact_of_isClosed isClosed_closure
  refine ⟨fun n => M n.unpair.1 ∩ G n.unpair.2, ?_, ?_⟩
  · intro n
    exact ⟨(hM _).inter_right (hG _).1,
      (convex_convexHull ℝ _).closure.inter (hG _).2.1,
      inter_subset_right.trans (hG _).2.2⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hLc hx.1)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hGc hx)
    exact mem_iUnion.mpr ⟨Nat.pair i j, by simpa using (show x ∈ M i ∩ G j from
      ⟨hMsub i hi, hj⟩)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_409415.main := by
  classical
  intro h₁ h₂ X _ _ _ _ B hind hB C hCB hC
  obtain ⟨f⟩ := smallEmbedding h₁ X
  have hind' : LinearIndepOn ℝ f B :=
    hind.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)
  have hcard : Cardinal.mk ↥(f '' B) < OMA.S_mo_409415.boundingCardinal := by
    apply Cardinal.lift_lt.mp
    rw [Cardinal.mk_image_eq_lift f B f.injective, Cardinal.lift_id']
    exact hB
  obtain ⟨K, hK, hKcov⟩ := universalCover h₂ (f '' B) (f '' C) hind'.id_image
    hcard (image_mono hCB) (hC.image f)
  refine ⟨fun n => f ⁻¹' K n, ?_, ?_⟩
  · intro n
    refine ⟨f.isometry.isClosedEmbedding.isCompact_preimage (hK n).1,
      (hK n).2.1.linear_preimage f.toLinearMap, ?_⟩
    exact fun x hx hxC => (hK n).2.2 hx (mem_image_of_mem f hxC)
  · intro x hx
    have hx' : f x ∈ (f '' B) \ (f '' C) := by
      refine ⟨mem_image_of_mem f hx.1, ?_⟩
      rintro ⟨y, hy, heq⟩
      exact hx.2 (f.injective heq ▸ hy)
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hKcov hx')
    exact mem_iUnion.mpr ⟨n, hn⟩

end

end OMA.R_mo_409415_R1
