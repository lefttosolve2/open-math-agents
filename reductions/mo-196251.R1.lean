import OMAStatements.S_mo_196251

-- Reduction mo-196251.R1 of Is there a Noetherian profinite group of infinite rank?
-- Credit: @para1lel

namespace OMA.R_mo_196251_R1

private theorem quotient_rank_le {G : Type} [Group G] [TopologicalSpace G]
    {H : Subgroup G} (hClosed : IsClosed (H : Set G)) {n k p : ℕ} [Fact p.Prime]
    (hGen : OMA.S_mo_196251.TopGen H n) :
    letI : TopologicalSpace (Multiplicative (Fin k → ZMod p)) := ⊥
    ∀ f : H →* Multiplicative (Fin k → ZMod p),
      Continuous f → Function.Surjective f → k ≤ n := by
  classical
  let _ : TopologicalSpace (Multiplicative (Fin k → ZMod p)) := ⊥
  let _ : DiscreteTopology (Multiplicative (Fin k → ZMod p)) := ⟨rfl⟩
  intro f hf hSurj
  obtain ⟨s, hsCard, hsClosure⟩ := hGen
  have hsH (x : G) (hx : x ∈ s) : x ∈ H := by
    change x ∈ (H : Set G)
    rw [← hsClosure]
    exact subset_closure (Subgroup.subset_closure hx)
  let images : Finset (Fin k → ZMod p) :=
    s.attach.image fun x : {x // x ∈ s} => Multiplicative.toAdd (f ⟨x.val, hsH x.val x.property⟩)
  let span := Submodule.span (ZMod p) (images : Set (Fin k → ZMod p))
  let P : Subgroup H :=
    { carrier := {x | Multiplicative.toAdd (f x) ∈ span}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change Multiplicative.toAdd (f (x * y)) ∈ span
        rw [map_mul]
        exact span.add_mem hx hy
      inv_mem' := by
        intro x hx
        change Multiplicative.toAdd (f x⁻¹) ∈ span
        rw [map_inv]
        exact span.neg_mem hx }
  have hClosedP : IsClosed (P : Set H) :=
    (isClosed_discrete (s := {x | Multiplicative.toAdd x ∈ span})).preimage hf
  have hClosedMap : IsClosed (P.map H.subtype : Set G) :=
    hClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hClosedP
  have hImages : (s : Set G) ⊆ P.map H.subtype := by
    intro x hx
    refine ⟨⟨x, hsH x hx⟩, Submodule.subset_span ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨x, hx⟩, by simp, rfl⟩
  have hH : (H : Set G) ⊆ P.map H.subtype := by
    rw [← hsClosure]
    exact closure_minimal (((P.map H.subtype).closure_le).mpr hImages) hClosedMap
  have hSpan : span = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := hSurj (Multiplicative.ofAdd x)
    obtain ⟨z, hz, hzy⟩ := hH y.property
    have hEq : z = y := Subtype.ext hzy
    subst z
    change Multiplicative.toAdd (f y) ∈ span at hz
    simpa [hy] using hz
  have hRank := finrank_span_finset_le_card (R := ZMod p) images
  change Module.finrank (ZMod p) span ≤ images.card at hRank
  rw [hSpan, finrank_top, Module.finrank_pi] at hRank
  have hSize : images.card ≤ s.card := by
    exact Finset.card_image_le.trans (by simp)
  exact (by simpa using hRank : k ≤ images.card).trans (hSize.trans hsCard)

/-- Construct a profinite group with ACC on closed subgroups and elementary abelian
quotients of arbitrarily large rank among its closed subgroups. The quotients are
discrete, and their primes may vary with the witness. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
    WellFounded (fun H K : ClosedSubgroup G => K < H) ∧
    ∀ k : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (H : Subgroup G), IsClosed (H : Set G) ∧
      letI : TopologicalSpace (Multiplicative (Fin k → ZMod p)) := ⊥
      ∃ f : H →* Multiplicative (Fin k → ZMod p), Continuous f ∧ Function.Surjective f

/-- ACC on closed subgroups implies finite topological generation of each closed subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    WellFounded (fun H K : ClosedSubgroup G => K < H) →
    ∀ H : Subgroup G, IsClosed (H : Set G) → ∃ n, OMA.S_mo_196251.TopGen H n

theorem main : H1 → H2 → type_of% @OMA.S_mo_196251.main := by
  intro hConstruction hACCGen
  obtain ⟨G, _, _, _, _, _, _, hACC, hQuotients⟩ := hConstruction
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hACCGen G hACC, ?_⟩
  rintro ⟨n, hn⟩
  obtain ⟨p, _, H, hClosed, f, hf, hSurj⟩ := hQuotients (n + 1)
  exact Nat.not_succ_le_self n (quotient_rank_le hClosed (hn H hClosed) f hf hSurj)

end OMA.R_mo_196251_R1
