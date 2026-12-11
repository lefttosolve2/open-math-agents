import OMAReductions.R_opg_coloring_random_subgraphs_R1

namespace OMA.R_opg_coloring_random_subgraphs_R1_H2_R1

open Finset SimpleGraph OMA.S_opg_coloring_random_subgraphs

private lemma sum_powerset_embedding {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (a : Finset A) (b : Finset B) (hab : a.map e ⊆ b)
    (f : Finset B → ℝ) :
    (∑ s ∈ a.powerset, ∑ t ∈ (b \ a.map e).powerset, f (s.map e ∪ t)) =
      ∑ u ∈ b.powerset, f u := by
  classical
  let inside := a.map e
  let outside := b \ inside
  have hsplit (u : Finset B) :
      (a.filter fun x => e x ∈ u).map e = u ∩ inside := by
    ext x
    simp only [inside, mem_map, mem_filter, mem_inter]
    aesop
  have hin (s : Finset A) (t : Finset B) (hs : s ⊆ a) (ht : t ⊆ outside) :
      (s.map e ∪ t) ∩ inside = s.map e := by
    have hs' : s.map e ⊆ inside := map_subset_map.mpr hs
    ext x
    simp only [mem_inter, mem_union]
    have hx (h : x ∈ t) : x ∉ inside := (mem_sdiff.mp (ht h)).2
    aesop
  have hout (s : Finset A) (t : Finset B) (hs : s ⊆ a) (ht : t ⊆ outside) :
      (s.map e ∪ t) \ inside = t := by
    have hs' : s.map e ⊆ inside := map_subset_map.mpr hs
    ext x
    simp only [mem_sdiff, mem_union]
    have hx (h : x ∈ t) : x ∉ inside := (mem_sdiff.mp (ht h)).2
    exact ⟨fun ⟨hm, hni⟩ => hm.resolve_left (fun he => hni (hs' he)),
      fun ht' => ⟨Or.inr ht', hx ht'⟩⟩
  rw [← Finset.sum_product' a.powerset outside.powerset (fun s t => f (s.map e ∪ t))]
  refine Finset.sum_nbij'
    (fun p : Finset A × Finset B => p.1.map e ∪ p.2)
    (fun u => (a.filter (fun x => e x ∈ u), u \ inside)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hs, ht⟩ := mem_product.mp hp
    apply mem_powerset.mpr
    exact union_subset (Subset.trans (map_subset_map.mpr (mem_powerset.mp hs)) hab)
      (Subset.trans (mem_powerset.mp ht) sdiff_subset)
  · intro u hu
    refine mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _), mem_powerset.mpr ?_⟩
    exact sdiff_subset_sdiff (mem_powerset.mp hu) (Subset.rfl)
  · rintro ⟨s, t⟩ hp
    obtain ⟨hs, ht⟩ := mem_product.mp hp
    refine Prod.ext (Finset.map_injective e ?_) (hout s t (mem_powerset.mp hs) (mem_powerset.mp ht))
    rw [hsplit, hin s t (mem_powerset.mp hs) (mem_powerset.mp ht)]
  · intro u _
    rw [hsplit]
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto

private noncomputable def chromaticEdges {V : Type*} (s : Finset (Sym2 V)) : ℝ :=
  ((fromEdgeSet (s : Set (Sym2 V))).chromaticNumber.toNat : ℝ)

/-- Restrict the uniform edge subset to the embedded edges. Every such restriction has the
same number of extensions, and colors of an extension restrict to colors of the smaller graph. -/
private lemma expected_mono_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ↪g H) :
    expectedChromaticHalf G ≤ expectedChromaticHalf H := by
  classical
  let e := f.toEmbedding.sym2Map
  let a := G.edgeFinset
  let b := H.edgeFinset
  let t := b \ a.map e
  have hab : a.map e ⊆ b := by
    intro edge hedge
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hedge
    exact mem_edgeFinset.mpr (f.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp hx))
  have hc (s : Finset (Sym2 V)) (r : Finset (Sym2 W)) :
      chromaticEdges s ≤ chromaticEdges (s.map e ∪ r) := by
    let F : fromEdgeSet (s : Set (Sym2 V)) →g fromEdgeSet ((s.map e ∪ r : Finset (Sym2 W)) : Set (Sym2 W)) :=
      ⟨f, by
        intro x y h
        obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj (s := (s : Set (Sym2 V)))).mp h
        exact (fromEdgeSet_adj (s := ((s.map e ∪ r : Finset (Sym2 W)) : Set (Sym2 W)))).mpr
          ⟨mem_union_left _ (mem_map.mpr ⟨_, hmem, rfl⟩),
          fun h => hne (f.injective h)⟩⟩
    have hfin : (fromEdgeSet ((s.map e ∪ r : Finset (Sym2 W)) : Set (Sym2 W))).chromaticNumber ≠ ⊤ :=
      ne_of_lt (chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _))
    simpa only [chromaticEdges, Nat.cast_le] using
      ENat.toNat_le_toNat (chromaticNumber_mono_of_hom F) hfin
  have hcard : t.card + a.card = b.card := by
    simpa [t] using card_sdiff_add_card_eq_card hab
  have hsum : (2 : ℝ) ^ t.card * (∑ s ∈ a.powerset, chromaticEdges s) ≤
      ∑ u ∈ b.powerset, chromaticEdges u := by
    rw [← sum_powerset_embedding e a b hab, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    calc
      (2 : ℝ) ^ t.card * chromaticEdges s = ∑ _r ∈ t.powerset, chromaticEdges s := by
        rw [Finset.sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ r ∈ t.powerset, chromaticEdges (s.map e ∪ r) :=
        Finset.sum_le_sum fun r _ => hc s r
  change (∑ s ∈ a.powerset, chromaticEdges s) / (2 : ℝ) ^ a.card ≤
    (∑ u ∈ b.powerset, chromaticEdges u) / (2 : ℝ) ^ b.card
  rw [← hcard, pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [mul_left_comm, mul_comm, mul_assoc] using
    mul_le_mul_of_nonneg_right hsum (show (0 : ℝ) ≤ 2 ^ a.card by positivity)

/-- A vertex-critical graph has strictly smaller chromatic number on every proper induced subgraph. -/
private def VertexCritical {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    (H ↪g G) → Fintype.card W < Fintype.card V → H.chromaticNumber < G.chromaticNumber

private lemma exists_vertexCritical {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      (H.chromaticNumber = G.chromaticNumber) ∧ Nonempty (H ↪g G) ∧ VertexCritical H := by
  classical
  let P (n : ℕ) := ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    Fintype.card W = n ∧ H.chromaticNumber = G.chromaticNumber ∧ Nonempty (H ↪g G)
  have hex : ∃ n, P n := ⟨Fintype.card V, V, inferInstance, G, rfl, rfl, ⟨RelEmbedding.refl _⟩⟩
  obtain ⟨W, hW, H, hcard, hχ, ⟨f⟩⟩ := Nat.find_spec hex
  refine ⟨W, hW, H, hχ, ⟨f⟩, ?_⟩
  intro U hU K e hsize
  refine lt_of_le_of_ne (chromaticNumber_mono_of_hom e.toHom) ?_
  intro heq
  exact Nat.find_min hex (hcard ▸ hsize) ⟨U, hU, K, rfl, heq.trans hχ, ⟨f.comp e⟩⟩

/-- The polynomial-order regime, where a logarithmic loss in graph order can be absorbed into
 a logarithmic loss in chromatic number. -/
def H1 : Prop :=
  ∃ m : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ G.chromaticNumber → VertexCritical G → Fintype.card V ≤ G.chromaticNumber.toNat ^ 2 →
    (G.chromaticNumber.toNat : ℝ) <
      ((m : ℝ) + 1) * (Real.log (G.chromaticNumber.toNat : ℝ) * expectedChromaticHalf G)

/-- The large-order regime, where criticality is available but the order exceeds the square of
 the chromatic number. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ G.chromaticNumber → VertexCritical G → G.chromaticNumber.toNat ^ 2 < Fintype.card V →
    (G.chromaticNumber.toNat : ℝ) <
      ((m : ℝ) + 1) * (Real.log (G.chromaticNumber.toNat : ℝ) * expectedChromaticHalf G)

theorem main : H1 → H2 → OMA.R_opg_coloring_random_subgraphs_R1.H2 := by
  rintro ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
  refine ⟨max m₁ m₂, ?_⟩
  intro V _ _ G _ hG
  classical
  obtain ⟨W, _, H, hχ, ⟨f⟩, hcrit⟩ := exists_vertexCritical G
  let : DecidableEq W := Classical.decEq W
  let : DecidableRel H.Adj := Classical.decRel H.Adj
  have hH : 2 ≤ H.chromaticNumber := hχ ▸ hG
  have ht : (2 : ℕ) ≤ H.chromaticNumber.toNat :=
    ENat.toNat_le_toNat hH
      (ne_of_lt (H.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)))
  have hlog : 0 ≤ Real.log (H.chromaticNumber.toNat : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ H.chromaticNumber.toNat by omega))
  have hnonneg : 0 ≤ expectedChromaticHalf H := by
    unfold expectedChromaticHalf
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have grow (m : ℕ) (hm : m ≤ max m₁ m₂)
      (bound : (H.chromaticNumber.toNat : ℝ) <
        ((m : ℝ) + 1) * (Real.log (H.chromaticNumber.toNat : ℝ) * expectedChromaticHalf H)) :
      (H.chromaticNumber.toNat : ℝ) < ((max m₁ m₂ : ℕ) + (1 : ℝ)) *
        (Real.log (H.chromaticNumber.toNat : ℝ) * expectedChromaticHalf G) := by
    have hm' : (m : ℝ) + 1 ≤ ((max m₁ m₂ : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    refine bound.trans_le ((mul_le_mul_of_nonneg_right hm' (mul_nonneg hlog hnonneg)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (expected_mono_of_embedding f) hlog) (by positivity)
  rw [← hχ]
  by_cases hsmall : Fintype.card W ≤ H.chromaticNumber.toNat ^ 2
  · exact grow m₁ (le_max_left _ _) (h₁ W H hH hcrit hsmall)
  · exact grow m₂ (le_max_right _ _) (h₂ W H hH hcrit (lt_of_not_ge hsmall))

end OMA.R_opg_coloring_random_subgraphs_R1_H2_R1
