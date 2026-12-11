import OMAReductions.R_opg_coloring_random_subgraphs_R2

/-!
The average chromatic number of a random half-subgraph is monotone under spanning graph
inclusion: an edge set of a supergraph decomposes uniquely into its edges from the
smaller graph and its remaining edges. Thus it suffices to bound the expectation
on an edge-minimal spanning subgraph that retains the original chromatic number.
Its degrees may lie on either side of the threshold for the original graph.
-/

namespace OMA.R_opg_coloring_random_subgraphs_R2_H1_R1

open Finset SimpleGraph S_opg_coloring_random_subgraphs

private theorem sum_powerset_split {E : Type*} [DecidableEq E] {A B : Finset E}
    (hAB : A ⊆ B) (f : Finset E → ℝ) :
    (∑ S ∈ B.powerset, f S) = ∑ U ∈ A.powerset, ∑ T ∈ (B \ A).powerset, f (U ∪ T) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij' (fun p _ => p.1 ∪ p.2) (fun S _ => (S ∩ A, S \ A))
  · intro p hp
    obtain ⟨hU, hT⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset
      ((Finset.mem_powerset.mp hU).trans hAB)
      ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset))
  · intro S hS
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left A (Finset.mem_powerset.mp hS))⟩
  · rintro ⟨U, T⟩ hp
    obtain ⟨hU, hT⟩ := Finset.mem_product.mp hp
    have hu := Finset.mem_powerset.mp hU
    have ht := Finset.mem_powerset.mp hT
    apply Prod.ext <;> ext e
    · have hta : e ∈ T → e ∉ A := fun he => (Finset.mem_sdiff.mp (ht he)).2
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨he, ha⟩ => he.elim id (fun he => (hta he ha).elim), fun he => ⟨Or.inl he, hu he⟩⟩
    · have hta : e ∈ T → e ∉ A := fun he => (Finset.mem_sdiff.mp (ht he)).2
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨he, ha⟩ => he.elim (fun he => (ha (hu he)).elim) id,
        fun he => ⟨Or.inr he, hta he⟩⟩
  · intro S _
    ext e
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : e ∈ A <;> simp [h]
  · intros
    rfl

/-- The uniform powerset average is monotone under spanning graph inclusion. -/
theorem expected_mono {V : Type*} [Fintype V] [DecidableEq V] {F G : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel G.Adj] (hFG : F ≤ G) :
    expectedChromaticHalf F ≤ expectedChromaticHalf G := by
  classical
  let φ (U : Finset (Sym2 V)) : ℝ :=
    ((fromEdgeSet (U : Set (Sym2 V))).chromaticNumber.toNat : ℝ)
  have hE : F.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hFG
  have hcard : F.edgeFinset.card + (G.edgeFinset \ F.edgeFinset).card = G.edgeFinset.card := by
    rw [Finset.card_sdiff_of_subset hE, Nat.add_sub_of_le (Finset.card_le_card hE)]
  have hsum :
      (∑ U ∈ F.edgeFinset.powerset, ∑ _T ∈ (G.edgeFinset \ F.edgeFinset).powerset, φ U) ≤
        ∑ U ∈ F.edgeFinset.powerset, ∑ T ∈ (G.edgeFinset \ F.edgeFinset).powerset, φ (U ∪ T) := by
    apply Finset.sum_le_sum
    intro U _
    apply Finset.sum_le_sum
    intro T _
    have hle : fromEdgeSet (U : Set (Sym2 V)) ≤ fromEdgeSet ((U ∪ T : Finset _) : Set _) :=
      fromEdgeSet_mono (fun _ he => Finset.mem_union_left _ he)
    have hfin : (fromEdgeSet ((U ∪ T : Finset _) : Set (Sym2 V))).chromaticNumber ≠ ⊤ :=
      ((fromEdgeSet ((U ∪ T : Finset _) : Set (Sym2 V))).chromaticNumber_le_card.trans_lt
        (by simp)).ne
    exact Nat.cast_le.mpr (ENat.toNat_le_toNat (chromaticNumber_mono _ hle) hfin)
  change (∑ U ∈ F.edgeFinset.powerset, φ U) / 2 ^ F.edgeFinset.card ≤
    (∑ S ∈ G.edgeFinset.powerset, φ S) / 2 ^ G.edgeFinset.card
  rw [sum_powerset_split hE φ, ← hcard, pow_add]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ∑ U ∈ F.edgeFinset.powerset, ∑ _T ∈ (G.edgeFinset \ F.edgeFinset).powerset, φ U := by
      rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.mul_sum, mul_comm]
    _ ≤ _ := hsum

/-- A chromatic minimum keeps the chromatic number and loses it in every proper spanning subgraph. -/
theorem minimal_chromatic_subgraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ F ≤ G, F.chromaticNumber = G.chromaticNumber ∧
      ∀ J < F, J.chromaticNumber < F.chromaticNumber := by
  classical
  let _ : WellFoundedLT (SimpleGraph V) := ⟨Finite.wellFounded_of_trans_of_irrefl _⟩
  obtain ⟨F, hFG, hF⟩ := exists_minimal_le_of_wellFoundedLT
    (fun J : SimpleGraph V => J.chromaticNumber = G.chromaticNumber) G rfl
  refine ⟨F, hFG, hF.1, fun J hJF => ?_⟩
  apply lt_of_le_of_ne (chromaticNumber_mono _ hJF.le)
  intro hj
  exact hJF.ne (hF.eq_of_le (hj.trans hF.1) hJF.le)

/-- Low-degree spanning graphs whose every proper spanning subgraph needs fewer colors. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 ≤ G.chromaticNumber →
    (∀ J < G, J.chromaticNumber < G.chromaticNumber) →
    (∀ v, G.degree v ≤ G.chromaticNumber.toNat ^ 2) →
    c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) <
      expectedChromaticHalf G

/-- High-degree spanning graphs whose every proper spanning subgraph needs fewer colors. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 ≤ G.chromaticNumber →
    (∀ J < G, J.chromaticNumber < G.chromaticNumber) →
    (∃ v, G.chromaticNumber.toNat ^ 2 < G.degree v) →
    c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) <
      expectedChromaticHalf G

theorem main : H1 → H2 → OMA.R_opg_coloring_random_subgraphs_R2.H1 := by
  rintro ⟨a, ha, hlow⟩ ⟨b, hb, hhigh⟩
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro V _ _ G _ hG _
  obtain ⟨F, hFG, hχ, hcrit⟩ := minimal_chromatic_subgraph G
  let _ : DecidableRel F.Adj := Classical.decRel _
  have hF : 2 ≤ F.chromaticNumber := hχ ▸ hG
  have hfinite : F.chromaticNumber ≠ ⊤ := (F.chromaticNumber_le_card.trans_lt (by simp)).ne
  have hnat : 2 ≤ F.chromaticNumber.toNat := by
    apply ENat.natCast_le_natCast.mp
    rwa [ENat.natCast_toNat hfinite]
  have hlog : 0 < Real.log (F.chromaticNumber.toNat : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < F.chromaticNumber.toNat by omega))
  have hscale {d : ℝ} (hd : min a b ≤ d) :
      min a b * (F.chromaticNumber.toNat : ℝ) / Real.log (F.chromaticNumber.toNat : ℝ) ≤
        d * (F.chromaticNumber.toNat : ℝ) / Real.log (F.chromaticNumber.toNat : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) hlog.le
  rw [← hχ]
  apply lt_of_lt_of_le _ (expected_mono hFG)
  by_cases hdeg : ∀ v, F.degree v ≤ F.chromaticNumber.toNat ^ 2
  · exact (hscale (min_le_left a b)).trans_lt (hlow V F hF hcrit hdeg)
  · push Not at hdeg
    exact (hscale (min_le_right a b)).trans_lt (hhigh V F hF hcrit hdeg)

end OMA.R_opg_coloring_random_subgraphs_R2_H1_R1
