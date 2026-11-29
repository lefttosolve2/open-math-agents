import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H1

Iterative minimum-degree core extraction for any dense finite family of four-point lines in `ℝ²`.
-/

namespace Erdos101CoreExtract

open EuclideanGeometry
open scoped Classical

lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ affineSpan ℝ ({p, q} : Set ℝ²)) (hb : b ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    affineSpan ℝ ({a, b} : Set ℝ²) = affineSpan ℝ ({p, q} : Set ℝ²) := by
  have hle : affineSpan ℝ ({a, b} : Set ℝ²) ≤ affineSpan ℝ ({p, q} : Set ℝ²) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hdir_le : (affineSpan ℝ ({a, b} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hfin2 : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (affineSpan ℝ ({a, b} : Set ℝ²)).direction =
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfin1.trans hfin2.symm)
  refine le_antisymm hle fun x hx => ?_
  have hmem : x -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    rw [hdir_eq]
    exact AffineSubspace.vsub_mem_direction hx ha
  simpa [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hmem
      (subset_affineSpan ℝ ({a, b} : Set ℝ²) (Set.mem_insert a {b}))

lemma determined_line_eq_of_two_mem {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ { affineSpan ℝ ({p, q} : Set ℝ²) | (p ∈ S) (q ∈ S) (_ : p ≠ q) })
    {a b : ℝ²} (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    line[ℝ, a, b] = L := by
  rcases hL with ⟨p, _, q, _, hpq, rfl⟩
  exact affineSpan_pair_eq_of_mem hpq hab ha hb

lemma linesWithPointsFor_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      (((S ×ˢ S).image (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²))) :
        Set (AffineSubspace ℝ ℝ²)) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

lemma filter_line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (· ∈ L)).card = 4 := by
  have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp [and_comm]
  have hnc := hL.2
  rw [← hset, Set.ncard_coe_finset] at hnc
  exact hnc

lemma mem_linesWithPointsFor_of_subset {S T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hTS : T ⊆ S)
    (hLT : S.filter (· ∈ L) ⊆ T) :
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  have hcap : (L : Set ℝ²) ∩ (T : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    constructor
    · rintro ⟨hxL, hxT⟩
      exact ⟨hxL, hTS hxT⟩
    · rintro ⟨hxL, hxS⟩
      exact ⟨hxL, hLT (Finset.mem_filter.mpr ⟨hxS, hxL⟩)⟩
  have hcard : (S.filter (· ∈ L)).card = 4 := filter_line_card_eq_four hL
  have htwo : 1 < (S.filter (· ∈ L)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  have haT : a ∈ T := hLT ha
  have hbT : b ∈ T := hLT hb
  have haL : a ∈ L := (Finset.mem_filter.mp ha).2
  have hbL : b ∈ L := (Finset.mem_filter.mp hb).2
  have hLeq : affineSpan ℝ ({a, b} : Set ℝ²) = L :=
    determined_line_eq_of_two_mem hL.1 hab haL hbL
  refine ⟨⟨a, haT, b, hbT, hab, hLeq⟩, ?_⟩
  rw [hcap]
  exact hL.2

lemma card_lines_le_sq {T : Finset ℝ²} {F : Finset (AffineSubspace ℝ ℝ²)}
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    F.card ≤ T.card ^ 2 := by
  have hsub : F ⊆ (T ×ˢ T).image (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²)) := by
    intro L hLF
    have hL := linesWithPointsFor_subset_image 4 T (hF L hLF)
    simpa using hL
  calc
    F.card ≤ ((T ×ˢ T).image (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²))).card :=
      Finset.card_le_card hsub
    _ ≤ (T ×ˢ T).card := Finset.card_image_le
    _ = T.card ^ 2 := by rw [Finset.card_product, sq]

noncomputable def activeLines (S : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²)) (U : Finset ℝ²) :
    Finset (AffineSubspace ℝ ℝ²) :=
  L0.filter (fun L => S.filter (· ∈ L) ⊆ U)

lemma activeLines_self (S : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²)) :
    activeLines S L0 S = L0 := by
  ext L
  simp [activeLines, Finset.filter_subset]

lemma activeLines_erase_diff (S : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²))
    (U : Finset ℝ²) (p : ℝ²) :
    activeLines S L0 U \ activeLines S L0 (U.erase p) ⊆
      (activeLines S L0 U).filter (fun L => p ∈ L) := by
  intro L hL
  rw [Finset.mem_sdiff] at hL
  rw [Finset.mem_filter]
  refine ⟨hL.1, ?_⟩
  by_contra hpL
  apply hL.2
  rw [activeLines, Finset.mem_filter] at hL ⊢
  refine ⟨hL.1.1, ?_⟩
  intro x hx
  have hxU : x ∈ U := hL.1.2 hx
  have hxp : x ≠ p := by
    intro h
    subst h
    exact hpL (Finset.mem_filter.mp hx).2
  exact Finset.mem_erase.mpr ⟨hxp, hxU⟩

lemma activeLines_erase_subset (S : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²))
    (U : Finset ℝ²) (p : ℝ²) :
    activeLines S L0 (U.erase p) ⊆ activeLines S L0 U := by
  intro L hL
  rw [activeLines, Finset.mem_filter] at hL ⊢
  exact ⟨hL.1, hL.2.trans (Finset.erase_subset p U)⟩

lemma exists_pruned_subset (S : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²))
    (m : ℕ) :
    ∀ U : Finset ℝ², U ⊆ S →
      2 * m * L0.card ≤ 2 * m * (activeLines S L0 U).card + (S.card - U.card) * S.card →
      ∃ U1 : Finset ℝ², U1 ⊆ S ∧
        2 * m * L0.card ≤ 2 * m * (activeLines S L0 U1).card + (S.card - U1.card) * S.card ∧
        ∀ p ∈ U1, S.card ≤ 2 * m * ((activeLines S L0 U1).filter (fun L => p ∈ L)).card := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    intro hUS hinv
    rw [← hcard] at hinv
    by_cases hgood : ∀ p ∈ U,
        S.card ≤ 2 * m * ((activeLines S L0 U).filter (fun L => p ∈ L)).card
    · exact ⟨U, hUS, hinv, hgood⟩
    · push Not at hgood
      obtain ⟨p, hpU, hdeg⟩ := hgood
      let U' := U.erase p
      have hU'S : U' ⊆ S := (Finset.erase_subset p U).trans hUS
      have hU'card : U'.card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hpU
      have hU'eq : U'.card + 1 = U.card := Finset.card_erase_add_one hpU
      have hUleS : U.card ≤ S.card := Finset.card_le_card hUS
      have hsubL : activeLines S L0 U' ⊆ activeLines S L0 U :=
        activeLines_erase_subset S L0 U p
      have hdiff : (activeLines S L0 U).card - (activeLines S L0 U').card ≤
          ((activeLines S L0 U).filter (fun L => p ∈ L)).card := by
        have hsd : (activeLines S L0 U \ activeLines S L0 U').card =
            (activeLines S L0 U).card - (activeLines S L0 U').card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubL]
        rw [← hsd]
        exact Finset.card_le_card (activeLines_erase_diff S L0 U p)
      have hleL : (activeLines S L0 U').card ≤ (activeLines S L0 U).card :=
        Finset.card_le_card hsubL
      have hinv' : 2 * m * L0.card ≤
          2 * m * (activeLines S L0 U').card + (S.card - U'.card) * S.card := by
        have hstep : 2 * m * (activeLines S L0 U).card ≤
            2 * m * (activeLines S L0 U').card + S.card := by
          have h1 : 2 * m * ((activeLines S L0 U).card - (activeLines S L0 U').card) ≤
              2 * m * ((activeLines S L0 U).filter (fun L => p ∈ L)).card :=
            Nat.mul_le_mul_left _ hdiff
          have h2 : 2 * m * (activeLines S L0 U).card - 2 * m * (activeLines S L0 U').card ≤
              S.card := by
            rw [← Nat.mul_sub]
            omega
          have h3 : 2 * m * (activeLines S L0 U').card ≤ 2 * m * (activeLines S L0 U).card :=
            Nat.mul_le_mul_left _ hleL
          omega
        have hsub_eq : S.card - U'.card = (S.card - U.card) + 1 := by omega
        rw [hsub_eq, Nat.add_mul, one_mul]
        omega
      exact ih U'.card hU'card U' rfl hU'S hinv'

lemma main_proof : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3.H1 := by
  intro m hm T A hA_mem hdense
  obtain ⟨U, hUT, hinv, hdeg⟩ :=
    exists_pruned_subset T A m T (Finset.Subset.refl T) (by
      rw [activeLines_self, Nat.sub_self, zero_mul, add_zero])
  let L : Finset (AffineSubspace ℝ ℝ²) := activeLines T A U
  have hLA : L ⊆ A := Finset.filter_subset _ _
  have hL_dense : T.card ^ 2 ≤ 2 * m * L.card := by
    have hinv' : 2 * m * A.card ≤ 2 * m * L.card + (T.card - U.card) * T.card := hinv
    have h1 : (T.card - U.card) * T.card ≤ T.card ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right T.card (Nat.sub_le T.card U.card)
    have h2 : 2 * T.card ^ 2 ≤ 2 * m * A.card := by
      calc 2 * T.card ^ 2 = 2 * (T.card ^ 2) := rfl
        _ ≤ 2 * (m * A.card) := Nat.mul_le_mul_left 2 hdense
        _ = 2 * m * A.card := by ring
    omega
  have hL_mem : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
    intro l hl
    have hlm := Finset.mem_filter.mp hl
    exact mem_linesWithPointsFor_of_subset (hA_mem l hlm.1) hUT hlm.2
  have hT_le_2mU : T.card ≤ 2 * m * U.card := by
    have hL_le : L.card ≤ U.card ^ 2 := card_lines_le_sq hL_mem
    have hm2 : 2 * m ≤ 4 * m ^ 2 := by
      have : 1 ≤ m := hm
      nlinarith
    have hsq : T.card ^ 2 ≤ (2 * m * U.card) ^ 2 := by
      calc
        T.card ^ 2 ≤ 2 * m * L.card := hL_dense
        _ ≤ 2 * m * U.card ^ 2 := Nat.mul_le_mul_left _ hL_le
        _ ≤ 4 * m ^ 2 * U.card ^ 2 := Nat.mul_le_mul_right _ hm2
        _ = (2 * m * U.card) ^ 2 := by ring
    by_contra hlt
    push Not at hlt
    exact absurd (Nat.pow_lt_pow_left hlt (by norm_num : 2 ≠ 0)) (not_lt.mpr hsq)
  exact ⟨U, L, hUT, hLA, hT_le_2mU, hL_dense, hL_mem, hdeg⟩

end Erdos101CoreExtract

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3.H1 :=
  Erdos101CoreExtract.main_proof
