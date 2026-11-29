import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4.H2.R3
-- Credit: @joffewilliam
-- Each line becomes its marked quadruple, which determines it. Keep the first points lying on at
-- least δ |S| / 2 quadruples: the others lose at most half, and no point carries more than |S|.

open EuclideanGeometry
open scoped Classical Affine

namespace OMA.ScoutQuadPrune

lemma eq_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  dsimp only [linesWithPointsFor] at hL
  obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := hL
  refine hab.symm.trans (Eq.symm ?_)
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hp) (by rw [hab]; exact hq) hpq

lemma det {p q r : ℝ²} (h : r ∈ line[ℝ, p, q]) :
    (q 0 - p 0) * (r 1 - p 1) = (r 0 - p 0) * (q 1 - p 1) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  have e : ∀ i : Fin 2, r i = t * (q i - p i) + p i := by
    intro i
    rw [← ht, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
  rw [e 0, e 1]
  ring

end OMA.ScoutQuadPrune

open OMA.ScoutQuadPrune in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3.H1 := by
  intro δ hδ S A D pt hAS hD hL4 hpt h0 hsep
  have hne : ∀ L ∈ D, ∀ i j : Fin 4, i ≠ j → pt L i ≠ pt L j := by
    intro L hL i j hij h
    rcases hsep i j hij with hs | hs
    · have := hs L hL L hL
      rw [h] at this
      exact lt_irrefl _ this
    · have := hs L hL L hL
      rw [h] at this
      exact lt_irrefl _ this
  have det2 : ∀ L ∈ D, ∀ M ∈ D, ∀ i j : Fin 4, i ≠ j → pt L i = pt M i → pt L j = pt M j →
      L = M := by
    intro L hL M hM i j hij hi hj
    have hij' := hne L hL i j hij
    have e1 : L = line[ℝ, pt L i, pt L j] :=
      eq_line (hL4 L hL) (hpt L hL i).2 (hpt L hL j).2 hij'
    have e2 : M = line[ℝ, pt L i, pt L j] :=
      eq_line (hL4 M hM) (by rw [hi]; exact (hpt M hM i).2) (by rw [hj]; exact (hpt M hM j).2)
        hij'
    exact e1.trans e2.symm
  set Q0 : Finset (Fin 4 → ℝ²) := D.image pt with hQ0
  have hcard0 : Q0.card = D.card := by
    refine Finset.card_image_of_injOn fun L hL M hM h => ?_
    exact det2 L hL M hM 0 1 (by decide) (congrFun h 0) (congrFun h 1)
  have hmem : ∀ q ∈ Q0, ∃ L ∈ D, pt L = q := fun q hq => Finset.mem_image.1 hq
  have huniq : ∀ q ∈ Q0, ∀ r ∈ Q0, ∀ i j : Fin 4, i ≠ j → q i = r i → q j = r j → q = r := by
    intro q hq r hr i j hij hi hj
    obtain ⟨L, hL, rfl⟩ := hmem q hq
    obtain ⟨M, hM, rfl⟩ := hmem r hr
    rw [det2 L hL M hM i j hij hi hj]
  set A' : Finset ℝ² :=
    A.filter (fun p => (δ / 2) * S.card ≤ ((Q0.filter (fun q => q 0 = p)).card : ℝ)) with hA'
  set Q : Finset (Fin 4 → ℝ²) := Q0.filter (fun q => q 0 ∈ A') with hQ
  have hQQ : Q ⊆ Q0 := Finset.filter_subset _ _
  have hfib : ∀ p ∈ A', Q.filter (fun q => q 0 = p) = Q0.filter (fun q => q 0 = p) := by
    intro p hp
    ext q
    simp only [hQ, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by rw [h2]; exact hp⟩, h2⟩
  have hbad : ((Q0.filter (fun q => ¬ q 0 ∈ A')).card : ℝ)
      ≤ (δ / 2) * S.card * S.card := by
    set B : Finset ℝ² := A \ A' with hB
    have hsub : Q0.filter (fun q => ¬ q 0 ∈ A')
        ⊆ B.biUnion (fun p => Q0.filter (fun q => q 0 = p)) := by
      intro q hq
      obtain ⟨hq0, hn⟩ := Finset.mem_filter.1 hq
      obtain ⟨L, hL, e⟩ := hmem q hq0
      have hqA : q 0 ∈ A := by
        rw [← e]
        exact h0 L hL
      exact Finset.mem_biUnion.2 ⟨q 0, Finset.mem_sdiff.2 ⟨hqA, hn⟩,
        Finset.mem_filter.2 ⟨hq0, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((Q0.filter (fun q => ¬ q 0 ∈ A')).card : ℝ)
        ≤ ∑ p ∈ B, ((Q0.filter (fun q => q 0 = p)).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ p ∈ B, ((Q0.filter (fun q => q 0 = p)).card : ℝ)
        ≤ ∑ _p ∈ B, (δ / 2) * (S.card : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpA, hpn⟩ := Finset.mem_sdiff.1 hp
      exact le_of_lt (not_le.1 fun h => hpn (Finset.mem_filter.2 ⟨hpA, h⟩))
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : (B.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset.trans hAS)
    have h5 := mul_le_mul_of_nonneg_right h4
      (show 0 ≤ (δ / 2) * (S.card : ℝ) by positivity)
    have e : (S.card : ℝ) * (δ / 2 * (S.card : ℝ)) = δ / 2 * S.card * S.card := by ring
    linarith
  have hQbig : (δ / 2) * (S.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
    have hsplit : Q.card + (Q0.filter (fun q => ¬ q 0 ∈ A')).card = Q0.card :=
      Finset.card_filter_add_card_filter_not _
    have hsplit' : (Q.card : ℝ) + ((Q0.filter (fun q => ¬ q 0 ∈ A')).card : ℝ) = (D.card : ℝ) := by
      rw [← hcard0]
      exact_mod_cast hsplit
    have e : (δ / 2) * (S.card : ℝ) * S.card = (δ / 2) * (S.card : ℝ) ^ 2 := by ring
    linarith
  have hdeg : ∀ p : ℝ², (Q.filter (fun q => q 0 = p)).card ≤ S.card := by
    intro p
    refine Finset.card_le_card_of_injOn (fun q => q 1) (fun q hq => ?_) ?_
    · obtain ⟨L, hL, e⟩ := hmem q (hQQ (Finset.mem_filter.1 hq).1)
      show q 1 ∈ S
      rw [← e]
      exact (hpt L hL 1).1
    · intro q hq r hr h
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hr
      exact huniq q (hQQ hq1) r (hQQ hr1) 0 1 (by decide) (hq2.trans hr2.symm) h
  have hQA : Q.card ≤ A'.card * S.card := by
    have hsub : Q ⊆ A'.biUnion (fun p => Q.filter (fun q => q 0 = p)) := by
      intro q hq
      exact Finset.mem_biUnion.2 ⟨q 0, (Finset.mem_filter.1 hq).2,
        Finset.mem_filter.2 ⟨hq, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have h := Finset.sum_le_card_nsmul A' (fun p => (Q.filter (fun q => q 0 = p)).card) S.card
      (fun p _ => hdeg p)
    rwa [smul_eq_mul] at h
  refine ⟨A', Finset.filter_subset _ _, Q, ?_, hQbig, ?_, ?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · have hS : (0 : ℝ) < S.card := by exact_mod_cast h
      have h1 : (Q.card : ℝ) ≤ (A'.card : ℝ) * S.card := by exact_mod_cast hQA
      refine le_of_mul_le_mul_right ?_ hS
      have e : (δ / 2) * (S.card : ℝ) * S.card = (δ / 2) * (S.card : ℝ) ^ 2 := by ring
      linarith
  · intro q hq
    refine ⟨(Finset.mem_filter.1 hq).2, fun i => ?_⟩
    obtain ⟨L, hL, e⟩ := hmem q (hQQ hq)
    rw [← e]
    exact (hpt L hL i).1
  · intro p hp
    rw [hfib p hp]
    exact (Finset.mem_filter.1 hp).2
  · intro q hq
    obtain ⟨L, hL, e⟩ := hmem q (hQQ hq)
    rw [← e]
    have el : L = line[ℝ, pt L 0, pt L 1] :=
      eq_line (hL4 L hL) (hpt L hL 0).2 (hpt L hL 1).2 (hne L hL 0 1 (by decide))
    have m : ∀ i : Fin 4, pt L i ∈ line[ℝ, pt L 0, pt L 1] := fun i => by
      rw [← el]
      exact (hpt L hL i).2
    exact ⟨det (m 2), det (m 3)⟩
  · intro q hq r hr i j hij hi hj
    exact huniq q (hQQ hq) r (hQQ hr) i j hij hi hj
  · intro i j hij
    rcases hsep i j hij with hs | hs
    · refine Or.inl fun q hq r hr => ?_
      obtain ⟨L, hL, e1⟩ := hmem q (hQQ hq)
      obtain ⟨M, hM, e2⟩ := hmem r (hQQ hr)
      rw [← e1, ← e2]
      exact hs L hL M hM
    · refine Or.inr fun q hq r hr => ?_
      obtain ⟨L, hL, e1⟩ := hmem q (hQQ hq)
      obtain ⟨M, hM, e2⟩ := hmem r (hQQ hr)
      rw [← e1, ← e2]
      exact hs M hM L hL
