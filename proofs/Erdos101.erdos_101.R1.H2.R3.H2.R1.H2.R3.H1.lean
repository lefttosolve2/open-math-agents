import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3
import Mathlib

open EuclideanGeometry

private lemma line_eq_of_mem_lwp {S : Set (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 S) {a c : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ L) (hc : c ∈ L) (hac : a ≠ c) :
    line[ℝ, a, c] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hfinL : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hfinac : Module.finrank ℝ (line[ℝ, a, c]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hac)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a c) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hc)
  · exact hfinac.trans hfinL.symm

private lemma exists_point_ne_b {T : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hmem : L ∈ linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))) (b : EuclideanSpace ℝ (Fin 2)) :
    ∃ t : EuclideanSpace ℝ (Fin 2), t ∈ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧ t ∈ L ∧ t ≠ b := by
  have hUcard : ((↑L ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))) : Set (EuclideanSpace ℝ (Fin 2))).ncard = 4 := hmem.2
  have hUfin : ((↑L ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))) : Set (EuclideanSpace ℝ (Fin 2))).Finite :=
    Set.finite_of_ncard_pos (by omega)
  let U : Finset (EuclideanSpace ℝ (Fin 2)) := hUfin.toFinset
  have hUcardF : U.card = 4 := by
    dsimp [U]
    rw [← Set.ncard_eq_toFinset_card ((↑L ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))) : Set (EuclideanSpace ℝ (Fin 2))) hUfin]
    exact hUcard
  by_contra hno
  push_neg at hno
  have hsub : U ⊆ {b} := by
    intro x hx
    have hxset : x ∈ ((↑L ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))) : Set (EuclideanSpace ℝ (Fin 2))) := by simpa [U] using hx
    have hxb : x = b := hno x hxset.2 hxset.1
    simpa [hxb]
  have hle : U.card ≤ 1 := Finset.card_le_card hsub
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3.H1 := by
  intro T B L4 hbig
  classical
  let Gh : EuclideanSpace ℝ (Fin 2) → Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := fun b => L4.filter (fun L => b ∈ L)
  have hGcard : ∀ b : EuclideanSpace ℝ (Fin 2), (Gh b).card ≤ T.card := by
    intro b
    let pickb (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hL4 : L ∈ L4) : EuclideanSpace ℝ (Fin 2) :=
      Classical.choose (exists_point_ne_b (hbig L hL4) b)
    have mem_pick (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hL4 : L ∈ L4) : pickb L hL4 ∈ (T : Set (EuclideanSpace ℝ (Fin 2))) :=
      (Classical.choose_spec (exists_point_ne_b (hbig L hL4) b)).1
    have line_pick (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hL4 : L ∈ L4) : pickb L hL4 ∈ L :=
      (Classical.choose_spec (exists_point_ne_b (hbig L hL4) b)).2.1
    have ne_pick (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hL4 : L ∈ L4) : pickb L hL4 ≠ b :=
      (Classical.choose_spec (exists_point_ne_b (hbig L hL4) b)).2.2
    let f : {L // L ∈ Gh b} → {t // t ∈ T} := fun L =>
      ⟨pickb L.1 (Finset.mem_filter.mp L.property).1,
       by simpa using mem_pick L.1 (Finset.mem_filter.mp L.property).1⟩
    have hinj : Function.Injective f := by
      intro L1 L2 heq
      apply Subtype.ext
      have ht_eq : (f L1).1 = (f L2).1 := congrArg Subtype.val heq
      have hL4a : L1.1 ∈ L4 := (Finset.mem_filter.mp L1.property).1
      have hL4b : L2.1 ∈ L4 := (Finset.mem_filter.mp L2.property).1
      have hba : b ∈ L1.1 := (Finset.mem_filter.mp L1.property).2
      have hbb : b ∈ L2.1 := (Finset.mem_filter.mp L2.property).2
      have hta : (f L1).1 ∈ L1.1 := by simpa [f] using line_pick L1.1 hL4a
      have htb : (f L2).1 ∈ L2.1 := by simpa [f] using line_pick L2.1 hL4b
      have htneq : b ≠ (f L1).1 := by
        intro h
        exact (ne_pick L1.1 hL4a) (by simpa [f] using h.symm)
      have e1 : line[ℝ, b, (f L1).1] = L1.1 :=
        line_eq_of_mem_lwp (hbig L1.1 hL4a) hba hta htneq
      have htneq2 : b ≠ (f L2).1 := by
        intro h
        exact htneq (h.trans ht_eq.symm)
      have e2 : line[ℝ, b, (f L2).1] = L2.1 :=
        line_eq_of_mem_lwp (hbig L2.1 hL4b) hbb htb htneq2
      rw [← e1, ← e2, ht_eq]
    simpa [Gh] using (Fintype.card_le_of_injective f hinj)
  have hFsub : L4.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆ B.biUnion Gh := by
    intro L hLF
    rcases Finset.mem_filter.mp hLF with ⟨hL4, b, hbB, hbL⟩
    exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hL4, hbL⟩⟩
  have h1 : (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ (B.biUnion Gh).card :=
    Finset.card_le_card hFsub
  have h2 : (B.biUnion Gh).card ≤ ∑ b ∈ B, (Gh b).card :=
    Finset.card_biUnion_le
  have h3 : (∑ b ∈ B, (Gh b).card) ≤ ∑ b ∈ B, T.card :=
    Finset.sum_le_sum (fun b hb => hGcard b)
  have h4 : (∑ b ∈ B, T.card) = B.card * T.card := by simp
  exact h1.trans (h2.trans (h3.trans (by rw [h4])))
