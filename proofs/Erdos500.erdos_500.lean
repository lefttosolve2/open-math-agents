import FormalConjectures.ErdosProblems.«500»

/-! Shorter inclusion-exclusion proof for the finite tetrahedron extremal number (Erdős Problem 500). -/

open Finset in
private def ie (n : ℕ) : ℕ :=
  let E := (univ : Finset (Fin n)).powersetCard 3
  ((Icc 1 E.card).filter fun q => 0 < ∑ T ∈ ((univ : Finset (Fin n)).powersetCard 4).powerset,
    let u := (T.biUnion (·.powersetCard 3)).card
    if u ≤ q then (-1 : ℤ) ^ T.card * (E.card - u).choose (q - u) else 0).card

def OMA.answer : ℕ → ℕ := ie

open scoped Classical in
open Finset in
theorem OMA.solution : Erdos500.erdos_500.answer = OMA.answer →
    type_of% @Erdos500.erdos_500 := by
  intro h; rw [h]; funext n
  let E := (univ : Finset (Fin n)).powersetCard 3
  let B := (univ : Finset (Fin n)).powersetCard 4
  let P (H : Finset (Finset (Fin n))) : Prop := ¬ H.ContainsCompleteHypergraph 3 4
  let F (T : Finset (Finset (Fin n))) := T.biUnion (·.powersetCard 3)
  -- the summand of `ie`, named once so the statements below stay short
  let c (T : Finset (Finset (Fin n))) (q : ℕ) :=
    if (F T).card ≤ q then (-1 : ℤ) ^ T.card * (E.card - (F T).card).choose (q - (F T).card) else 0
  have hie (q : ℕ) : ∑ T ∈ B.powerset, c T q = ((E.powersetCard q).filter P).card := by
    have hc (T : Finset (Finset (Fin n))) :
        c T q = ∑ H ∈ E.powersetCard q, if F T ⊆ H then (-1 : ℤ) ^ T.card else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      dsimp only [c]
      split_ifs with hu
      · rw [card_filter_powersetCard_subset (F T) E q
          (biUnion_subset.2 fun _ _ => powersetCard_mono (subset_univ _)) hu]
      · rw [filter_false_of_mem fun H hH h => hu ((card_mono h).trans_eq (mem_powersetCard.1 hH).2)]
        simp
    have hi (H : Finset (Finset (Fin n))) :
        (∑ T ∈ B.powerset, if F T ⊆ H then (-1 : ℤ) ^ T.card else 0) = if P H then 1 else 0 := by
      have hb : B.powerset.filter (F · ⊆ H) = (B.filter (·.powersetCard 3 ⊆ H)).powerset := by
        ext T; simp only [F, mem_filter, mem_powerset, biUnion_subset_iff_forall_subset]
        simp [subset_iff, forall_and]
      rw [← sum_filter, hb, sum_powerset_neg_one_pow_card]
      simp [P, B, ContainsCompleteHypergraph, eq_empty_iff_forall_notMem]
    rw [sum_congr rfl fun T _ => hc T, sum_comm, sum_congr rfl fun H _ => hi H, ← sum_filter]; simp
  have hset : ((Icc 1 E.card).filter fun q => 0 < ∑ T ∈ B.powerset, c T q) =
      Icc 1 ((E.powerset.filter P).sup card) := by
    ext q
    simp only [mem_filter, mem_Icc, hie, Int.natCast_pos, card_pos, Finset.Nonempty, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, H, ⟨hHE, rfl⟩, hHP⟩
      exact ⟨h1, le_sup (mem_filter.mpr ⟨mem_powerset.mpr hHE, hHP⟩)⟩
    · rintro ⟨h1, hq⟩
      obtain ⟨H, hHs, hqH⟩ := (Finset.le_sup_iff h1).mp hq
      obtain ⟨hHE, hHP⟩ := mem_filter.mp hHs
      obtain ⟨D, hDH, rfl⟩ := exists_subset_card_eq hqH
      have hDE := hDH.trans (mem_powerset.mp hHE)
      exact ⟨⟨h1, card_le_card hDE⟩, D, ⟨hDE, rfl⟩, fun ⟨S, hS, hSD⟩ => hHP ⟨S, hS, hSD.trans hDH⟩⟩
  unfold OMA.answer ie Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  dsimp only [E, B, P, F, c] at hset ⊢
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]; convert rfl
