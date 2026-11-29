import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1
import Mathlib
namespace OMAProof86002H1
open EuclideanGeometry
open scoped Classical
lemma lsymm (a b : ℝ²) : line[ℝ, a, b] = line[ℝ, b, a] := by rw [Set.pair_comm]

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩

/-- A fibre bound: points of `S` on a four-point line. -/
lemma fib4 {α : Type*} {S : Finset ℝ²} (s : Finset α) (g : α → ℝ²)
    (L : AffineSubspace ℝ ℝ²)
    (hg : ∀ x ∈ s, g x ∈ S ∧ g x ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hinj : Set.InjOn g s) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · rw [← l4_four (hg x hx).2.2]
    exact Finset.card_le_card_of_injOn g
      (fun y hy => Finset.mem_filter.mpr ⟨(hg y hy).1, (hg y hy).2.1⟩) hinj

lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq

lemma l4fin (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply Set.Finite.subset ((T ×ˢ T : Finset (ℝ² × ℝ²)).finite_toSet.image
    (fun pq => line[ℝ, pq.1, pq.2]))
  intro L hL
  obtain ⟨p, hp, q, hq, -, he⟩ := l4_det hL
  exact ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp, hq⟩), he⟩


theorem main : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1.H1 := by
  intro η T hT5 hinjx hdeg
  classical
  set Lall := (l4fin T).toFinset with hLall
  have hmemL : ∀ L, L ∈ Lall ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L =>
    Set.Finite.mem_toFinset _
  let PL : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => T.filter (fun p => p ∈ L)
  have hPL4 : ∀ L ∈ Lall, ((PL L).image (fun p : ℝ² => p 0)).card = 4 := by
    intro L hL
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hinjx (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 h)]
    exact l4_four ((hmemL L).mp hL)
  let xs : Fin 4 → AffineSubspace ℝ ℝ² → ℝ := fun i L =>
    if h : ((PL L).image (fun p : ℝ² => p 0)).card = 4 then
      ((PL L).image (fun p : ℝ² => p 0)).orderEmbOfFin h i else 0
  have hx : ∀ L (hL : L ∈ Lall), ∀ i, xs i L =
      ((PL L).image (fun p : ℝ² => p 0)).orderEmbOfFin (hPL4 L hL) i := by
    intro L hL i; simp only [xs, dif_pos (hPL4 L hL)]
  have hxlt : ∀ L ∈ Lall, ∀ i j : Fin 4, i < j → xs i L < xs j L := by
    intro L hL i j hij; rw [hx L hL, hx L hL]
    exact (Finset.orderEmbOfFin _ _).strictMono hij
  let pt : Fin 4 → AffineSubspace ℝ ℝ² → ℝ² := fun i L =>
    if h : ∃ z ∈ PL L, z 0 = xs i L then h.choose else 0
  have hpt : ∀ L ∈ Lall, ∀ i, pt i L ∈ T ∧ pt i L ∈ L ∧ pt i L 0 = xs i L := by
    intro L hL i
    have hm : xs i L ∈ (PL L).image (fun p : ℝ² => p 0) := by
      rw [hx L hL i]; exact Finset.orderEmbOfFin_mem _ _ _
    have h : ∃ z ∈ PL L, z 0 = xs i L := Finset.mem_image.mp hm
    simp only [pt, dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2, h2⟩
  have hptne : ∀ L ∈ Lall, ∀ i j : Fin 4, i < j → pt i L ≠ pt j L := by
    intro L hL i j hij h
    have := hxlt L hL i j hij
    rw [← (hpt L hL i).2.2, ← (hpt L hL j).2.2, h] at this
    exact lt_irrefl _ this
  refine ⟨Lall, fun L => (pt 1 L, pt 2 L), ?_, ?_, ?_⟩
  · -- counting
    have hswap : ∑ p ∈ T, (Lall.filter (fun L => p ∈ L)).card =
        ∑ L ∈ Lall, (T.filter (fun p => p ∈ L)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hrhs : ∑ L ∈ Lall, (T.filter (fun p => p ∈ L)).card = Lall.card * 4 := by
      rw [Finset.sum_congr rfl (fun L hL => l4_four ((hmemL L).mp hL)), Finset.sum_const,
        smul_eq_mul]
    have hper : ∀ p ∈ T, η * (T.card : ℝ) ≤ (Lall.filter (fun L => p ∈ L)).card := by
      intro p hp
      obtain ⟨A, hA, hAL⟩ := hdeg p hp
      refine hA.trans ?_
      exact_mod_cast Finset.card_le_card (fun L hL =>
        Finset.mem_filter.mpr ⟨(hmemL L).mpr (hAL L hL).2, (hAL L hL).1⟩)
    have hsum : ∑ p ∈ T, η * (T.card : ℝ) ≤ ∑ p ∈ T, ((Lall.filter (fun L => p ∈ L)).card : ℝ) :=
      Finset.sum_le_sum hper
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have h2 : ∑ p ∈ T, ((Lall.filter (fun L => p ∈ L)).card : ℝ) = (Lall.card : ℝ) * 4 := by
      have := congrArg (fun m : ℕ => (m : ℝ)) (hswap.trans hrhs)
      push_cast at this; exact this
    rw [h2] at hsum
    nlinarith
  · -- injectivity
    intro L hL L' hL' heq
    simp only [Prod.mk.injEq] at heq
    have hL1 : L ∈ Lall := hL
    have hL1' : L' ∈ Lall := hL'
    have hne := hptne L hL1 1 2 (by decide)
    have e1 := line_eq_of_two ((hmemL L).mp hL1) (hpt L hL1 1).2.1 (hpt L hL1 2).2.1 hne
    have e2 := line_eq_of_two ((hmemL L').mp hL1') (hpt L' hL1' 1).2.1 (hpt L' hL1' 2).2.1
      (hptne L' hL1' 1 2 (by decide))
    rw [← e1, ← e2, heq.1, heq.2]
  · intro L hL
    refine ⟨(hpt L hL 1).1, (hpt L hL 2).1, ?_, (hmemL L).mp hL, ?_⟩
    · show pt 1 L 0 < pt 2 L 0
      rw [(hpt L hL 1).2.2, (hpt L hL 2).2.2]; exact hxlt L hL 1 2 (by decide)
    · intro t ht1 ht2
      have ht1' : xs 1 L < t := by rw [← (hpt L hL 1).2.2]; exact ht1
      have ht2' : t < xs 2 L := by rw [← (hpt L hL 2).2.2]; exact ht2
      constructor
      · have hsub : ({pt 0 L, pt 1 L} : Finset ℝ²) ⊆ T.filter fun p => p ∈ L ∧ p 0 < t := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · refine Finset.mem_filter.mpr ⟨(hpt L hL 0).1, (hpt L hL 0).2.1, ?_⟩
            rw [(hpt L hL 0).2.2]; exact lt_trans (hxlt L hL 0 1 (by decide)) ht1'
          · refine Finset.mem_filter.mpr ⟨(hpt L hL 1).1, (hpt L hL 1).2.1, ?_⟩
            rw [(hpt L hL 1).2.2]; exact ht1'
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair (hptne L hL 0 1 (by decide))] at this
      · have hsub : ({pt 2 L, pt 3 L} : Finset ℝ²) ⊆ T.filter fun p => p ∈ L ∧ t < p 0 := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · refine Finset.mem_filter.mpr ⟨(hpt L hL 2).1, (hpt L hL 2).2.1, ?_⟩
            rw [(hpt L hL 2).2.2]; exact ht2'
          · refine Finset.mem_filter.mpr ⟨(hpt L hL 3).1, (hpt L hL 3).2.1, ?_⟩
            rw [(hpt L hL 3).2.2]; exact lt_trans ht2' (hxlt L hL 2 3 (by decide))
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair (hptne L hL 2 3 (by decide))] at this

end OMAProof86002H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1.H1 := OMAProof86002H1.main
