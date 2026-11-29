import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2.R1
-- Credit: @joffewilliam
-- Take a subfamily of lines maximising its size minus a charge for every point of the four classes
-- still in use. The classes are disjoint, so the total charge is small.

open EuclideanGeometry Finset
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R1.H1 := by
  intro η hη S W0 W1 W2 W3 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 B' hB hL
  obtain ⟨W, hW⟩ : ∃ W : Fin 4 → Finset ℝ², W = ![W0, W1, W2, W3] := ⟨_, rfl⟩
  have w0 : W 0 = W0 := by
    rw [hW]
    rfl
  have w1 : W 1 = W1 := by
    rw [hW]
    rfl
  have w2 : W 2 = W2 := by
    rw [hW]
    rfl
  have w3 : W 3 = W3 := by
    rw [hW]
    rfl
  have hWS : ∀ i, W i ⊆ S := by
    intro i
    rw [hW]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hij
    rw [hW]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact d01
    · exact d02
    · exact d03
    · exact d01.symm
    · exact absurd rfl hij
    · exact d12
    · exact d13
    · exact d02.symm
    · exact d12.symm
    · exact absurd rfl hij
    · exact d23
    · exact d03.symm
    · exact d13.symm
    · exact d23.symm
    · exact absurd rfl hij
  have hone : ∀ L ∈ B', ∀ i : Fin 4, ((W i).filter (fun p => p ∈ L)).card = 1 := by
    intro L hLB i
    rw [hW]
    fin_cases i
    · exact (hL L hLB).2.1
    · exact (hL L hLB).2.2.1
    · exact (hL L hLB).2.2.2.1
    · exact (hL L hLB).2.2.2.2
  have hsumW : ∑ i : Fin 4, (W i).card ≤ S.card := by
    have a : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.2 ⟨d02, d12⟩
    have b : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d03, d13⟩, d23⟩
    have c : (W0 ∪ W1 ∪ W2 ∪ W3).card ≤ S.card := Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3)
    rw [Finset.card_union_of_disjoint b, Finset.card_union_of_disjoint a,
      Finset.card_union_of_disjoint d01] at c
    rw [Fin.sum_univ_four, w0, w1, w2, w3]
    exact c
  obtain ⟨used, hused⟩ : ∃ used : Finset (AffineSubspace ℝ ℝ²) → Fin 4 → Finset ℝ²,
      used = fun B i => (W i).filter (fun p => ∃ L ∈ B, p ∈ L) := ⟨_, rfl⟩
  have husub : ∀ B i, used B i ⊆ W i := by
    intro B i
    rw [hused]
    exact Finset.filter_subset _ _
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (η / 8) * (S.card : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  obtain ⟨E, hE, hmax⟩ := B'.powerset.exists_max_image
    (fun B => (B.card : ℝ) - c * ∑ i : Fin 4, ((used B i).card : ℝ))
    ⟨B', Finset.mem_powerset_self _⟩
  have hsub : E ⊆ B' := Finset.mem_powerset.1 hE
  have hbig : 7 / 8 * η * (S.card : ℝ) ^ 2
      ≤ (E.card : ℝ) - c * ∑ i : Fin 4, ((used E i).card : ℝ) := by
    refine le_trans ?_ (hmax B' (Finset.mem_powerset_self _))
    have a : ∑ i : Fin 4, ((used B' i).card : ℝ) ≤ (S.card : ℝ) := by
      have h : ∑ i : Fin 4, (used B' i).card ≤ S.card :=
        (Finset.sum_le_sum fun i _ => Finset.card_le_card (husub B' i)).trans hsumW
      exact_mod_cast h
    have a' := mul_le_mul_of_nonneg_left a hc0
    have e : c * (S.card : ℝ) = η / 8 * (S.card : ℝ) ^ 2 := by
      rw [hc]
      ring
    show 7 / 8 * η * (S.card : ℝ) ^ 2
      ≤ (B'.card : ℝ) - c * ∑ i : Fin 4, ((used B' i).card : ℝ)
    nlinarith [a', e, hB]
  have hEbig : 7 / 8 * η * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ) :=
    hbig.trans (sub_le_self _ (mul_nonneg hc0
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
  have hEsmall : η / 8 * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    refine le_trans ?_ hEbig
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hsame : ∀ L ∈ E, ∀ i, (used E i).filter (fun p => p ∈ L)
      = (W i).filter (fun p => p ∈ L) := by
    intro L hLE i
    rw [hused]
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, b⟩
      exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨a, L, hLE, b⟩, b⟩
  have hone' : ∀ L ∈ E, ∀ i, ((used E i).filter (fun p => p ∈ L)).card = 1 := by
    intro L hLE i
    rw [hsame L hLE i]
    exact hone L (hsub hLE) i
  have hdeg : ∀ i : Fin 4, ∀ p ∈ used E i, c ≤ ((E.filter (fun L => p ∈ L)).card : ℝ) := by
    intro i p hp
    have hsum : ∑ j : Fin 4, ((used (E.filter (fun L => p ∉ L)) j).card : ℝ) + 1
        ≤ ∑ j : Fin 4, ((used E j).card : ℝ) := by
      have mono : ∀ j, used (E.filter (fun L => p ∉ L)) j ⊆ used E j := by
        intro j x hx
        rw [hused] at hx ⊢
        obtain ⟨a, L, hL1, hL2⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨a, L, (Finset.mem_filter.1 hL1).1, hL2⟩
      have h : ∑ j : Fin 4, (used (E.filter (fun L => p ∉ L)) j).card
          < ∑ j : Fin 4, (used E j).card := by
        refine Finset.sum_lt_sum (fun j _ => Finset.card_le_card (mono j))
          ⟨i, Finset.mem_univ _, Finset.card_lt_card ⟨mono i, fun hs => ?_⟩⟩
        have h' := hs hp
        rw [hused] at h'
        obtain ⟨_, L, hL1, hL2⟩ := Finset.mem_filter.1 h'
        exact (Finset.mem_filter.1 hL1).2 hL2
      exact_mod_cast Nat.succ_le_of_lt h
    have hm := hmax (E.filter (fun L => p ∉ L))
      (Finset.mem_powerset.2 ((Finset.filter_subset _ _).trans hsub))
    try dsimp only at hm
    have hsplit : ((E.filter (fun L => p ∈ L)).card : ℝ)
        + ((E.filter (fun L => p ∉ L)).card : ℝ) = (E.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := E) (fun L => p ∈ L)
    have h := mul_le_mul_of_nonneg_left hsum hc0
    rw [mul_add, mul_one] at h
    linarith
  have hsize : ∀ i : Fin 4, η / 8 * (S.card : ℝ) ≤ ((used E i).card : ℝ) := by
    intro i
    rcases Nat.eq_zero_or_pos S.card with hz | hpos
    · rw [hz, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    have hn : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
    have hj : ∃ j : Fin 4, i ≠ j := by
      by_cases h : i = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, h⟩
    obtain ⟨j, hij⟩ := hj
    have hdegS : ∀ p ∈ used E i, (E.filter (fun L => p ∈ L)).card ≤ S.card := by
      intro p hp
      have hpW : p ∈ W i := husub E i hp
      have hpt : ∀ L ∈ E.filter (fun L => p ∈ L), ∃ q, q ∈ W j ∧ q ∈ L := by
        intro L hLf
        have h1' := hone L (hsub (Finset.mem_filter.1 hLf).1) j
        obtain ⟨q, hq⟩ := Finset.card_pos.1 (by omega :
          0 < ((W j).filter (fun p => p ∈ L)).card)
        exact ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩
      choose! g hg using hpt
      refine Finset.card_le_card_of_injOn g (fun L hLf => hWS j (hg L hLf).1) ?_
      intro L hLf M hMf h
      have a := Finset.mem_filter.1 hLf
      have b := Finset.mem_filter.1 hMf
      have ne : p ≠ g L := fun e =>
        Finset.disjoint_left.1 (hdisj i j hij) hpW (by rw [e]; exact (hg L hLf).1)
      have eq_line : ∀ N ∈ E, p ∈ N → g L ∈ N → N = line[ℝ, p, g L] := by
        intro N hN hpN hqN
        have h4 := (hL N (hsub hN)).1
        dsimp only [linesWithPointsFor] at h4
        obtain ⟨⟨u, _, v, _, _, huv⟩, _⟩ := h4
        refine huv.symm.trans (Eq.symm ?_)
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [huv]; exact hpN)
          (by rw [huv]; exact hqN) ne
      have hqM : g L ∈ M := by
        rw [h]
        exact (hg M hMf).2
      exact (eq_line L a.1 a.2 (hg L hLf).2).trans (eq_line M b.1 b.2 hqM).symm
    have hcount : E.card = ∑ p ∈ used E i, (E.filter (fun L => p ∈ L)).card := by
      have h : ∑ p ∈ used E i, (E.filter (fun L => p ∈ L)).card
          = ∑ L ∈ E, ((used E i).filter (fun p => p ∈ L)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [h, Finset.sum_congr rfl (fun L hLE => hone' L hLE i), Finset.sum_const, smul_eq_mul,
        Nat.mul_one]
    have hup : E.card ≤ (used E i).card * S.card := by
      have h := Finset.sum_le_card_nsmul (used E i)
        (fun p => (E.filter (fun L => p ∈ L)).card) S.card hdegS
      rw [smul_eq_mul] at h
      omega
    have hupR : (E.card : ℝ) ≤ ((used E i).card : ℝ) * (S.card : ℝ) := by exact_mod_cast hup
    refine le_of_mul_le_mul_right ?_ hn
    have e : η / 8 * (S.card : ℝ) * (S.card : ℝ) = η / 8 * (S.card : ℝ) ^ 2 := by ring
    linarith
  refine ⟨used E 0, ?_, used E 1, ?_, used E 2, ?_, used E 3, ?_, E, hsub, hsize 0, hsize 1,
    hsize 2, hsize 3, hEsmall, ?_, ?_, ?_, ?_, ?_⟩
  · exact (husub E 0).trans (by rw [w0])
  · exact (husub E 1).trans (by rw [w1])
  · exact (husub E 2).trans (by rw [w2])
  · exact (husub E 3).trans (by rw [w3])
  · intro L hLE
    exact ⟨hone' L hLE 0, hone' L hLE 1, hone' L hLE 2, hone' L hLE 3⟩
  · intro p hp
    rw [← hc]
    exact hdeg 0 p hp
  · intro p hp
    rw [← hc]
    exact hdeg 1 p hp
  · intro p hp
    rw [← hc]
    exact hdeg 2 p hp
  · intro p hp
    rw [← hc]
    exact hdeg 3 p hp
