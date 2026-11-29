import OMAReductions.R_Erdos101_erdos_101_R18

/-!
# Proof of `Erdos101.erdos_101.R18.H1` (Minimum-Degree Core & Nondegenerate 3-Path Supersaturation)

Proves that any finite point set `S ⊆ ℝ²` with `|S| ≥ N(δ)` and at least `δ |S|²` four-point
lines contains at least `c(δ) |S|⁴` nondegenerate 3-paths of four-point lines via iterative
minimum-degree pruning of the four-point-line collinearity graph.
-/

open EuclideanGeometry Finset
open scoped Classical

private lemma line_eq_of_mem_of_ne {a b u v : ℝ²} (huv : u ≠ v)
    (hu : u ∈ line[ℝ, a, b]) (hv : v ∈ line[ℝ, a, b]) :
    line[ℝ, u, v] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hu hv huv

private lemma line_comm (a b : ℝ²) : line[ℝ, a, b] = line[ℝ, b, a] := by
  rw [Set.pair_comm]

private lemma filter_mem_line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hnc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← hcoe, Set.ncard_coe_finset] at hnc
  exact hnc

private lemma linesWithPointsFor_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun e => line[ℝ, e.1, e.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
  exact (Finset.finite_toSet _).subset hsub

private lemma min_deg_prune {α : Type*} [DecidableEq α] (E : Finset (α × α))
    (hsym : ∀ u v, (u, v) ∈ E → (v, u) ∈ E) (d : ℝ) (hd : 0 ≤ d) :
    ∀ T : Finset α, ∃ U ⊆ T,
      ((E.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T)).card : ℝ) - 2 * d * ((T.card - U.card : ℕ) : ℝ) ≤
        ((E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card : ℝ) ∧
      ∀ v ∈ U, d ≤ ((U.filter (fun u => (u, v) ∈ E)).card : ℝ) := by
  intro T
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | h k ih =>
    by_cases hgood : ∀ v ∈ T, d ≤ ((T.filter (fun u => (u, v) ∈ E)).card : ℝ)
    · refine ⟨T, Finset.Subset.refl T, ?_, hgood⟩
      rw [← hcard]
      simp
    · push Not at hgood
      obtain ⟨v, hvT, hvlt⟩ := hgood
      set T' := T.erase v
      have hT'sub : T' ⊆ T := Finset.erase_subset v T
      have hT'card : T'.card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hvT
      have hT'eq : T'.card + 1 = T.card := Finset.card_erase_add_one hvT
      -- Bound edges dropped by erasing v: at most 2 * deg_T(v)
      have hdrop : (E.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T)).card ≤
          (E.filter (fun e => e.1 ∈ T' ∧ e.2 ∈ T')).card + 2 * (T.filter (fun u => (u, v) ∈ E)).card := by
        let D1 : Finset (α × α) := (T.filter (fun u => (u, v) ∈ E)).image (fun u => (u, v))
        let D2 : Finset (α × α) := (T.filter (fun u => (u, v) ∈ E)).image (fun u => (v, u))
        have hsub : E.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T) ⊆
            E.filter (fun e => e.1 ∈ T' ∧ e.2 ∈ T') ∪ (D1 ∪ D2) := by
          intro ⟨a, b⟩ he
          have hef := Finset.mem_filter.mp he
          by_cases ha : a = v
          · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
            rw [ha] at hef ⊢
            exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hef.2.2, hsym v b hef.1⟩, rfl⟩
          · by_cases hb : b = v
            · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
              rw [hb] at hef ⊢
              exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨hef.2.1, hef.1⟩, rfl⟩
            · refine Finset.mem_union_left _ ?_
              exact Finset.mem_filter.mpr ⟨hef.1, Finset.mem_erase.mpr ⟨ha, hef.2.1⟩, Finset.mem_erase.mpr ⟨hb, hef.2.2⟩⟩
        have hD1 : D1.card ≤ (T.filter (fun u => (u, v) ∈ E)).card := Finset.card_image_le
        have hD2 : D2.card ≤ (T.filter (fun u => (u, v) ∈ E)).card := Finset.card_image_le
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (E.filter (fun e => e.1 ∈ T' ∧ e.2 ∈ T')) (D1 ∪ D2)
        have h3 := Finset.card_union_le D1 D2
        omega
      obtain ⟨U, hUT', hEU, hdegU⟩ := ih T'.card hT'card T' rfl
      refine ⟨U, hUT'.trans hT'sub, ?_, hdegU⟩
      have hUle : U.card ≤ T'.card := Finset.card_le_card hUT'
      have hdiff_nat : T.card - U.card = (T'.card - U.card) + 1 := by omega
      have hdiffR : ((T.card - U.card : ℕ) : ℝ) = ((T'.card - U.card : ℕ) : ℝ) + 1 := by
        exact_mod_cast hdiff_nat
      have hdropR : ((E.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T)).card : ℝ) ≤
          ((E.filter (fun e => e.1 ∈ T' ∧ e.2 ∈ T')).card : ℝ) +
            2 * ((T.filter (fun u => (u, v) ∈ E)).card : ℝ) := by exact_mod_cast hdrop
      rw [← hcard, hdiffR]
      nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18.H1 := by
  intro δ hδ
  refine ⟨24 * δ ^ 3, by positivity, ⌈4 / δ⌉₊ + 1, ?_⟩
  intro S hSN hdense
  set n : ℕ := S.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1 ≤ n := le_trans (by omega) hSN
    exact Nat.cast_pos.mpr h1
  have hn_d : 4 ≤ δ * (n : ℝ) := by
    have h1 : (⌈4 / δ⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) hSN)
    have h2 : 4 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    rwa [div_le_iff₀ hδ, mul_comm] at h2
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (linesWithPointsFor_finite S).toFinset
  have hL4_card : (L4.card : ℝ) = ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    have h := Set.ncard_eq_toFinset_card (linesWithPointsFor 4 (S : Set ℝ²)) (linesWithPointsFor_finite S)
    exact_mod_cast h.symm
  let E : Finset (ℝ² × ℝ²) :=
    (S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hE_sym : ∀ u v, (u, v) ∈ E → (v, u) ∈ E := by
    intro u v huv
    have hf := Finset.mem_filter.mp huv
    have hp := Finset.mem_product.mp hf.1
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hp.2, hp.1⟩, hf.2.1.symm, line_comm u v ▸ hf.2.2⟩
  have hE_card : 12 * L4.card ≤ E.card := by
    have hdisj : (L4 : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => ((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)) := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := Finset.mem_filter.mp he1
      have h2 := Finset.mem_filter.mp he2
      have hp1 := Finset.mem_product.mp h1.1
      have hp2 := Finset.mem_product.mp h2.1
      have hL1m : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL1
      have hL2m : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL2
      obtain ⟨⟨a1, _, b1, _, _, rfl⟩, _⟩ := hL1m
      obtain ⟨⟨a2, _, b2, _, _, rfl⟩, _⟩ := hL2m
      have heq1 := line_eq_of_mem_of_ne h1.2 (Finset.mem_filter.mp hp1.1).2 (Finset.mem_filter.mp hp1.2).2
      have heq2 := line_eq_of_mem_of_ne h1.2 (Finset.mem_filter.mp hp2.1).2 (Finset.mem_filter.mp hp2.2).2
      exact hne (heq1.symm.trans heq2)
    have hsub : L4.biUnion (fun L => ((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)) ⊆ E := by
      intro e he
      obtain ⟨L, hL, heL⟩ := Finset.mem_biUnion.mp he
      have hLm : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL
      have h1 := Finset.mem_filter.mp heL
      have hp := Finset.mem_product.mp h1.1
      have ha := Finset.mem_filter.mp hp.1
      have hb := Finset.mem_filter.mp hp.2
      have hLm_save := hLm
      obtain ⟨⟨a0, _, b0, _, _, rfl⟩, _⟩ := hLm
      have hleq := line_eq_of_mem_of_ne h1.2 ha.2 hb.2
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha.1, hb.1⟩, h1.2, hleq.symm ▸ hLm_save⟩
    have hcard_each : ∀ L ∈ L4,
        (((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)).card = 12 := by
      intro L hL
      set P := S.filter (· ∈ L)
      have hP4 : P.card = 4 := filter_mem_line_card_eq_four ((Set.Finite.mem_toFinset _).mp hL)
      have hsplit : ((P ×ˢ P).filter (fun e => e.1 ≠ e.2)).card +
          ((P ×ˢ P).filter (fun e => ¬ e.1 ≠ e.2)).card = (P ×ˢ P).card :=
        Finset.card_filter_add_card_filter_not _
      have hdiag : ((P ×ˢ P).filter (fun e => ¬ e.1 ≠ e.2)).card = P.card := by
        have heq : (P ×ˢ P).filter (fun e => ¬ e.1 ≠ e.2) = P.image (fun x => (x, x)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
          · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
      rw [Finset.card_product, hdiag, hP4] at hsplit
      omega
    calc 12 * L4.card = ∑ _L ∈ L4, 12 := by simp [mul_comm]
      _ = ∑ L ∈ L4, (((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)).card :=
          (Finset.sum_congr rfl hcard_each).symm
      _ = (L4.biUnion (fun L => ((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ E.card := Finset.card_le_card hsub
  have hE_ge : 12 * δ * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have h1 : 12 * (L4.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hE_card
    rw [hL4_card] at h1
    linarith
  have hES : E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S) = E := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, E, Finset.mem_product]
    tauto
  obtain ⟨U, hUS, hEU_raw, hdegU⟩ := min_deg_prune E hE_sym (3 * δ * (n : ℝ)) (by positivity) S
  rw [hES] at hEU_raw
  let EU : Finset (ℝ² × ℝ²) := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
  have hEU_ge : 6 * δ * (n : ℝ) ^ 2 ≤ (EU.card : ℝ) := by
    have hdiff_le : ((S.card - U.card : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le S.card U.card
    have h1 : 2 * (3 * δ * (n : ℝ)) * ((S.card - U.card : ℕ) : ℝ) ≤ 6 * δ * (n : ℝ) ^ 2 := by
      nlinarith
    change (E.card : ℝ) - 2 * (3 * δ * (n : ℝ)) * ((S.card - U.card : ℕ) : ℝ) ≤ (EU.card : ℝ) at hEU_raw
    linarith
  let P3 : Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])
  let ExtA : ℝ² × ℝ² → Finset ℝ² := fun e =>
    U.filter (fun a => (a, e.1) ∈ E ∧ line[ℝ, a, e.1] ≠ line[ℝ, e.1, e.2])
  let ExtD : ℝ² × ℝ² → Finset ℝ² := fun e =>
    U.filter (fun d => (d, e.2) ∈ E ∧ line[ℝ, e.1, e.2] ≠ line[ℝ, e.2, d])
  have hExtA_ge : ∀ e ∈ EU, 2 * δ * (n : ℝ) ≤ ((ExtA e).card : ℝ) := by
    intro ⟨b, c'⟩ he
    have hef := Finset.mem_filter.mp he
    have hbc_L : line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Finset.mem_filter.mp hef.1).2.2
    have hsplit : (ExtA (b, c')).card +
        ((U.filter (fun a => (a, b) ∈ E)).filter (fun a => ¬ line[ℝ, a, b] ≠ line[ℝ, b, c'])).card =
        (U.filter (fun a => (a, b) ∈ E)).card := by
      have h1 : ExtA (b, c') = (U.filter (fun a => (a, b) ∈ E)).filter (fun a => line[ℝ, a, b] ≠ line[ℝ, b, c']) := by
        ext a; simp only [ExtA, Finset.mem_filter]; tauto
      rw [h1]
      exact Finset.card_filter_add_card_filter_not _
    have hbad_le : ((U.filter (fun a => (a, b) ∈ E)).filter (fun a => ¬ line[ℝ, a, b] ≠ line[ℝ, b, c'])).card ≤ 4 := by
      have hsub : (U.filter (fun a => (a, b) ∈ E)).filter (fun a => ¬ line[ℝ, a, b] ≠ line[ℝ, b, c']) ⊆
          S.filter (· ∈ line[ℝ, b, c']) := by
        intro a ha
        have h1 := Finset.mem_filter.mp ha
        have h2 := Finset.mem_filter.mp h1.1
        have hleq : line[ℝ, a, b] = line[ℝ, b, c'] := not_not.mp h1.2
        exact Finset.mem_filter.mpr ⟨hUS h2.1, hleq ▸ left_mem_affineSpan_pair ℝ a b⟩
      exact (Finset.card_le_card hsub).trans (filter_mem_line_card_eq_four hbc_L).le
    have hdeg := hdegU b hef.2.1
    have hsplitR : ((ExtA (b, c')).card : ℝ) +
        (((U.filter (fun a => (a, b) ∈ E)).filter (fun a => ¬ line[ℝ, a, b] ≠ line[ℝ, b, c'])).card : ℝ) =
        ((U.filter (fun a => (a, b) ∈ E)).card : ℝ) := by exact_mod_cast hsplit
    have hbadR : (((U.filter (fun a => (a, b) ∈ E)).filter (fun a => ¬ line[ℝ, a, b] ≠ line[ℝ, b, c'])).card : ℝ) ≤ 4 := by
      exact_mod_cast hbad_le
    linarith
  have hExtD_ge : ∀ e ∈ EU, 2 * δ * (n : ℝ) ≤ ((ExtD e).card : ℝ) := by
    intro ⟨b, c'⟩ he
    have hef := Finset.mem_filter.mp he
    have hbc_L : line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Finset.mem_filter.mp hef.1).2.2
    have hsplit : (ExtD (b, c')).card +
        ((U.filter (fun d => (d, c') ∈ E)).filter (fun d => ¬ line[ℝ, b, c'] ≠ line[ℝ, c', d])).card =
        (U.filter (fun d => (d, c') ∈ E)).card := by
      have h1 : ExtD (b, c') = (U.filter (fun d => (d, c') ∈ E)).filter (fun d => line[ℝ, b, c'] ≠ line[ℝ, c', d]) := by
        ext d; simp only [ExtD, Finset.mem_filter]; tauto
      rw [h1]
      exact Finset.card_filter_add_card_filter_not _
    have hbad_le : ((U.filter (fun d => (d, c') ∈ E)).filter (fun d => ¬ line[ℝ, b, c'] ≠ line[ℝ, c', d])).card ≤ 4 := by
      have hsub : (U.filter (fun d => (d, c') ∈ E)).filter (fun d => ¬ line[ℝ, b, c'] ≠ line[ℝ, c', d]) ⊆
          S.filter (· ∈ line[ℝ, b, c']) := by
        intro d hd
        have h1 := Finset.mem_filter.mp hd
        have h2 := Finset.mem_filter.mp h1.1
        have hleq : line[ℝ, b, c'] = line[ℝ, c', d] := not_not.mp h1.2
        exact Finset.mem_filter.mpr ⟨hUS h2.1, hleq.symm ▸ right_mem_affineSpan_pair ℝ c' d⟩
      exact (Finset.card_le_card hsub).trans (filter_mem_line_card_eq_four hbc_L).le
    have hdeg := hdegU c' hef.2.2
    have hsplitR : ((ExtD (b, c')).card : ℝ) +
        (((U.filter (fun d => (d, c') ∈ E)).filter (fun d => ¬ line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) =
        ((U.filter (fun d => (d, c') ∈ E)).card : ℝ) := by exact_mod_cast hsplit
    have hbadR : (((U.filter (fun d => (d, c') ∈ E)).filter (fun d => ¬ line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) ≤ 4 := by
      exact_mod_cast hbad_le
    linarith
  have hP3_inj : ∑ e ∈ EU, ((ExtA e).card * (ExtD e).card) ≤ P3.card := by
    have hdisj : (EU : Set (ℝ² × ℝ²)).PairwiseDisjoint
        (fun e => ((ExtA e) ×ˢ (ExtD e)).image (fun p => (p.1, e.1, e.2, p.2))) := by
      intro e1 _ e2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hq2
      apply hne
      simp only [Prod.mk.injEq] at h2; exact Prod.ext h2.2.1.symm h2.2.2.1.symm
    have hsub : EU.biUnion (fun e => ((ExtA e) ×ˢ (ExtD e)).image (fun p => (p.1, e.1, e.2, p.2))) ⊆ P3 := by
      intro q hq
      obtain ⟨⟨b, c'⟩, he, hq'⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨⟨a, d⟩, hp, rfl⟩ := Finset.mem_image.mp hq'
      have hpp := Finset.mem_product.mp hp
      have ha := Finset.mem_filter.mp hpp.1
      have hd := Finset.mem_filter.mp hpp.2
      have hbc := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      have hab := Finset.mem_filter.mp ha.2.1
      have hdc := Finset.mem_filter.mp hd.2.1
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
      refine ⟨⟨hUS ha.1, (Finset.mem_product.mp hbc.1).1, (Finset.mem_product.mp hbc.1).2, hUS hd.1⟩,
        hab.2.1, hbc.2.1, hdc.2.1.symm, hab.2.2, hbc.2.2, ?_, ha.2.2, hd.2.2⟩
      rw [line_comm]
      exact hdc.2.2
    calc ∑ e ∈ EU, ((ExtA e).card * (ExtD e).card)
        = ∑ e ∈ EU, ((ExtA e) ×ˢ (ExtD e)).card := by
          refine Finset.sum_congr rfl fun e _ => (Finset.card_product _ _).symm
      _ = ∑ e ∈ EU, (((ExtA e) ×ˢ (ExtD e)).image (fun p => (p.1, e.1, e.2, p.2))).card := by
          refine Finset.sum_congr rfl fun e _ => (Finset.card_image_of_injective _ ?_).symm
          rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2.2
      _ = (EU.biUnion (fun e => ((ExtA e) ×ˢ (ExtD e)).image (fun p => (p.1, e.1, e.2, p.2)))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ P3.card := Finset.card_le_card hsub
  have hsum_lb : 24 * δ ^ 3 * (n : ℝ) ^ 4 ≤ ∑ e ∈ EU, (((ExtA e).card : ℝ) * ((ExtD e).card : ℝ)) := by
    have hterm : ∀ e ∈ EU, 4 * δ ^ 2 * (n : ℝ) ^ 2 ≤ ((ExtA e).card : ℝ) * ((ExtD e).card : ℝ) := by
      intro e he
      have hA := hExtA_ge e he
      have hD := hExtD_ge e he
      nlinarith
    calc 24 * δ ^ 3 * (n : ℝ) ^ 4
        = (6 * δ * (n : ℝ) ^ 2) * (4 * δ ^ 2 * (n : ℝ) ^ 2) := by ring
      _ ≤ (EU.card : ℝ) * (4 * δ ^ 2 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hEU_ge (by positivity)
      _ = ∑ _e ∈ EU, (4 * δ ^ 2 * (n : ℝ) ^ 2) := by simp [mul_comm]
      _ ≤ ∑ e ∈ EU, (((ExtA e).card : ℝ) * ((ExtD e).card : ℝ)) := Finset.sum_le_sum hterm
  have hP3R : ∑ e ∈ EU, (((ExtA e).card : ℝ) * ((ExtD e).card : ℝ)) ≤ (P3.card : ℝ) := by
    exact_mod_cast hP3_inj
  change 24 * δ ^ 3 * (n : ℝ) ^ 4 ≤ (P3.card : ℝ)
  exact hsum_lb.trans hP3R
