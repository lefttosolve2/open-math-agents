import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2
import Mathlib

/-!
# Full blocks for the weighted trace problem

The input is a family on a finite core, closed under one-point extensions up
to rank `r`. We may add full edges until it has a matching of the largest
allowed size. Maximizing the number of covered vertices then makes every
edge in the matching full. When the input is shifted, add missing full
edges in order of increasing vertex sum to preserve that condition.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1

open Finset

private theorem insert_disjoint_block {α : Type*} [DecidableEq α]
    {M : Finset (Finset α)} {E : Finset α}
    (h : (M : Set (Finset α)).Pairwise Disjoint) (hE : ∀ T ∈ M, Disjoint E T) :
    (↑(insert E M) : Set (Finset α)).Pairwise Disjoint := by
  intro A ha B hb hab
  rcases mem_insert.mp ha with rfl | haM <;> rcases mem_insert.mp hb with rfl | hbM
  · exact (hab rfl).elim
  · exact hE B hbM
  · exact (hE A haM).symm
  · exact h haM hbM hab

/-- Fit disjoint full blocks in any core with enough vertices. -/
theorem full_layer_matching {α : Type*} [DecidableEq α] (Q : Finset α) (r s : ℕ)
    (hr : 0 < r) (room : r * s ≤ Q.card) : (Q.powersetCard r).HasHypergraphMatching s := by
  classical
  induction s generalizing Q with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ s ih =>
    rw [Nat.mul_succ] at room
    obtain ⟨E, hEQ, hEr⟩ := exists_subset_card_eq (s := Q) (n := r) (by omega)
    obtain ⟨M, hM, hc, hd⟩ := ih (Q \ E) (by rw [card_sdiff_of_subset hEQ, hEr]; omega)
    have avoid (T) (hT : T ∈ M) : Disjoint E T :=
      disjoint_left.mpr (fun _ he ht => (mem_sdiff.mp ((mem_powersetCard.mp (hM hT)).1 ht)).2 he)
    have E_not : E ∉ M := fun h => (card_pos.mp (hEr.trans_gt hr)).ne_empty
      (disjoint_self.mp (avoid E h))
    exact ⟨insert E M, insert_subset (mem_powersetCard.mpr ⟨hEQ, hEr⟩)
      (hM.trans (powersetCard_mono sdiff_subset)), by rw [card_insert_of_notMem E_not, hc],
      insert_disjoint_block hd avoid⟩

/-- A matching of short traces can be chosen full when unused core vertices
may be added to a trace. -/
theorem fill_matching {α : Type*} [DecidableEq α] (Q : Finset α)
    (H : Finset (Finset α)) (r s : ℕ) (room : r * s ≤ Q.card)
    (sized : ∀ E ∈ H, E ⊆ Q ∧ E.card ≤ r)
    (up : ∀ E ∈ H, E.card < r → ∀ x ∈ Q, x ∉ E → insert x E ∈ H)
    (matching : H.HasHypergraphMatching s) :
    (H ∩ Q.powersetCard r).HasHypergraphMatching s := by
  classical
  let candidates := H.powerset.filter (fun M : Finset (Finset α) =>
    M.card = s ∧ (M : Set (Finset α)).Pairwise Disjoint)
  have existsM : candidates.Nonempty := by
    obtain ⟨M, hM, hc, hd⟩ := matching
    exact ⟨M, mem_filter.mpr ⟨mem_powerset.mpr hM, hc, hd⟩⟩
  obtain ⟨M, hm, maximal⟩ := candidates.exists_max_image (fun M => ∑ A ∈ M, A.card) existsM
  obtain ⟨hMH, hc, hd⟩ := mem_filter.mp hm
  have sub := mem_powerset.mp hMH
  refine ⟨M, ?_, hc, hd⟩
  intro E hE
  refine mem_inter.mpr ⟨sub hE, mem_powersetCard.mpr ⟨(sized E (sub hE)).1, ?_⟩⟩
  by_contra hbad
  have small : E.card < r := lt_of_le_of_ne (sized E (sub hE)).2 hbad
  have total : (M.biUnion id).card < Q.card := by
    have hsum : (∑ A ∈ M, A.card) < ∑ _A ∈ M, r :=
      sum_lt_sum (fun A h => (sized A (sub h)).2) ⟨E, hE, small⟩
    rw [sum_const, hc, smul_eq_mul, Nat.mul_comm] at hsum
    have hcount : (M.biUnion id).card = ∑ A ∈ M, A.card := card_biUnion hd
    omega
  obtain ⟨x, hxQ, hx⟩ := not_subset.mp (fun (h : Q ⊆ M.biUnion id) => total.not_ge (card_le_card h))
  have fresh (A) (hA : A ∈ M) : x ∉ A := fun h => hx (mem_biUnion.mpr ⟨A, hA, h⟩)
  let E' := insert x E
  have enlarged : E' ∈ H := up E (sub hE) small x hxQ (fresh E hE)
  have E'_not : E' ∉ M.erase E :=
    fun h => fresh E' (mem_of_mem_erase h) (mem_insert_self _ _)
  have separated (A) (hA : A ∈ M.erase E) : Disjoint E' A := by
    apply disjoint_left.mpr
    intro y hy hyA
    rcases mem_insert.mp hy with rfl | he
    · exact fresh A (mem_of_mem_erase hA) hyA
    · exact disjoint_left.mp (hd hE (mem_of_mem_erase hA) (ne_of_mem_erase hA).symm) he hyA
  have alt : insert E' (M.erase E) ∈ candidates := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (insert_subset enlarged ((erase_subset _ _).trans sub)),
      by rw [card_insert_of_notMem E'_not, card_erase_add_one hE, hc],
      insert_disjoint_block (fun _ ha _ hb h => hd (mem_of_mem_erase ha) (mem_of_mem_erase hb) h)
        separated⟩
  have upper := maximal _ alt
  rw [sum_insert E'_not] at upper
  have old := sum_erase_add M (fun A : Finset α => A.card) hE
  have extra : E'.card = E.card + 1 := card_insert_of_notMem (fresh E hE)
  omega

private theorem shift_safe {n k : ℕ} {H : Finset (Finset (Fin n))} {E : Finset (Fin n)}
    {i j : Fin n} (hij : i < j) (hi : i ∉ E) (hj : j ∈ E)
    (sh : ∀ A ∈ H, j ∈ A → i ∉ A → insert i (A.erase j) ∈ H)
    (safe : ¬ (insert E H).HasHypergraphMatching k) :
    ¬ (insert (insert i (E.erase j)) H).HasHypergraphMatching k := by
  classical
  have step (A : Finset (Fin n)) (hiA : i ∉ A) (hjA : j ∈ A) :
      UV.compress {i} {j} A = insert i (A.erase j) := by
    rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr hiA) (singleton_subset_iff.mpr hjA)]
    ext x
    by_cases hx : x = i
    · subst x; simp [hij.ne]
    · simp [hx, and_comm]
  have sub : insert (insert i (E.erase j)) H ⊆ UV.compression {i} {j} (insert E H) := by
    apply insert_subset
    · rw [← step E hi hj]
      exact UV.compress_mem_compression (mem_insert_self _ _)
    · intro A ha
      apply UV.mem_compression.mpr
      refine Or.inl ⟨mem_insert_of_mem ha, mem_insert_of_mem ?_⟩
      by_cases move : Disjoint ({i} : Finset _) A ∧ ({j} : Finset _) ⊆ A
      · rw [step A (disjoint_singleton_left.mp move.1) (singleton_subset_iff.mp move.2)]
        exact sh A ha (singleton_subset_iff.mp move.2) (disjoint_singleton_left.mp move.1)
      · change (if Disjoint ({i} : Finset _) A ∧ ({j} : Finset _) ⊆ A then _ else A) ∈ H
        rwa [if_neg move]
  rintro ⟨M, hM, hc, hd⟩
  exact safe (OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2.matching_of_shift hij.ne
    ⟨M, hM.trans sub, hc, hd⟩)

private theorem missing_witness {α : Type*} [DecidableEq α] {s : ℕ}
    (H : Finset (Finset α)) (free : ¬ H.HasHypergraphMatching (s + 1))
    (E : Finset α) (creates : (insert E H).HasHypergraphMatching (s + 1)) :
    (H.filter (Disjoint E)).HasHypergraphMatching s := by
  classical
  obtain ⟨M, hM, hc, hd⟩ := creates
  have uses : E ∈ M := by
    by_contra h
    apply free
    exact ⟨M, fun A hA => (mem_insert.mp (hM hA)).resolve_left (fun he => h (he ▸ hA)), hc, hd⟩
  refine ⟨M.erase E, ?_, by have := card_erase_add_one uses; omega, ?_⟩
  · intro A hA
    exact mem_filter.mpr ⟨(mem_insert.mp (hM (mem_of_mem_erase hA))).resolve_left (ne_of_mem_erase hA),
      hd uses (mem_of_mem_erase hA) (ne_of_mem_erase hA).symm⟩
  · intro A hA B hB hne
    exact hd (mem_of_mem_erase hA) (mem_of_mem_erase hB) hne

/-- Adding safe full edges in order of increasing vertex sum preserves shifting.
One can do so until the family has a matching of `s` full edges, without
introducing a matching of size `s+1` or changing the proper traces. -/
theorem saturate_full_blocks {n : ℕ} (Q : Finset (Fin n)) (G : Finset (Finset (Fin n)))
    (r s : ℕ) (hr : 0 < r) (room : r * s ≤ Q.card)
    (sized : ∀ E ∈ G, E ⊆ Q ∧ E.card ≤ r)
    (up : ∀ E ∈ G, E.card < r → ∀ x ∈ Q, x ∉ E → insert x E ∈ G)
    (shifted : ∀ E ∈ G, ∀ i j : Fin n, i ∈ Q → i < j → j ∈ E → i ∉ E →
      insert i (E.erase j) ∈ G) (free : ¬ G.HasHypergraphMatching (s + 1)) :
    ∃ H : Finset (Finset (Fin n)), G ⊆ H ∧ H ⊆ G ∪ Q.powersetCard r ∧
      (∀ E ∈ H, ∀ i j : Fin n, i ∈ Q → i < j → j ∈ E → i ∉ E → insert i (E.erase j) ∈ H) ∧
      ¬ H.HasHypergraphMatching (s + 1) ∧ (H ∩ Q.powersetCard r).HasHypergraphMatching s ∧
      ∀ E ∈ Q.powersetCard r, E ∉ H → (H.filter (Disjoint E)).HasHypergraphMatching s := by
  classical
  let closed (H : Finset (Finset (Fin n))) := ∀ E ∈ H, ∀ i j : Fin n, i ∈ Q → i < j →
    j ∈ E → i ∉ E → insert i (E.erase j) ∈ H
  let U := G ∪ Q.powersetCard r
  let families := U.powerset.filter (fun H => G ⊆ H ∧ closed H ∧ ¬ H.HasHypergraphMatching (s + 1))
  have start : G ∈ families :=
    mem_filter.mpr ⟨mem_powerset.mpr subset_union_left, Subset.rfl, shifted, free⟩
  obtain ⟨H, hH, maxH⟩ := families.exists_max_image Finset.card ⟨G, start⟩
  obtain ⟨hHU', hGH, hsh, hfree⟩ := mem_filter.mp hH
  have hHU := mem_powerset.mp hHU'
  have saturated : ∀ A ∈ Q.powersetCard r, A ∉ H → (H.filter (Disjoint A)).HasHypergraphMatching s := by
    intro A ha haH
    apply missing_witness H hfree
    by_contra safe
    let safeMissing := (Q.powersetCard r \ H).filter (fun T => ¬ (insert T H).HasHypergraphMatching (s + 1))
    obtain ⟨E, hm, least⟩ := safeMissing.exists_min_image (fun T => ∑ x ∈ T, (x : ℕ))
      ⟨A, mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha, haH⟩, safe⟩⟩
    obtain ⟨hem, hesafe⟩ := mem_filter.mp hm
    obtain ⟨hEQr, hEH⟩ := mem_sdiff.mp hem
    have shift_insert : closed (insert E H) := by
      intro D hD i j hi hij hj hiD
      rcases mem_insert.mp hD with heq | hd
      · subst D
        apply mem_insert_of_mem
        by_contra habs
        have hiErase : i ∉ E.erase j := fun h => hiD (mem_of_mem_erase h)
        have hfull : insert i (E.erase j) ∈ Q.powersetCard r := by
          refine mem_powersetCard.mpr ⟨insert_subset hi ((erase_subset _ _).trans (mem_powersetCard.mp hEQr).1), ?_⟩
          rw [card_insert_of_notMem hiErase, card_erase_add_one hj, (mem_powersetCard.mp hEQr).2]
        have shifted_safe := shift_safe hij hiD hj (fun T hT => hsh T hT i j hi hij) hesafe
        have hle := least _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfull, habs⟩, shifted_safe⟩)
        rw [sum_insert hiErase] at hle
        have old := sum_erase_add E (fun x : Fin n => (x : ℕ)) hj
        have hij' : (i : ℕ) < (j : ℕ) := hij
        omega
      · exact mem_insert_of_mem (hsh D hd i j hi hij hj hiD)
    have valid : insert E H ∈ families := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_union_right _ hEQr) hHU),
        hGH.trans (subset_insert _ _), shift_insert, hesafe⟩
    have hle := maxH _ valid
    rw [card_insert_of_notMem hEH] at hle
    omega
  refine ⟨H, hGH, hHU, hsh, hfree, ?_, saturated⟩
  apply fill_matching Q H r s room
  · intro A hA
    rcases mem_union.mp (hHU hA) with ha | ha
    · exact sized A ha
    · exact ⟨(mem_powersetCard.mp ha).1, (mem_powersetCard.mp ha).2.le⟩
  · intro A hA hsmall x hx hxa
    rcases mem_union.mp (hHU hA) with ha | ha
    · exact hGH (up A ha hsmall x hx hxa)
    · exact (hsmall.ne (mem_powersetCard.mp ha).2).elim
  by_cases all_full : Q.powersetCard r ⊆ H
  · obtain ⟨M, hM, hc, hd⟩ := full_layer_matching Q r s hr room
    exact ⟨M, hM.trans all_full, hc, hd⟩
  obtain ⟨A, ha, hnot⟩ := not_subset.mp all_full
  obtain ⟨M, hm, hc, hd⟩ := saturated A ha hnot
  exact ⟨M, hm.trans (filter_subset _ _), hc, hd⟩

/-- A monotone clique comparison only needs its last strict point.
For the star, test a point where the difference of the two weights is
locally maximal within the star interval. The ambient labels of the
family stay fixed while the scalar ground size varies. -/
private theorem critical_weights (lo hi n c d : ℕ) (W S : ℕ → ℕ) (monoW : Monotone W)
    (hn : lo ≤ n) (hn' : n < hi)
    (clique : ∀ v, lo ≤ v → v < hi → S v < c →
      (v + 1 < hi → c ≤ S (v + 1)) → W v ≤ d)
    (star : ∀ v, lo ≤ v → v < hi → c ≤ S v →
      (lo < v → c ≤ S (v - 1) → W (v - 1) + S v ≤ W v + S (v - 1)) →
      (v + 1 < hi → c ≤ S (v + 1) → W (v + 1) + S v ≤ W v + S (v + 1)) →
      W v ≤ d + (S v - c)) :
    W n ≤ d + (max c (S n) - c) := by
  classical
  by_cases hc : S n < c
  · let A := (range hi).filter (fun v => lo ≤ v ∧ S v < c)
    have hnA : n ∈ A := mem_filter.mpr ⟨mem_range.mpr hn', hn, hc⟩
    let v := A.max' ⟨n, hnA⟩
    have hv := mem_filter.mp (A.max'_mem ⟨n, hnA⟩)
    have last : v + 1 < hi → c ≤ S (v + 1) := by
      intro hv'
      by_contra! h
      have hm : v + 1 ∈ A := mem_filter.mpr ⟨mem_range.mpr hv', by omega, h⟩
      have : v + 1 ≤ v := A.le_max' _ hm
      omega
    have hl := clique v hv.2.1 (mem_range.mp hv.1) hv.2.2 last
    have hnv : n ≤ v := A.le_max' _ hnA
    exact le_trans (monoW hnv) (by omega)
  · let A := (range hi).filter (fun v => lo ≤ v ∧ c ≤ S v)
    have hnA : n ∈ A := mem_filter.mpr ⟨mem_range.mpr hn', hn, by omega⟩
    obtain ⟨v, hvA, hmax⟩ := A.exists_max_image (fun u => (W u : ℤ) - S u) ⟨n, hnA⟩
    obtain ⟨hvhi, hvlo, hcv⟩ := mem_filter.mp hvA
    have hvtop := mem_range.mp hvhi
    have cmp (u) (hu : u ∈ A) : W u + S v ≤ W v + S u := by
      have h := hmax u hu
      omega
    have localBound := star v hvlo hvtop hcv
      (fun hv hprev => cmp _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hprev⟩))
      (fun hv hnext => cmp _ (mem_filter.mpr ⟨mem_range.mpr hv, by omega, hnext⟩))
    have := cmp n hnA
    omega

/-- At the last clique point, missing full edges must pay for all completions
of proper traces. Only full-edge-saturated families with full blocks occur. -/
def H1 : Prop := ∀ r s m v : ℕ, 3 ≤ r → 2 ≤ s →
  r*(s+1) ≤ v → v < (2*(s+1)-1)*r-(s+1)+1 →
  ∀ (B : Finset (Fin m)) (H : Finset (Finset (Fin m))), B.card = r*(s+1)-1 →
    (∀ t ∈ H, t ⊆ B ∧ 2 ≤ t.card ∧ t.card ≤ r) →
    (∀ t ∈ H, ∀ i j : Fin m, i ∈ B → i < j → j ∈ t → i ∉ t → insert i (t.erase j) ∈ H) →
    (∀ t ∈ H, t.card < r → ∀ i ∈ B, i ∉ t → insert i t ∈ H) →
    ¬ H.HasHypergraphMatching (s+1) → (H ∩ B.powersetCard r).HasHypergraphMatching s →
    (∀ E ∈ B.powersetCard r, E ∉ H → (H.filter (Disjoint E)).HasHypergraphMatching s) →
    let S := fun u : ℕ => u.choose r - (u-(s+1)+1).choose r
    S v < B.card.choose r → (v+1 < (2*(s+1)-1)*r-(s+1)+1 → B.card.choose r ≤ S (v+1)) →
    (∑ t ∈ H.filter (fun A => A.card < r), (v-B.card).choose (r-t.card)) ≤
      (B.powersetCard r \ H).card

/-- In the star range, the short traces may also use the surplus of the
star size over the clique size. The difference needs checking only at a
local maximum, with one-sided comparisons at the ends of the interval. -/
def H2 : Prop := ∀ r s m v : ℕ, 3 ≤ r → 2 ≤ s →
  r*(s+1) ≤ v → v < (2*(s+1)-1)*r-(s+1)+1 →
  ∀ (B : Finset (Fin m)) (H : Finset (Finset (Fin m))), B.card = r*(s+1)-1 →
    (∀ t ∈ H, t ⊆ B ∧ 2 ≤ t.card ∧ t.card ≤ r) →
    (∀ t ∈ H, ∀ i j : Fin m, i ∈ B → i < j → j ∈ t → i ∉ t → insert i (t.erase j) ∈ H) →
    (∀ t ∈ H, t.card < r → ∀ i ∈ B, i ∉ t → insert i t ∈ H) →
    ¬ H.HasHypergraphMatching (s+1) → (H ∩ B.powersetCard r).HasHypergraphMatching s →
    (∀ E ∈ B.powersetCard r, E ∉ H → (H.filter (Disjoint E)).HasHypergraphMatching s) →
    let W := fun u : ℕ => ∑ t ∈ H.filter (fun A => A.card < r), (u-B.card).choose (r-t.card)
    let S := fun u : ℕ => u.choose r - (u-(s+1)+1).choose r
    B.card.choose r ≤ S v →
    (r*(s+1) < v → B.card.choose r ≤ S (v-1) → W (v-1) + S v ≤ W v + S (v-1)) →
    (v+1 < (2*(s+1)-1)*r-(s+1)+1 → B.card.choose r ≤ S (v+1) → W (v+1) + S v ≤ W v + S (v+1)) →
    W v ≤ (B.powersetCard r \ H).card + (S v - B.card.choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2.H2 := by
  classical
  intro hcl hst r n k hr hk low hi B G hB sized shifted up free
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hrs : r*s ≤ B.card := by rw [hB, Nat.mul_succ]; omega
  obtain ⟨H, sub, sup, sh, no_match, blocks, holes⟩ := saturate_full_blocks B G r s
    (by omega) hrs (fun T hT => ⟨(sized T hT).1, (sized T hT).2.2⟩) up shifted free
  have hsized (T) (hT : T ∈ H) : T ⊆ B ∧ 2 ≤ T.card ∧ T.card ≤ r := by
    rcases mem_union.mp (sup hT) with h | h
    · exact sized T h
    · obtain ⟨hTB, hc⟩ := mem_powersetCard.mp h
      exact ⟨hTB, by omega, hc.le⟩
  have hup (T) (hT : T ∈ H) (lt : T.card < r) (i) (hiB : i ∈ B) (hti : i ∉ T) :
      insert i T ∈ H := by
    rcases mem_union.mp (sup hT) with h | h
    · exact sub (up T h lt i hiB hti)
    · exact (lt.ne (mem_powersetCard.mp h).2).elim
  let W := fun u : ℕ => ∑ t ∈ H.filter (fun A => A.card < r), (u-B.card).choose (r-t.card)
  let S := fun u : ℕ => u.choose r - (u-(s+1)+1).choose r
  have monoW : Monotone W := fun _ _ h => sum_le_sum (fun T _ =>
    Nat.choose_le_choose _ (Nat.sub_le_sub_right h B.card))
  have cap := critical_weights _ _ n (B.card.choose r) (B.powersetCard r \ H).card
    W S monoW low hi
    (fun v lv hv => hcl r s n v hr (by omega) lv hv B H hB hsized sh hup no_match blocks holes)
    (fun v lv hv => hst r s n v hr (by omega) lv hv B H hB hsized sh hup no_match blocks holes)
  have full : H.filter (fun A => ¬ A.card < r) = B.powersetCard r ∩ H := by
    ext T
    simp only [mem_filter, mem_inter, mem_powersetCard]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨⟨(hsized T ht).1, by have := (hsized T ht).2.2; omega⟩, ht⟩
    · rintro ⟨⟨_, hc⟩, ht⟩
      exact ⟨ht, by omega⟩
  have full_weight : (∑ T ∈ B.powersetCard r ∩ H, (n-B.card).choose (r-T.card)) =
      (B.powersetCard r ∩ H).card := by
    calc _ = ∑ _T ∈ B.powersetCard r ∩ H, 1 := sum_congr rfl (fun T hT => by
          rw [(mem_powersetCard.mp (mem_inter.mp hT).1).2, Nat.sub_self, Nat.choose_zero_right])
         _ = _ := by simp
  have partition := sum_filter_add_sum_filter_not H (fun T => T.card < r)
    (fun T => (n-B.card).choose (r-T.card))
  rw [full, full_weight] at partition
  change W n + _ = _ at partition
  have accounting := card_sdiff_add_card_inter (B.powersetCard r) H
  rw [card_powersetCard] at accounting
  have enlarged := sum_le_sum_of_subset_of_nonneg (f := fun T : Finset (Fin n) =>
    (n-B.card).choose (r-T.card)) sub (fun _ _ _ => Nat.zero_le _)
  rw [← hB]
  change _ ≤ max (B.card.choose r) (S n)
  omega

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1
