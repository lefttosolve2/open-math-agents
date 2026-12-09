import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-! Relabel the heavy rows and their point fibers to normalize the three-secant through points 1 and 18. -/

-- Step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @denstu473

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model)
    (pairs : ∀ p q : Points, p ≠ q → ∃! l : Rows, M l p = true ∧ M l q = true)
    (three : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 => L M c (.inl p) = true).card = 1)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := pairs (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := three b
    have sub : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨s, hs, sp, sq⟩ := sub
    have sh := (mem_filter.mp hs).2
    have sep (t : Fin 19) (ne : s ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D s) (D t) := by
      apply disjoint_left.mpr
      intro d hds hdt
      obtain ⟨_, _, only⟩ := pairs (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp ((fixed s).symm ▸ hds), mem_A.mp ((fixed t).symm ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := one c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim


private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def E (q : Fin 92) : Finset (Fin 6) :=
  (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private lemma completeRow {M : Model} {b : Fin 37} {r : Fin 19}
    (size : (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3)
    (r1 : r ≠ 1) (r18 : r ≠ 18)
    (h1 : T M b (.inl 1) = true) (h18 : T M b (.inl 18) = true)
    (hr : T M b (.inl r) = true) :
    ∀ p : Fin 19, T M b (.inl p) = decide (p = 1 ∨ p = r ∨ p = 18) := by
  let S := univ.filter fun p : Fin 19 => T M b (.inl p) = true
  let U : Finset (Fin 19) := {1, r, 18}
  have sub : U ⊆ S := by
    intro x hx
    simp only [U, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, h1⟩
    · exact mem_filter.mpr ⟨mem_univ _, hr⟩
    · exact mem_filter.mpr ⟨mem_univ _, h18⟩
  have card : U.card = 3 := by
    rw [show U = {1, r, 18} by rfl, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [r18]
    · simp [Ne.symm r1]
  have eq := eq_of_subset_of_card_le sub (by rw [card]; exact size.le)
  intro p
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have h : p ∈ S ↔ p ∈ U := by rw [eq]
  simpa [S, U] using h

private def composeSwaps {n : ℕ} (swaps : List (Fin n × Fin n)) : Equiv.Perm (Fin n) :=
  swaps.foldl (fun e (p, q) => e.trans (Equiv.swap p q)) (Equiv.refl _)

private def Compatible (r : Fin 19) (α : Equiv.Perm (Fin 6)) (π : Equiv.Perm (Fin 19))
    (ρ : Equiv.Perm (Fin 68)) (ε : Equiv.Perm (Fin 92)) : Prop :=
  (∀ a p, α a ∈ D (π p) ↔ a ∈ D p) ∧
  (∀ a q, α a ∈ E (ε q) ↔ a ∈ E q) ∧
  (∀ c, g (ρ c) = π (g c)) ∧
  (∀ p, (π p = 0 ∨ π p = 17 ∨ π p = 18) ↔ (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ q, (35 ≤ (ε q).val ∧ (ε q).val < 43) ↔ (35 ≤ q.val ∧ q.val < 43)) ∧
  (∀ p, (π p = 1 ∨ π p = r ∨ π p = 18) ↔ (p = 1 ∨ p = 11 ∨ p = 18))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma compatible (r : Fin 19)
    (hr : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16) :
    ∃ α π ρ ε, Compatible r α π ρ ε := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨composeSwaps [],
      composeSwaps [],
      composeSwaps [],
      composeSwaps [], ?_⟩
    unfold Compatible
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨composeSwaps [],
      composeSwaps [(11, 12)],
      composeSwaps [(44, 47), (45, 48), (46, 49)],
      composeSwaps [], ?_⟩
    unfold Compatible
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨composeSwaps [(1, 2)],
      composeSwaps [(3, 5), (4, 6), (11, 13), (12, 14)],
      composeSwaps [(14, 22), (15, 23), (16, 24), (17, 25), (18, 26), (19, 27), (20, 28), (21, 29), (44, 50), (45, 51), (46, 52), (47, 53), (48, 54), (49, 55)],
      composeSwaps [(7, 13), (8, 14), (9, 15), (10, 16), (11, 17), (12, 18)], ?_⟩
    unfold Compatible
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨composeSwaps [(1, 2)],
      composeSwaps [(3, 5), (4, 6), (11, 13), (12, 14), (13, 14)],
      composeSwaps [(14, 22), (15, 23), (16, 24), (17, 25), (18, 26), (19, 27), (20, 28), (21, 29), (44, 50), (45, 51), (46, 52), (47, 53), (48, 54), (49, 55), (50, 53), (51, 54), (52, 55)],
      composeSwaps [(7, 13), (8, 14), (9, 15), (10, 16), (11, 17), (12, 18)], ?_⟩
    unfold Compatible
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨composeSwaps [(1, 3)],
      composeSwaps [(3, 7), (4, 8), (11, 15), (12, 16)],
      composeSwaps [(14, 30), (15, 31), (16, 32), (17, 33), (18, 34), (19, 35), (20, 36), (21, 37), (44, 56), (45, 57), (46, 58), (47, 59), (48, 60), (49, 61)],
      composeSwaps [(7, 19), (8, 20), (9, 21), (10, 22), (11, 23), (12, 24)], ?_⟩
    unfold Compatible
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨composeSwaps [(1, 3)],
      composeSwaps [(3, 7), (4, 8), (11, 15), (12, 16), (15, 16)],
      composeSwaps [(14, 30), (15, 31), (16, 32), (17, 33), (18, 34), (19, 35), (20, 36), (21, 37), (44, 56), (45, 57), (46, 58), (47, 59), (48, 60), (49, 61), (56, 59), (57, 60), (58, 61)],
      composeSwaps [(7, 19), (8, 20), (9, 21), (10, 22), (11, 23), (12, 24)], ?_⟩
    unfold Compatible
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1
  dsimp only
  intro M _rowPairs pairs three one support first
  obtain ⟨r, hr1, hr18, hd1, hd18, b, hb1, hb18, hbr⟩ :=
    triangle M pairs three one (D := D) support 1 18 (by decide) (by decide)
  have hr : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 :=
    (by decide : ∀ p : Fin 19, p ≠ 1 → p ≠ 18 → Disjoint (D p) (D 1) →
      Disjoint (D p) (D 18) → p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16)
      r hr1 hr18 hd1 hd18
  have hb : b ≠ 0 := by
    intro eq
    subst b
    change M (.inr (.inl 0)) (.inl 1) = true at hb1
    simp [first] at hb1
  let σ : Equiv.Perm (Fin 37) := Equiv.swap 1 b
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hb)
  have hσ1 : σ 1 = b := Equiv.swap_apply_left _ _
  obtain ⟨α, π, ρ, ε, hD, hE, hG, hFirst, hExt, hSecond⟩ := compatible r hr
  have row := completeRow (three b) hr1 hr18 hb1 hb18 hbr
  refine ⟨α, σ, ρ, π, ε, hD, hE, hG, hσ0, hFirst, hExt, ?_⟩
  intro p
  rw [hσ1]
  change T M b (.inl (π p)) = _
  rw [row (π p)]
  exact decide_eq_decide.mpr (hSecond p)
