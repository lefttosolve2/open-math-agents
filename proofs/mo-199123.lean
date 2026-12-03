import OMAStatements.S_mo_199123

-- Problem: Edges of $K_n$ are colored, connected few-colored subgraph is needed
-- Upstream: formal-conjectures statements/mo-199123.lean:0 (declaration OMA.S_mo_199123.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open Asymptotics Filter Finset

private lemma card_avoid_disjoint {α : Type*} [DecidableEq α] :
    ∀ (F : Finset (Finset α)) (U : Finset α) (S : Finset (Finset α)),
      (∀ A ∈ F, A ⊆ U ∧ A.Nonempty ∧ A.card ≤ 2) →
      (F : Set (Finset α)).PairwiseDisjoint id →
      (∀ J ∈ S, J ⊆ U ∧ ∀ A ∈ F, ¬ A ⊆ J) →
      4 ^ F.card * S.card ≤ 3 ^ F.card * 2 ^ U.card := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro U S _ _ hS
    have hsub : S ⊆ U.powerset := fun J hJ => mem_powerset.mpr (hS J hJ).1
    simpa using Finset.card_le_card hsub
  | @insert A F' hAF' ih =>
    intro U S hprop hdisj hS
    have hA_prop : A ⊆ U ∧ A.Nonempty ∧ A.card ≤ 2 := hprop A (mem_insert_self A F')
    have hA_sub : A ⊆ U := hA_prop.1
    have hA_ne : A.Nonempty := hA_prop.2.1
    have hA_card_le : A.card ≤ 2 := hA_prop.2.2
    have hF'_prop : ∀ B ∈ F', B ⊆ U \ A ∧ B.Nonempty ∧ B.card ≤ 2 := by
      intro B hB
      have hB_prop := hprop B (mem_insert_of_mem hB)
      have hBA_disj : Disjoint B A := by
        have hne : B ≠ A := fun h => hAF' (h ▸ hB)
        exact hdisj (mem_insert_of_mem hB) (mem_insert_self A F') hne
      refine ⟨?_, hB_prop.2.1, hB_prop.2.2⟩
      intro x hx
      exact mem_sdiff.mpr ⟨hB_prop.1 hx, Finset.disjoint_left.mp hBA_disj hx⟩
    have hF'_disj : (F' : Set (Finset α)).PairwiseDisjoint id :=
      hdisj.subset (by intro x hx; exact mem_insert_of_mem hx)
    let S1 := A.powerset.erase A
    let S2 := S.image (fun J => J \ A)
    have hS2 : ∀ K ∈ S2, K ⊆ U \ A ∧ ∀ B ∈ F', ¬ B ⊆ K := by
      intro K hK
      obtain ⟨J, hJ, rfl⟩ := mem_image.mp hK
      refine ⟨sdiff_subset_sdiff (hS J hJ).1 Subset.rfl, ?_⟩
      intro B hB hBsub
      exact (hS J hJ).2 B (mem_insert_of_mem hB) (hBsub.trans sdiff_subset)
    have hIH := ih (U \ A) S2 hF'_prop hF'_disj hS2
    have hcard_le : S.card ≤ S1.card * S2.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun J => (J ∩ A, J \ A)) ?_ ?_
      · intro J hJ
        rw [Finset.mem_coe] at hJ ⊢
        refine mem_product.mpr ⟨?_, mem_image.mpr ⟨J, hJ, rfl⟩⟩
        simp only [S1, mem_erase, mem_powerset]
        refine ⟨?_, inter_subset_right⟩
        intro hEq
        have hsub : A ⊆ J := by
          intro x hx
          have hx' : x ∈ J ∩ A := hEq.symm ▸ hx
          exact (mem_inter.mp hx').1
        exact (hS J hJ).2 A (mem_insert_self A F') hsub
      · intro J1 _ J2 _ hEq
        simp only [Prod.mk.injEq] at hEq
        ext x
        by_cases hx : x ∈ A
        · have hxEq := congrArg (fun T => x ∈ T) hEq.1
          simpa [mem_inter, hx] using hxEq
        · have hxEq := congrArg (fun T => x ∈ T) hEq.2
          simpa [mem_sdiff, hx] using hxEq
    have hS1_card : S1.card = 2 ^ A.card - 1 := by
      simp [S1, Finset.card_erase_of_mem (mem_powerset.mpr Subset.rfl)]
    have h43 : 4 * (2 ^ A.card - 1) ≤ 3 * 2 ^ A.card := by
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr hA_ne
      interval_cases A.card <;> norm_num
    have hU_card : A.card + (U \ A).card = U.card := by
      have hAle : A.card ≤ U.card := Finset.card_le_card hA_sub
      rw [Finset.card_sdiff_of_subset hA_sub]
      omega
    rw [Finset.card_insert_of_notMem hAF', pow_succ', pow_succ']
    calc
      4 * 4 ^ F'.card * S.card
        ≤ 4 * 4 ^ F'.card * (S1.card * S2.card) :=
          Nat.mul_le_mul_left _ hcard_le
      _ = 4 * S1.card * (4 ^ F'.card * S2.card) := by ring
      _ ≤ 4 * S1.card * (3 ^ F'.card * 2 ^ (U \ A).card) :=
          Nat.mul_le_mul_left _ hIH
      _ = 3 ^ F'.card * (4 * (2 ^ A.card - 1)) * 2 ^ (U \ A).card := by
          rw [hS1_card]; ring
      _ ≤ 3 ^ F'.card * (3 * 2 ^ A.card) * 2 ^ (U \ A).card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h43)
      _ = 3 * 3 ^ F'.card * (2 ^ A.card * 2 ^ (U \ A).card) := by ring
      _ = 3 * 3 ^ F'.card * 2 ^ U.card := by rw [← pow_add, hU_card]

private lemma colourGraph_adj_iff {N k : ℕ} (c : Sym2 (Fin N) → Fin k)
    (I : Finset (Fin k)) (u v : Fin N) :
    (OMA.S_mo_199123.colourGraph c I).Adj u v ↔ u ≠ v ∧ c s(u, v) ∈ I := by
  simp [OMA.S_mo_199123.colourGraph, SimpleGraph.fromRel_adj, Sym2.eq_swap]

private lemma colourGraph_mono {N k : ℕ} (c : Sym2 (Fin N) → Fin k)
    {I J : Finset (Fin k)} (hIJ : I ⊆ J) :
    OMA.S_mo_199123.colourGraph c I ≤ OMA.S_mo_199123.colourGraph c J := by
  intro u v huv
  rw [colourGraph_adj_iff] at huv ⊢
  exact ⟨huv.1, hIJ huv.2⟩

private lemma exists_disjoint_pairs_large {m N : ℕ} (hN : 0 < N)
    (c : Sym2 (Fin N) → Fin (2 * m + 1))
    (hfail : ∀ I : Finset (Fin (2 * m + 1)), I.card = m →
      ¬ (OMA.S_mo_199123.colourGraph c I).Connected)
    (u : Fin N) (hu : u ≠ ⟨0, hN⟩) :
    ∃ F : Finset (Finset (Fin (2 * m + 1))),
      m / 2 ≤ F.card ∧
      (F : Set (Finset (Fin (2 * m + 1)))).PairwiseDisjoint id ∧
      (∀ A ∈ F, A.Nonempty ∧ A.card ≤ 2) ∧
      (∀ J : Finset (Fin (2 * m + 1)),
        ¬ (OMA.S_mo_199123.colourGraph c J).Reachable ⟨0, hN⟩ u →
        ∀ A ∈ F, ¬ A ⊆ J) := by
  let z : Fin N := ⟨0, hN⟩
  have : Nonempty (Fin N) := ⟨z⟩
  let pairCol : Fin N → Finset (Fin (2 * m + 1)) := fun v => {c s(z, v), c s(v, u)}
  let valid : Finset (Fin N) → Prop := fun W =>
    z ∉ W ∧ u ∉ W ∧
    (∀ v ∈ W, c s(z, u) ∉ pairCol v) ∧
    (∀ v1 ∈ W, ∀ v2 ∈ W, v1 ≠ v2 → Disjoint (pairCol v1) (pairCol v2))
  classical
  let validSets : Finset (Finset (Fin N)) := Finset.univ.filter valid
  have hne : validSets.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [valid]
  obtain ⟨W, hWmem, hWmax⟩ := Finset.exists_max_image validSets Finset.card hne
  have hW : valid W := (mem_filter.mp hWmem).2
  let S : Finset (Fin (2 * m + 1)) := insert (c s(z, u)) (W.biUnion pairCol)
  have hS_conn : (OMA.S_mo_199123.colourGraph c S).Connected := by
    have hreach : ∀ v : Fin N, (OMA.S_mo_199123.colourGraph c S).Reachable z v := by
      intro v
      by_cases hvz : v = z
      · rw [hvz]
      by_cases hvu : v = u
      · rw [hvu]
        have hadj : (OMA.S_mo_199123.colourGraph c S).Adj z u :=
          (colourGraph_adj_iff c S z u).mpr ⟨hu.symm, mem_insert_self _ _⟩
        exact hadj.reachable
      have hnotdisj : ¬ Disjoint (pairCol v) S := by
        intro hdisj
        have hvW : v ∉ W := by
          intro hvmem
          have hmem1 : c s(z, v) ∈ pairCol v := by simp [pairCol]
          have hmem2 : c s(z, v) ∈ S := mem_insert_of_mem (mem_biUnion.mpr ⟨v, hvmem, hmem1⟩)
          exact Finset.disjoint_left.mp hdisj hmem1 hmem2
        have hW'valid : valid (insert v W) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [Ne.symm hvz, hW.1]
          · simp [Ne.symm hvu, hW.2.1]
          · intro w hw
            rcases mem_insert.mp hw with rfl | hwW
            · intro hmem
              exact Finset.disjoint_left.mp hdisj hmem (mem_insert_self _ _)
            · exact hW.2.2.1 w hwW
          · intro w1 hw1 w2 hw2 hne12
            rcases mem_insert.mp hw1 with rfl | hw1W <;> rcases mem_insert.mp hw2 with rfl | hw2W
            · exact (hne12 rfl).elim
            · exact hdisj.mono_right (fun x hx => mem_insert_of_mem (mem_biUnion.mpr ⟨w2, hw2W, hx⟩))
            · exact (hdisj.mono_right (fun x hx => mem_insert_of_mem (mem_biUnion.mpr ⟨w1, hw1W, hx⟩))).symm
            · exact hW.2.2.2 w1 hw1W w2 hw2W hne12
        have hW'mem : insert v W ∈ validSets := mem_filter.mpr ⟨mem_univ _, hW'valid⟩
        have hle := hWmax (insert v W) hW'mem
        rw [Finset.card_insert_of_notMem hvW] at hle
        omega
      rw [Finset.not_disjoint_iff] at hnotdisj
      obtain ⟨x, hx1, hx2⟩ := hnotdisj
      simp only [pairCol, mem_insert, mem_singleton] at hx1
      rcases hx1 with rfl | rfl
      · exact ((colourGraph_adj_iff c S z v).mpr ⟨Ne.symm hvz, hx2⟩).reachable
      · have hadj1 : (OMA.S_mo_199123.colourGraph c S).Adj z u :=
          (colourGraph_adj_iff c S z u).mpr ⟨hu.symm, mem_insert_self _ _⟩
        have hadj2 : (OMA.S_mo_199123.colourGraph c S).Adj u v := by
          rw [colourGraph_adj_iff, Sym2.eq_swap]
          exact ⟨Ne.symm hvu, hx2⟩
        exact hadj1.reachable.trans hadj2.reachable
    exact ⟨fun v1 v2 => (hreach v1).symm.trans (hreach v2)⟩
  have hm_lt_S : m + 1 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hSle : S.card ≤ m := by omega
    have hmle : m ≤ Fintype.card (Fin (2 * m + 1)) := by simp; omega
    obtain ⟨I, hSI, hIcard⟩ := Finset.exists_superset_card_eq hSle hmle
    exact hfail I hIcard (hS_conn.mono (colourGraph_mono c hSI))
  have hS_card_le : S.card ≤ 2 * W.card + 1 := by
    have h1 : S.card ≤ (W.biUnion pairCol).card + 1 := Finset.card_insert_le _ _
    have h2 : (W.biUnion pairCol).card ≤ ∑ v ∈ W, (pairCol v).card := Finset.card_biUnion_le
    have h3 : ∑ v ∈ W, (pairCol v).card ≤ ∑ _v ∈ W, 2 := by
      refine Finset.sum_le_sum fun v _ => ?_
      exact (Finset.card_insert_le _ _).trans (by simp)
    simp only [Finset.sum_const, smul_eq_mul] at h3
    omega
  have hm_div_le : m / 2 ≤ W.card := by omega
  let F : Finset (Finset (Fin (2 * m + 1))) := W.image pairCol
  have hinj : Set.InjOn pairCol (W : Set (Fin N)) := by
    intro v1 hv1 v2 hv2 hEq
    by_contra hne12
    have hdisj := hW.2.2.2 v1 hv1 v2 hv2 hne12
    have hmem : c s(z, v1) ∈ pairCol v1 := by simp [pairCol]
    exact Finset.disjoint_left.mp hdisj hmem (hEq ▸ hmem)
  have hF_card : F.card = W.card := Finset.card_image_of_injOn hinj
  refine ⟨F, hF_card ▸ hm_div_le, ?_, ?_, ?_⟩
  · intro A1 hA1 A2 hA2 hne12
    obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hA1
    obtain ⟨v2, hv2, rfl⟩ := mem_image.mp hA2
    have hvne : v1 ≠ v2 := fun h => hne12 (h ▸ rfl)
    exact hW.2.2.2 v1 hv1 v2 hv2 hvne
  · intro A hA
    obtain ⟨v, _, rfl⟩ := mem_image.mp hA
    refine ⟨⟨c s(z, v), by simp [pairCol]⟩, ?_⟩
    exact (Finset.card_insert_le _ _).trans (by simp)
  · intro J hnotreach A hA hAJ
    obtain ⟨v, hvW, rfl⟩ := mem_image.mp hA
    have hvz : z ≠ v := fun h => hW.1 (h ▸ hvW)
    have hvu : v ≠ u := fun h => hW.2.1 (h ▸ hvW)
    have h1 : c s(z, v) ∈ J := hAJ (by simp [pairCol])
    have h2 : c s(v, u) ∈ J := hAJ (by simp [pairCol])
    have hadj1 : (OMA.S_mo_199123.colourGraph c J).Adj z v :=
      (colourGraph_adj_iff c J z v).mpr ⟨hvz, h1⟩
    have hadj2 : (OMA.S_mo_199123.colourGraph c J).Adj v u :=
      (colourGraph_adj_iff c J v u).mpr ⟨hvu, h2⟩
    exact hnotreach (hadj1.reachable.trans hadj2.reachable)

private lemma exponential_lower_bound {m N : ℕ} (hN : 0 < N)
    (c : Sym2 (Fin N) → Fin (2 * m + 1))
    (hfail : ∀ I : Finset (Fin (2 * m + 1)), I.card = m →
      ¬ (OMA.S_mo_199123.colourGraph c I).Connected) :
    4 ^ (m / 2) ≤ (2 * m + 2) * N * 3 ^ (m / 2) := by
  classical
  let z : Fin N := ⟨0, hN⟩
  have : Nonempty (Fin N) := ⟨z⟩
  let bad : Fin N → Finset (Finset (Fin (2 * m + 1))) := fun u =>
    (Finset.univ.powersetCard m).filter (fun I => ¬ (OMA.S_mo_199123.colourGraph c I).Reachable z u)
  have hbad_bound : ∀ u ∈ Finset.univ.erase z,
      4 ^ (m / 2) * (bad u).card ≤ 3 ^ (m / 2) * 2 ^ (2 * m + 1) := by
    intro u hu
    have huz : u ≠ z := (mem_erase.mp hu).1
    obtain ⟨F, hFcard, hFdisj, hFprop, hFavoid⟩ := exists_disjoint_pairs_large hN c hfail u huz
    have hle2 : 4 ^ F.card * (bad u).card ≤ 3 ^ F.card * 2 ^ (2 * m + 1) := by
      have havoid := card_avoid_disjoint F (Finset.univ : Finset (Fin (2 * m + 1))) (bad u)
        (fun A hA => ⟨subset_univ A, (hFprop A hA).1, (hFprop A hA).2⟩) hFdisj
        (fun I hI => ⟨subset_univ I, hFavoid I (mem_filter.mp hI).2⟩)
      have hcard_univ : (Finset.univ : Finset (Fin (2 * m + 1))).card = 2 * m + 1 := by simp
      rwa [hcard_univ] at havoid
    set d := F.card - m / 2
    have hFd : F.card = m / 2 + d := (Nat.add_sub_of_le hFcard).symm
    rw [hFd, pow_add, pow_add] at hle2
    have h34 : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) d
    have hle3 : 4 ^ d * (4 ^ (m / 2) * (bad u).card) ≤
        4 ^ d * (3 ^ (m / 2) * 2 ^ (2 * m + 1)) := by
      calc
        4 ^ d * (4 ^ (m / 2) * (bad u).card)
          = 4 ^ (m / 2) * 4 ^ d * (bad u).card := by ring
        _ ≤ 3 ^ (m / 2) * 3 ^ d * 2 ^ (2 * m + 1) := hle2
        _ = 3 ^ d * (3 ^ (m / 2) * 2 ^ (2 * m + 1)) := by ring
        _ ≤ 4 ^ d * (3 ^ (m / 2) * 2 ^ (2 * m + 1)) := Nat.mul_le_mul_right _ h34
    exact Nat.le_of_mul_le_mul_left hle3 (by positivity)
  have hcover : (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard m ⊆
      (Finset.univ.erase z).biUnion bad := by
    intro I hI
    have hIcard : I.card = m := (mem_powersetCard.mp hI).2
    have hnotconn : ¬ (OMA.S_mo_199123.colourGraph c I).Connected := hfail I hIcard
    have hex : ∃ u : Fin N, ¬ (OMA.S_mo_199123.colourGraph c I).Reachable z u := by
      by_contra hall
      push Not at hall
      exact hnotconn ⟨fun v1 v2 => (hall v1).symm.trans (hall v2)⟩
    obtain ⟨u, hu⟩ := hex
    have huz : u ≠ z := fun h => hu (by subst h; exact SimpleGraph.Reachable.refl z)
    exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨huz, mem_univ u⟩, mem_filter.mpr ⟨hI, hu⟩⟩
  have hchoose_le : Nat.choose (2 * m + 1) m ≤ ∑ u ∈ Finset.univ.erase z, (bad u).card := by
    have h1 := Finset.card_le_card hcover
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans Finset.card_biUnion_le
  have hsum_bound : 4 ^ (m / 2) * Nat.choose (2 * m + 1) m ≤
      N * (3 ^ (m / 2) * 2 ^ (2 * m + 1)) := by
    calc
      4 ^ (m / 2) * Nat.choose (2 * m + 1) m
        ≤ 4 ^ (m / 2) * ∑ u ∈ Finset.univ.erase z, (bad u).card :=
          Nat.mul_le_mul_left _ hchoose_le
      _ = ∑ u ∈ Finset.univ.erase z, 4 ^ (m / 2) * (bad u).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _u ∈ Finset.univ.erase z, (3 ^ (m / 2) * 2 ^ (2 * m + 1)) :=
          Finset.sum_le_sum hbad_bound
      _ = (Finset.univ.erase z).card * (3 ^ (m / 2) * 2 ^ (2 * m + 1)) := by
          simp
      _ ≤ N * (3 ^ (m / 2) * 2 ^ (2 * m + 1)) := by
          apply Nat.mul_le_mul_right
          rw [Finset.card_erase_of_mem (mem_univ z), Finset.card_univ, Fintype.card_fin]
          omega
  have hbinom : 2 ^ (2 * m + 1) ≤ (2 * m + 2) * Nat.choose (2 * m + 1) m := by
    have hsum : ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k = 2 ^ (2 * m + 1) :=
      Nat.sum_range_choose (2 * m + 1)
    rw [← hsum]
    calc
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k
        ≤ ∑ _k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) m := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hmid : (2 * m + 1) / 2 = m := by omega
          simpa [hmid] using Nat.choose_le_middle k (2 * m + 1)
      _ = (2 * m + 2) * Nat.choose (2 * m + 1) m := by simp
  have hfinal : 4 ^ (m / 2) * 2 ^ (2 * m + 1) ≤
      ((2 * m + 2) * N * 3 ^ (m / 2)) * 2 ^ (2 * m + 1) := by
    calc
      4 ^ (m / 2) * 2 ^ (2 * m + 1)
        ≤ 4 ^ (m / 2) * ((2 * m + 2) * Nat.choose (2 * m + 1) m) :=
          Nat.mul_le_mul_left _ hbinom
      _ = (2 * m + 2) * (4 ^ (m / 2) * Nat.choose (2 * m + 1) m) := by ring
      _ ≤ (2 * m + 2) * (N * (3 ^ (m / 2) * 2 ^ (2 * m + 1))) :=
          Nat.mul_le_mul_left _ hsum_bound
      _ = ((2 * m + 2) * N * 3 ^ (m / 2)) * 2 ^ (2 * m + 1) := by ring
  exact Nat.le_of_mul_le_mul_right hfinal (by positivity)

private lemma eventually_lt_exp (n : ℕ → ℕ) (hn : ∀ m, 0 < n m)
    (ho : (fun m : ℕ => Real.log (n m)) =o[atTop] (fun m : ℕ => (m : ℝ))) :
    ∀ᶠ m in atTop, (2 * m + 2) * n m * 3 ^ (m / 2) < 4 ^ (m / 2) := by
  let c0 : ℝ := Real.log (4 / 3) / 6
  have hc0 : 0 < c0 := by
    have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    dsimp only [c0]
    linarith
  have h1 : ∀ᶠ m in atTop, ‖Real.log (n m)‖ ≤ c0 * ‖(m : ℝ)‖ := ho.bound hc0
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp h1
  obtain ⟨M2, hM2⟩ := exists_nat_gt (16 / (c0 * c0))
  refine eventually_atTop.mpr ⟨max (max M1 M2) 4, fun m hm => ?_⟩
  have hm1 : M1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : M2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  have hlog_n : Real.log (n m) ≤ c0 * m := by
    have hb := hM1 m hm1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at hb
    exact (le_abs_self _).trans hb
  have hlog_lin : Real.log (2 * (m : ℝ) + 2) ≤ c0 * m := by
    have hypos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (2 * (m : ℝ) + 2) := Real.sqrt_pos.mpr hypos
    have hlog_sq : Real.log (2 * (m : ℝ) + 2) = 2 * Real.log (Real.sqrt (2 * (m : ℝ) + 2)) := by
      have hpow := Real.log_pow (Real.sqrt (2 * (m : ℝ) + 2)) 2
      rw [Real.sq_sqrt (le_of_lt hypos)] at hpow
      simpa using hpow
    have hle1 : Real.log (Real.sqrt (2 * (m : ℝ) + 2)) ≤ Real.sqrt (2 * (m : ℝ) + 2) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have hle2 : 2 * Real.sqrt (2 * (m : ℝ) + 2) ≤ c0 * m := by
      have hm_gt : 16 / (c0 * c0) < (m : ℝ) := lt_of_lt_of_le hM2 (Nat.cast_le.mpr hm2)
      have hc0sq : 0 < c0 * c0 := mul_pos hc0 hc0
      have h16 : 16 < (m : ℝ) * (c0 * c0) := (div_lt_iff₀ hc0sq).mp hm_gt
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hcm_nn : 0 ≤ c0 * (m : ℝ) := mul_nonneg hc0.le (Nat.cast_nonneg (α := ℝ) m)
      have hsq : (2 * Real.sqrt (2 * (m : ℝ) + 2)) ^ 2 ≤ (c0 * m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hypos)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (2 * (m : ℝ) + 2), hcm_nn]
    linarith
  have hdiv_cast : ((m : ℝ) - 1) ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * (m / 2) + 1 := by omega
    have hr : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hlog43 : Real.log (4 : ℝ) = Real.log (4 / 3) + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlt_log :
      Real.log ((2 * (m : ℝ) + 2) * (n m : ℝ) * (3 : ℝ) ^ (m / 2)) <
        Real.log ((4 : ℝ) ^ (m / 2)) := by
    have hnm_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (hn m)
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (m / 2) := by positivity
    rw [Real.log_mul (mul_pos h2m_pos hnm_pos).ne' h3_pos.ne',
        Real.log_mul h2m_pos.ne' hnm_pos.ne',
        Real.log_pow, Real.log_pow, hlog43]
    have hm4r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have h6c0 : Real.log (4 / 3) = 6 * c0 := by dsimp only [c0]; ring
    rw [h6c0]
    nlinarith
  have hlt_real : (2 * (m : ℝ) + 2) * (n m : ℝ) * (3 : ℝ) ^ (m / 2) < (4 : ℝ) ^ (m / 2) := by
    have hnm_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (hn m)
    have hposL : (0 : ℝ) < (2 * (m : ℝ) + 2) * (n m : ℝ) * (3 : ℝ) ^ (m / 2) := by positivity
    have hposR : (0 : ℝ) < (4 : ℝ) ^ (m / 2) := by positivity
    exact (Real.log_lt_log_iff hposL hposR).mp hlt_log
  exact_mod_cast hlt_real

theorem OMA.solution : type_of% @OMA.S_mo_199123.main := by
  intro n hn ho
  filter_upwards [eventually_lt_exp n hn ho] with m hm c
  by_contra hfail
  push Not at hfail
  have hle := exponential_lower_bound (hn m) c hfail
  omega
