import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1

/-!
Structural reduction for the lone-edge branch at H(n) >= 14.
Any counterexample G avoids triangle-avoiding two-edge-colorings, so it contains
a critical Folkman core C <= G whose active vertices have core degree at least 8
and whose edges are disjoint from all lone edges of G.
Moreover, every proper q-coloring (q >= 2) satisfies the chromatic lone-edge bound
2*(q-1)*n <= q*(q-1)*(H(n)-1) + sum_v d_L(v), and every non-isolated vertex
satisfies a sharpened weighted-degree boundary inequality.
When the lone edges form a matching (all d_L(v) <= 1), combining the chromatic
lone-edge bound with the triangle-free matching bound 2*H(n) <= n + 1 rules out
three-colorability and yields 2*n <= H(n)^2.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

private lemma lone_symm {n : ℕ} (G : SimpleGraph (Fin n)) :
    Std.Symm (fun v w : Fin n => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) := by
  constructor
  intro v w h
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hz1, hz2⟩
  exact h.2 ⟨z, hz2, hz1⟩

private lemma count_partition {n : ℕ} (r : Fin n → Fin n → Prop)
    (A : Finset (Fin n)) (v : Fin n) :
    (A.filter (r v)).card + (Aᶜ.filter (r v)).card = (univ.filter (r v)).card := by
  have hd : Disjoint (A.filter (r v)) (Aᶜ.filter (r v)) :=
    Finset.disjoint_left.mpr fun x hx hy =>
      (mem_compl.mp (mem_filter.mp hy).1) (mem_filter.mp hx).1
  rw [← card_union_of_disjoint hd, ← filter_union, union_compl]

private lemma sum_swap {n : ℕ} (r : Fin n → Fin n → Prop) (hs : Std.Symm r)
    (A B : Finset (Fin n)) :
    (∑ v ∈ A, (B.filter (r v)).card) = ∑ v ∈ B, (A.filter (r v)).card := by
  classical
  change (∑ v ∈ A, (B.bipartiteAbove r v).card) = ∑ v ∈ B, (A.filter (r v)).card
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  apply sum_congr rfl
  intro b _
  congr 1
  ext a
  simp only [mem_bipartiteBelow, mem_filter]
  exact and_congr_right fun _ => ⟨hs.symm a b, hs.symm b a⟩

private lemma insert_free_of_weighted_lt_two {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.CliqueFree 4)
    {A : Finset (Fin n)} (hA : ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ A) {v : Fin n}
    (hw : (A.filter (G.Adj v)).card +
      (A.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card < 2) :
    ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ insert v A := by
  have hf := (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hc A).mp hA
  have one : (A.filter (G.Adj v)).card ≤ 1 := by omega
  have noPair {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A)
      (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y) : False :=
    hxy.ne (card_le_one_iff.mp one (mem_filter.mpr ⟨hx, hvx⟩) (mem_filter.mpr ⟨hy, hvy⟩))
  have common {x : Fin n} (hx : x ∈ A) (hvx : G.Adj v x) :
      ∃ z, G.Adj z v ∧ G.Adj z x := by
    by_contra h
    have h1 : 0 < (A.filter (G.Adj v)).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
    have h2 : 0 < (A.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx, h⟩⟩
    omega
  apply (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hc (insert v A)).mpr
  constructor
  · intro a ha b hb c hc' ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | ha'
    · exact noPair ((mem_insert.mp hb).resolve_left hab.ne.symm)
        ((mem_insert.mp hc').resolve_left hac.ne.symm) hab hac hbc
    rcases mem_insert.mp hb with rfl | hb'
    · exact noPair ha' ((mem_insert.mp hc').resolve_left hbc.ne.symm) hab.symm hbc hac
    rcases mem_insert.mp hc' with rfl | hc''
    · exact noPair ha' hb' hac.symm hbc.symm hab
    · exact hf.1 a ha' b hb' c hc'' ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha'
    · exact common ((mem_insert.mp hb).resolve_left hab.ne.symm) hab
    rcases mem_insert.mp hb with rfl | hb'
    · obtain ⟨z, hzv, hza⟩ := common ha' hab.symm
      exact ⟨z, hza, hzv⟩
    · exact hf.2 a ha' b hb' hab

private lemma sharpened_boundary {n D : ℕ} (G : SimpleGraph (Fin n)) (hc : G.CliqueFree 4)
    (hD : ∀ x, (univ.filter (G.Adj x)).card +
      (univ.filter (fun w => G.Adj x w ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z w)).card ≤ D)
    (v : Fin n) (hv_pos : 0 < (univ.filter (G.Adj v)).card)
    (A : Finset (Fin n)) (hNA : univ.filter (G.Adj v) ⊆ A)
    (hA : ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ A)
    (hmax : ∀ x ∉ A, ¬ ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ insert x A) :
    2 * n + ((univ.filter (G.Adj v)).card +
      (univ.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card) +
      (∑ x ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj x)).card) ≤
      (D + 2) * A.card + 2 := by
  let L : Fin n → Fin n → Prop := fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y
  have hv_not_mem : v ∉ A := by
    intro hvA
    obtain ⟨u, hu⟩ := card_pos.mp hv_pos
    have hvu : G.Adj v u := (mem_filter.mp hu).2
    have huA : u ∈ A := hNA hu
    have hf := (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hc A).mp hA
    obtain ⟨z, hzv, hzu⟩ := hf.2 v hvA u huA hvu
    have hzA : z ∈ A := hNA (mem_filter.mpr ⟨mem_univ z, hzv.symm⟩)
    exact hf.1 v hvA u huA z hzA ⟨hvu, hzv.symm, hzu.symm⟩
  have hv_compl : v ∈ Aᶜ := mem_compl.mpr hv_not_mem
  have hAv_adj : A.filter (G.Adj v) = univ.filter (G.Adj v) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hx
    exact hNA (mem_filter.mpr ⟨mem_univ x, hx⟩)
  have hAv_lone : A.filter (L v) = univ.filter (L v) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hx
    exact hNA (mem_filter.mpr ⟨mem_univ x, hx.1⟩)
  have lower_rest : 2 * (Aᶜ.erase v).card ≤
      ∑ x ∈ Aᶜ.erase v, ((A.filter (G.Adj x)).card + (A.filter (L x)).card) := by
    calc
      2 * (Aᶜ.erase v).card = ∑ _ ∈ Aᶜ.erase v, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        by_contra! h
        exact hmax x (mem_compl.mp (mem_of_mem_erase hx)) (insert_free_of_weighted_lt_two hc hA h)
  have hsplit := add_sum_erase Aᶜ (fun x => (A.filter (G.Adj x)).card + (A.filter (L x)).card) hv_compl
  have hv_term : (A.filter (G.Adj v)).card + (A.filter (L v)).card =
      (univ.filter (G.Adj v)).card + (univ.filter (L v)).card := by
    rw [hAv_adj, hAv_lone]
  have hcard_erase : (Aᶜ.erase v).card + 1 = Aᶜ.card := by
    rw [card_erase_of_mem hv_compl]
    have hpos : 0 < Aᶜ.card := card_pos.mpr ⟨v, hv_compl⟩
    omega
  have lower : 2 * Aᶜ.card + ((univ.filter (G.Adj v)).card + (univ.filter (L v)).card) ≤
      (∑ x ∈ Aᶜ, ((A.filter (G.Adj x)).card + (A.filter (L x)).card)) + 2 := by
    omega
  have hLswap : (∑ x ∈ Aᶜ, (A.filter (L x)).card) = ∑ x ∈ A, (Aᶜ.filter (L x)).card := by
    convert sum_swap L (lone_symm G) Aᶜ A
  rw [sum_add_distrib, sum_swap G.Adj G.symm Aᶜ A, hLswap] at lower
  have upper : (∑ x ∈ A, (A.filter (G.Adj x)).card) +
      (∑ x ∈ A, (Aᶜ.filter (G.Adj x)).card) + (∑ x ∈ A, (Aᶜ.filter (L x)).card) ≤ D * A.card := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ A, D := by
        apply sum_le_sum
        intro x _
        rw [count_partition G.Adj A x]
        have hmono : (Aᶜ.filter (L x)).card ≤ (univ.filter (L x)).card :=
          card_le_card (filter_subset_filter _ (subset_univ Aᶜ))
        exact (Nat.add_le_add_left hmono _).trans (hD x)
      _ = _ := by simp [Nat.mul_comm]
  have hin : (∑ x ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj x)).card) ≤
      ∑ x ∈ A, (A.filter (G.Adj x)).card := by
    calc
      _ ≤ ∑ x ∈ univ.filter (G.Adj v), (A.filter (G.Adj x)).card :=
        sum_le_sum fun x _ => card_le_card (filter_subset_filter _ hNA)
      _ ≤ _ := sum_le_sum_of_subset hNA
  have cards : Aᶜ.card + A.card = n := by
    rw [card_compl, Fintype.card_fin]
    have h := card_le_univ A
    rw [Fintype.card_fin] at h
    omega
  dsimp only [L] at lower upper
  rw [add_mul]
  omega

private lemma chromatic_lone_bound {n q : ℕ} (G : SimpleGraph (Fin n)) (hc : G.CliqueFree 4)
    (hfree : ∀ U : Finset (Fin n),
      (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ Erdos151.H n - 1)
    (hq : 2 ≤ q) (f : Fin n → Fin q) (hf : ∀ u v, G.Adj u v → f u ≠ f v) :
    2 * (q - 1) * n ≤ q * (q - 1) * (Erdos151.H n - 1) +
      ∑ v : Fin n, (univ.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card := by
  let L : Fin n → Fin n → Prop := fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y
  let C : Fin q → Finset (Fin n) := fun i => univ.filter (fun v => f v = i)
  have hpair (i j : Fin q) (hij : i ≠ j) :
      (C i).card + (C j).card ≤ (Erdos151.H n - 1) + ∑ u ∈ C i, ((C j).filter (L u)).card := by
    let B := (C i).filter (fun u => ∃ w ∈ C j, L u w)
    let S := (C i \ B) ∪ C j
    have hS_free : ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S := by
      apply (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hc S).mpr
      have hmem_col {x : Fin n} (hx : x ∈ S) : f x = i ∨ f x = j := by
        rcases mem_union.mp hx with h1 | h2
        · exact Or.inl (mem_filter.mp (mem_sdiff.mp h1).1).2
        · exact Or.inr (mem_filter.mp h2).2
      constructor
      · intro a ha b hb c hc' ⟨hab, hac, hbc⟩
        rcases hmem_col ha with hai | haj <;>
        rcases hmem_col hb with hbi | hbj <;>
        rcases hmem_col hc' with hci | hcj
        · exact hf a b hab (hai.trans hbi.symm)
        · exact hf a b hab (hai.trans hbi.symm)
        · exact hf a c hac (hai.trans hci.symm)
        · exact hf b c hbc (hbj.trans hcj.symm)
        · exact hf b c hbc (hbi.trans hci.symm)
        · exact hf a c hac (haj.trans hcj.symm)
        · exact hf a b hab (haj.trans hbj.symm)
        · exact hf a b hab (haj.trans hbj.symm)
      · intro a ha b hb hab
        by_contra hno
        have hLab : L a b := ⟨hab, hno⟩
        rcases hmem_col ha with hai | haj
        · have hbj : f b = j := (hmem_col hb).resolve_left (fun hbi => hf a b hab (hai.trans hbi.symm))
          have ha_not_Cj : a ∉ C j := fun h => hij (hai.symm.trans (mem_filter.mp h).2)
          have ha_sdiff : a ∈ C i \ B := (mem_union.mp ha).resolve_right ha_not_Cj
          have ha_B : a ∈ B := mem_filter.mpr ⟨(mem_sdiff.mp ha_sdiff).1, b, mem_filter.mpr ⟨mem_univ b, hbj⟩, hLab⟩
          exact (mem_sdiff.mp ha_sdiff).2 ha_B
        · have hbi : f b = i := (hmem_col hb).resolve_right (fun hbj => hf a b hab (haj.trans hbj.symm))
          have hb_not_Cj : b ∉ C j := fun h => hij (hbi.symm.trans (mem_filter.mp h).2)
          have hb_sdiff : b ∈ C i \ B := (mem_union.mp hb).resolve_right hb_not_Cj
          have hb_B : b ∈ B := mem_filter.mpr ⟨(mem_sdiff.mp hb_sdiff).1, a, mem_filter.mpr ⟨mem_univ a, haj⟩, (lone_symm G).symm a b hLab⟩
          exact (mem_sdiff.mp hb_sdiff).2 hb_B
    have hScard : S.card ≤ Erdos151.H n - 1 := hfree S hS_free
    have hdisj : Disjoint (C i \ B) (C j) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      have h1 : f x = i := (mem_filter.mp (mem_sdiff.mp hx1).1).2
      have h2 : f x = j := (mem_filter.mp hx2).2
      exact hij (h1.symm.trans h2)
    have hBsub : B ⊆ C i := filter_subset _ _
    have hS_eq : S.card + B.card = (C i).card + (C j).card := by
      rw [card_union_of_disjoint hdisj, card_sdiff, inter_eq_left.mpr hBsub]
      have hle : B.card ≤ (C i).card := card_le_card hBsub
      omega
    have hB_le : B.card ≤ ∑ u ∈ C i, ((C j).filter (L u)).card := by
      calc
        B.card = ∑ _ ∈ B, 1 := by simp
        _ ≤ ∑ u ∈ B, ((C j).filter (L u)).card := by
          apply sum_le_sum
          intro u hu
          obtain ⟨w, hw, hLuw⟩ := (mem_filter.mp hu).2
          exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hLuw⟩⟩
        _ ≤ ∑ u ∈ C i, ((C j).filter (L u)).card := sum_le_sum_of_subset hBsub
    omega
  have hsum_C : (∑ i : Fin q, (C i).card) = n := by
    have hpart : (univ : Finset (Fin q)).biUnion C = univ := by
      ext v
      simp [C]
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin q))) C := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
        hij ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
    rw [← card_biUnion hdisj, hpart, card_univ, Fintype.card_fin]
  have hsum_all :
      (∑ i : Fin q, ∑ j ∈ univ.erase i, ((C i).card + (C j).card)) ≤
      ∑ i : Fin q, ∑ j ∈ univ.erase i, ((Erdos151.H n - 1) + ∑ u ∈ C i, ((C j).filter (L u)).card) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j hj
    exact hpair i j (ne_of_mem_erase hj).symm
  have hlhs1 : (∑ i : Fin q, ∑ _j ∈ univ.erase i, (C i).card) = (q - 1) * n := by
    calc
      (∑ i : Fin q, ∑ _j ∈ univ.erase i, (C i).card)
        = ∑ i : Fin q, (q - 1) * (C i).card := by
          apply sum_congr rfl
          intro i _
          simp [card_erase_of_mem (mem_univ i), Fintype.card_fin]
      _ = (q - 1) * ∑ i : Fin q, (C i).card := by rw [← mul_sum]
      _ = (q - 1) * n := by rw [hsum_C]
  have hlhs2 : (∑ i : Fin q, ∑ j ∈ univ.erase i, (C j).card) = (q - 1) * n := by
    have hinner : ∀ i : Fin q, (∑ j ∈ univ.erase i, (C j).card) + (C i).card = n := by
      intro i
      rw [sum_erase_add univ (fun j => (C j).card) (mem_univ i), hsum_C]
    have htot : (∑ i : Fin q, ∑ j ∈ univ.erase i, (C j).card) + (∑ i : Fin q, (C i).card) = q * n := by
      rw [← sum_add_distrib]
      calc
        (∑ i : Fin q, ((∑ j ∈ univ.erase i, (C j).card) + (C i).card))
          = ∑ _i : Fin q, n := sum_congr rfl fun i _ => hinner i
        _ = q * n := by simp [Fintype.card_fin]
    rw [hsum_C] at htot
    have hq1 : 1 ≤ q := by omega
    have hmul : (q - 1) * n + n = q * n := by
      calc
        (q - 1) * n + n = (q - 1 + 1) * n := by rw [add_mul, one_mul]
        _ = q * n := by rw [Nat.sub_add_cancel hq1]
    omega
  have hlhs : (∑ i : Fin q, ∑ j ∈ univ.erase i, ((C i).card + (C j).card)) = 2 * (q - 1) * n := by
    simp only [sum_add_distrib]
    rw [hlhs1, hlhs2, ← two_mul, Nat.mul_assoc]
  have hrhs1 : (∑ i : Fin q, ∑ _j ∈ univ.erase i, (Erdos151.H n - 1)) = q * (q - 1) * (Erdos151.H n - 1) := by
    simp [card_erase_of_mem (mem_univ _), Fintype.card_fin, Nat.mul_assoc]
  have hrhs2 : (∑ i : Fin q, ∑ j ∈ univ.erase i, ∑ u ∈ C i, ((C j).filter (L u)).card) ≤
      ∑ v : Fin n, (univ.filter (L v)).card := by
    have hstep1 : ∀ i : Fin q,
        (∑ j ∈ univ.erase i, ∑ u ∈ C i, ((C j).filter (L u)).card) ≤
        ∑ u ∈ C i, (univ.filter (L u)).card := by
      intro i
      rw [sum_comm]
      apply sum_le_sum
      intro u _
      have hdisj : Set.PairwiseDisjoint (↑(univ.erase i)) (fun j => (C j).filter (L u)) := by
        intro j1 _ j2 _ hne
        exact Finset.disjoint_left.mpr fun w hw1 hw2 =>
          hne ((mem_filter.mp (mem_filter.mp hw1).1).2.symm.trans (mem_filter.mp (mem_filter.mp hw2).1).2)
      rw [← card_biUnion hdisj]
      apply card_le_card
      intro w hw
      obtain ⟨j, _, hwj⟩ := mem_biUnion.mp hw
      exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hwj).2⟩
    calc
      (∑ i : Fin q, ∑ j ∈ univ.erase i, ∑ u ∈ C i, ((C j).filter (L u)).card)
        ≤ ∑ i : Fin q, ∑ u ∈ C i, (univ.filter (L u)).card := sum_le_sum fun i _ => hstep1 i
      _ = ∑ v : Fin n, (univ.filter (L v)).card := by
        have hpart : (univ : Finset (Fin q)).biUnion C = univ := by
          ext v; simp [C]
        have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin q))) C := by
          intro i _ j _ hij
          exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
            hij ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
        rw [← sum_biUnion hdisj, hpart]
  rw [hlhs] at hsum_all
  simp only [sum_add_distrib] at hsum_all
  rw [hrhs1] at hsum_all
  exact hsum_all.trans (Nat.add_le_add_left hrhs2 _)

private lemma two_mul_H_le_succ (n : ℕ) : 2 * Erdos151.H n ≤ n + 1 := by
  let M : SimpleGraph (Fin n) := {
    Adj := fun x y => x.val / 2 = y.val / 2 ∧ x ≠ y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩
  }
  have hM : M.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp ht
    have h1 : a.val / 2 = b.val / 2 := hab.1
    have h2 : a.val / 2 = c.val / 2 := hac.1
    have hne1 : a.val ≠ b.val := fun h => hab.2 (Fin.ext h)
    have hne2 : a.val ≠ c.val := fun h => hac.2 (Fin.ext h)
    have hne3 : b.val ≠ c.val := fun h => hbc.2 (Fin.ext h)
    omega
  obtain ⟨I, hI⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_H_attained M hM
  have hinj : Set.InjOn (fun x : Fin n => x.val / 2) (↑I : Set (Fin n)) := by
    intro x hx y hy hxy
    by_contra hne
    exact hI.isIndepSet hx hy hne ⟨hxy, hne⟩
  have hsub : I.image (fun x : Fin n => x.val / 2) ⊆ Finset.range ((n + 1) / 2) := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := mem_image.mp hk
    rw [mem_range]
    have hx := x.isLt
    omega
  have hle : I.card ≤ (n + 1) / 2 := by
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (by rw [card_range])
  rw [hI.card_eq] at hle
  omega

private lemma core_disjoint_lone {n : ℕ} {G C : SimpleGraph (Fin n)} (hCG : C ≤ G)
    (hCtri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) (v : Fin n) :
    C.degree v + (univ.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card ≤
      (univ.filter (G.Adj v)).card := by
  let L : Fin n → Fin n → Prop := fun x y => G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y
  have hdisj : Disjoint (C.neighborFinset v) (univ.filter (L v)) := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have hCw : C.Adj v w := (C.mem_neighborFinset v w).mp hw1
    obtain ⟨z, hzv, hzw⟩ := hCtri v w hCw
    exact (mem_filter.mp hw2).2.2 ⟨z, hCG hzv, hCG hzw⟩
  have hsub : C.neighborFinset v ∪ univ.filter (L v) ⊆ univ.filter (G.Adj v) := by
    intro w hw
    rcases mem_union.mp hw with h1 | h2
    · exact mem_filter.mpr ⟨mem_univ w, hCG ((C.mem_neighborFinset v w).mp h1)⟩
    · exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp h2).2.1⟩
  rw [← C.card_neighborFinset_eq_degree, ← card_union_of_disjoint hdisj]
  exact card_le_card hsub

/-- Lone edges form a matching: G is not 3-colorable, satisfies 2*n <= H(n)^2,
and contains a critical Folkman core C disjoint from all lone edges. -/
def H1 : Prop :=
  let L {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y
  let Good {n : ℕ} (Q : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  ∀ n, 14 ≤ Erdos151.H n → 2 * n ≤ Erdos151.H n * Erdos151.H n →
    ∀ G C : SimpleGraph (Fin n), G.CliqueFree 4 → C ≤ G →
      (∀ U : Finset (Fin n),
        (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ Erdos151.H n - 1) →
      (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
      (∃ a b, L G a b) →
      (∀ v, (univ.filter (L G v)).card ≤ 1) →
      (¬ ∃ f : Fin n → Fin 3, ∀ u v, G.Adj u v → f u ≠ f v) →
      (∀ q, 2 ≤ q → ∀ f : Fin n → Fin q, (∀ u v, G.Adj u v → f u ≠ f v) →
        2 * (q - 1) * n ≤ q * (q - 1) * (Erdos151.H n - 1) +
          ∑ v : Fin n, (univ.filter (L G v)).card) →
      (∃ u v, C.Adj u v) →
      C.edgeFinset.card ≤ (C.cliqueFinset 3).card →
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) →
      (∀ v, C.degree v + (univ.filter (L G v)).card ≤ (univ.filter (G.Adj v)).card) →
      (¬ ∃ c, Good C c) →
      (∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c) → False

/-- Some vertex has at least two incident lone edges, with a critical Folkman core C,
the chromatic lone-edge inequality, and the sharpened weighted-degree boundary bound. -/
def H2 : Prop :=
  let L {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y
  let Good {n : ℕ} (Q : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  ∀ n, 14 ≤ Erdos151.H n → ∀ G C : SimpleGraph (Fin n), G.CliqueFree 4 → C ≤ G →
    (∀ U : Finset (Fin n),
      (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ Erdos151.H n - 1) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ v, 2 ≤ (univ.filter (L G v)).card) →
    (∀ q, 2 ≤ q → ∀ f : Fin n → Fin q, (∀ u v, G.Adj u v → f u ≠ f v) →
      2 * (q - 1) * n ≤ q * (q - 1) * (Erdos151.H n - 1) +
        ∑ v : Fin n, (univ.filter (L G v)).card) →
    (∀ v, 0 < (univ.filter (G.Adj v)).card →
      2 * n + ((univ.filter (G.Adj v)).card + (univ.filter (L G v)).card) +
        (∑ x ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj x)).card) ≤
        (univ.sup (fun x => (univ.filter (G.Adj x)).card + (univ.filter (L G x)).card) + 2) *
          (Erdos151.H n - 1) + 2) →
    (∃ u v, C.Adj u v) →
    C.edgeFinset.card ≤ (C.cliqueFinset 3).card →
    (∀ v, 0 < C.degree v → 8 ≤ C.degree v) →
    (∀ v, C.degree v + (univ.filter (L G v)).card ≤ (univ.filter (G.Adj v)).card) →
    (¬ ∃ c, Good C c) →
    (∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c) → False

theorem main : H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1.H2 := by
  classical
  intro hmatch hbranch n hn G hG hd _hcommon hL _hbound
  by_contra! hfail
  have hfree : ∀ U : Finset (Fin n),
      (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ Erdos151.H n - 1 := by
    intro U hU
    have hlt : U.card < Erdos151.H n := by
      by_contra! hh
      exact hfail.not_ge
        (Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G U hh hU)
    omega
  have hcol : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false) := by
    rintro ⟨c, hc⟩
    exact hfail.not_ge
      (Erdos151.Pack_FullNeighborhood_Threshold13Support_bound_of_good_coloring G c hc)
  obtain ⟨C, hCG, hCedge, hCtri, _hCtwo, hCdens, hCdeg, hCbad, hCdel⟩ :=
    Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles
      Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 G hG hcol
  have hCdisj : ∀ v, C.degree v +
      (univ.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card ≤
      (univ.filter (G.Adj v)).card :=
    core_disjoint_lone hCG hCtri
  have hchrom : ∀ q, 2 ≤ q → ∀ f : Fin n → Fin q, (∀ u v, G.Adj u v → f u ≠ f v) →
      2 * (q - 1) * n ≤ q * (q - 1) * (Erdos151.H n - 1) +
        ∑ v : Fin n, (univ.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card :=
    fun q hq f hf => chromatic_lone_bound G hG hfree hq f hf
  let wdeg : Fin n → ℕ := fun x =>
    (univ.filter (G.Adj x)).card +
      (univ.filter (fun w => G.Adj x w ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z w)).card
  have hsharp : ∀ v, 0 < (univ.filter (G.Adj v)).card →
      2 * n + wdeg v +
        (∑ x ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj x)).card) ≤
        (univ.sup wdeg + 2) * (Erdos151.H n - 1) + 2 := by
    intro v hv_pos
    let N := univ.filter (G.Adj v)
    let candidates := univ.filter fun A : Finset (Fin n) =>
      N ⊆ A ∧ ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ A
    have free_N : ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ N :=
      Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset
        (fun u hu => (mem_filter.mp hu).2)
    obtain ⟨A, hA, hmax⟩ := exists_max_image candidates card
      ⟨N, mem_filter.mpr ⟨mem_univ _, subset_rfl, free_N⟩⟩
    obtain ⟨hNA, hAf⟩ := (mem_filter.mp hA).2
    have extend : ∀ x ∉ A, ¬ ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ insert x A := by
      intro x hx hf
      have hc : insert x A ∈ candidates := mem_filter.mpr
        ⟨mem_univ _, hNA.trans (subset_insert _ _), hf⟩
      have hle := hmax _ hc
      rw [card_insert_of_notMem hx] at hle
      omega
    have hD : ∀ x, wdeg x ≤ univ.sup wdeg := fun x => le_sup (f := wdeg) (mem_univ x)
    have hb := sharpened_boundary G hG hD v hv_pos A hNA hAf extend
    have hAcard : A.card ≤ Erdos151.H n - 1 := hfree A hAf
    have hmul : (univ.sup wdeg + 2) * A.card ≤ (univ.sup wdeg + 2) * (Erdos151.H n - 1) :=
      Nat.mul_le_mul_left _ hAcard
    dsimp only [wdeg] at hb hmul ⊢
    omega
  by_cases hM : ∀ v, (univ.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card ≤ 1
  · have hno3 : ¬ ∃ f : Fin n → Fin 3, ∀ u v, G.Adj u v → f u ≠ f v := by
      rintro ⟨f, hf⟩
      have h3 := hchrom 3 (by omega) f hf
      have hsum_le : (∑ v : Fin n,
          (univ.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card) ≤ n := by
        calc
          _ ≤ ∑ _v : Fin n, 1 := sum_le_sum fun v _ => hM v
          _ = n := by simp [Fintype.card_fin]
      have h2H := two_mul_H_le_succ n
      omega
    have h2n : 2 * n ≤ Erdos151.H n * Erdos151.H n := by
      obtain ⟨a, b, hab⟩ := hL
      have hne : (univ : Finset (Fin n)).Nonempty := ⟨a, mem_univ a⟩
      obtain ⟨v, _, hvmax⟩ := exists_max_image univ wdeg hne
      have hw_eq : univ.sup wdeg = wdeg v :=
        le_antisymm (Finset.sup_le fun x hx => hvmax x hx) (le_sup (f := wdeg) (mem_univ v))
      have ha_pos : 2 ≤ wdeg a := by
        have h1 : 0 < (univ.filter (G.Adj a)).card :=
          card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hab.1⟩⟩
        have h2 : 0 < (univ.filter (fun w => G.Adj a w ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z w)).card :=
          card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hab⟩⟩
        dsimp only [wdeg]
        omega
      have hv_ge2 : 2 ≤ wdeg v := ha_pos.trans (hvmax a (mem_univ a))
      have hv_pos : 0 < (univ.filter (G.Adj v)).card := by
        have hle : (univ.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card ≤
            (univ.filter (G.Adj v)).card :=
          card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩)
        dsimp only [wdeg] at hv_ge2
        omega
      have hs := hsharp v hv_pos
      rw [hw_eq] at hs
      have hDv : wdeg v ≤ Erdos151.H n := by
        have h1 := hd v
        have h2 := hM v
        dsimp only [wdeg]
        omega
      have hmul1 : wdeg v * (Erdos151.H n - 2) ≤ Erdos151.H n * (Erdos151.H n - 2) :=
        Nat.mul_le_mul_right _ hDv
      have hexp1 : (wdeg v + 2) * (Erdos151.H n - 1) + 2 =
          wdeg v * (Erdos151.H n - 2) + wdeg v + 2 * Erdos151.H n := by
        have h1 : Erdos151.H n - 1 = (Erdos151.H n - 2) + 1 := by omega
        rw [h1, add_mul, mul_add, mul_one, mul_add, mul_one]
        omega
      have hexp2 : Erdos151.H n * (Erdos151.H n - 2) + 2 * Erdos151.H n =
          Erdos151.H n * Erdos151.H n := by
        have h1 : (Erdos151.H n - 2) + 2 = Erdos151.H n := by omega
        calc
          Erdos151.H n * (Erdos151.H n - 2) + 2 * Erdos151.H n
            = Erdos151.H n * (Erdos151.H n - 2) + Erdos151.H n * 2 := by rw [Nat.mul_comm 2]
          _ = Erdos151.H n * ((Erdos151.H n - 2) + 2) := by rw [← mul_add]
          _ = Erdos151.H n * Erdos151.H n := by rw [h1]
      omega
    exact hmatch n hn h2n G C hG hCG hfree hd hL hM hno3 hchrom hCedge hCdens hCdeg hCdisj hCbad hCdel
  · have hM' : ∃ v, 2 ≤ (univ.filter (fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)).card := by
      by_contra h
      exact hM fun v => by
        by_contra hgt
        exact h ⟨v, by omega⟩
    exact hbranch n hn G C hG hCG hfree hd hM' hchrom hsharp hCedge hCdens hCdeg hCdisj hCbad hCdel

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R1
