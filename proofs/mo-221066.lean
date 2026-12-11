import OMAStatements.S_mo_221066
import Mathlib.Tactic

namespace OMA.P_mo_221066

open OMA.S_mo_221066

private lemma relabel_adj_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) (u v : Fin n) :
    (relabel p G).Adj u v ↔ G.Adj (p.symm u) (p.symm v) := by
  rw [relabel, SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    simpa using hab
  · intro hab
    exact ⟨p.symm u, p.symm v, hab, by simp, by simp⟩

private lemma relabel_adj {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) (u v : Fin n) :
    (relabel p G).Adj (p u) (p v) ↔ G.Adj u v := by
  rw [relabel_adj_iff, p.symm_apply_apply, p.symm_apply_apply]

private lemma mem_edges_iff {n : ℕ} {G : Graph n} {u v : Fin n} :
    s(u, v) ∈ edges G ↔ G.Adj u v := by
  classical
  unfold edges
  convert SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet G)

private lemma edgeDifference_add_two_overlap {n : ℕ} (G H : Graph n) :
    edgeDifference G H + 2 * overlap G H = (edges G).card + (edges H).card := by
  unfold edgeDifference overlap
  have hdisj : Disjoint (edges G \ edges H) (edges H \ edges G) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_sdiff.mp he2).1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm (edges G)]
  have h1 : (edges H ∩ edges G).card ≤ (edges G).card := Finset.card_le_card Finset.inter_subset_right
  have h2 : (edges H ∩ edges G).card ≤ (edges H).card := Finset.card_le_card Finset.inter_subset_left
  omega

private lemma card_edges_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) :
    (edges (relabel p G)).card = (edges G).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun e => ⟨Sym2.map p.symm e.1, by
        rcases e with ⟨e, he⟩
        refine Sym2.ind (fun u v he => ?_) e he
        rw [Sym2.map_mk, mem_edges_iff]
        exact (relabel_adj_iff p G u v).mp (mem_edges_iff.mp he)⟩
      invFun := fun e => ⟨Sym2.map p e.1, by
        rcases e with ⟨e, he⟩
        refine Sym2.ind (fun u v he => ?_) e he
        rw [Sym2.map_mk, mem_edges_iff, relabel_adj]
        exact mem_edges_iff.mp he⟩
      left_inv := fun e => Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun e => Subtype.ext (by simp [Sym2.map_map]) }

private lemma editDistance_add_two_bestOverlap {n : ℕ} (G H : Graph n) :
    editDistance G H + 2 * bestOverlap G H = (edges G).card + (edges H).card := by
  unfold editDistance bestOverlap
  have hsum : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      edgeDifference (relabel p.1 G) (relabel p.2 H) + 2 * overlap (relabel p.1 G) (relabel p.2 H) =
        (edges G).card + (edges H).card := by
    intro p
    rw [edgeDifference_add_two_overlap, card_edges_relabel, card_edges_relabel]
  rcases Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => overlap (relabel p.1 G) (relabel p.2 H))
    with ⟨pMax, _, hpMax⟩
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      edgeDifference (relabel p.1 G) (relabel p.2 H)) with ⟨pMin, _, hpMin⟩
  have hle1 : Finset.univ.inf' Finset.univ_nonempty
      (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        edgeDifference (relabel p.1 G) (relabel p.2 H)) ≤
      edgeDifference (relabel pMax.1 G) (relabel pMax.2 H) :=
    Finset.inf'_le _ (Finset.mem_univ pMax)
  have hle2 : overlap (relabel pMin.1 G) (relabel pMin.2 H) ≤
      Finset.univ.sup (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        overlap (relabel p.1 G) (relabel p.2 H)) :=
    Finset.le_sup (f := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      overlap (relabel p.1 G) (relabel p.2 H)) (Finset.mem_univ pMin)
  have h1 := hsum pMax
  have h2 := hsum pMin
  omega

private lemma overlap_canonical_le {n : ℕ} {C : Graph n → Graph n} (hC : IsCanonical C)
    (G H : Graph n) : overlap (C G) (C H) ≤ bestOverlap G H := by
  unfold bestOverlap
  rcases hC.1 G with ⟨p, hp⟩
  rcases hC.1 H with ⟨q, hq⟩
  rw [hp, hq]
  exact @Finset.le_sup _ _ _ _ _ (fun r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    overlap (relabel r.1 G) (relabel r.2 H)) (p, q) (Finset.mem_univ (p, q))

private lemma gap_term_eq {n : ℕ} {C : Graph n → Graph n} (hC : IsCanonical C)
    (G H : Graph n) :
    (matrixDistance C G H : ℝ) - (editDistance G H : ℝ) =
      2 * ((bestOverlap G H : ℝ) - (overlap (C G) (C H) : ℝ)) := by
  have h1 : matrixDistance C G H + 2 * overlap (C G) (C H) = (edges G).card + (edges H).card := by
    rcases hC.1 G with ⟨p, hp⟩
    rcases hC.1 H with ⟨q, hq⟩
    unfold matrixDistance
    rw [edgeDifference_add_two_overlap, hp, hq, card_edges_relabel, card_edges_relabel]
  have h2 := editDistance_add_two_bestOverlap G H
  have h1R : (matrixDistance C G H : ℝ) + 2 * (overlap (C G) (C H) : ℝ) =
      ((edges G).card : ℝ) + ((edges H).card : ℝ) := by exact_mod_cast h1
  have h2R : (editDistance G H : ℝ) + 2 * (bestOverlap G H : ℝ) =
      ((edges G).card : ℝ) + ((edges H).card : ℝ) := by exact_mod_cast h2
  linarith

private lemma subgraph_of_optimal {n : ℕ} {C : Graph n → Graph n} (hC : IsCanonical C)
    (hopt : ∀ G H : Graph n, overlap (C G) (C H) = bestOverlap G H)
    {G H : Graph n} (p : Equiv.Perm (Fin n)) (hGH : relabel p G ≤ H) : C G ≤ C H := by
  have hsub_e : edges (relabel p G) ⊆ edges H := by
    intro e he
    refine Sym2.ind (fun u v he => ?_) e he
    exact mem_edges_iff.mpr (hGH (mem_edges_iff.mp he))
  have hov : overlap (relabel p G) (relabel 1 H) = (edges G).card := by
    have hr1 : relabel 1 H = H := by
      ext u v; rw [relabel_adj_iff]; rfl
    rw [overlap, hr1, Finset.inter_eq_left.mpr hsub_e, card_edges_relabel]
  have hle : (edges G).card ≤ bestOverlap G H := by
    unfold bestOverlap
    rw [← hov]
    exact @Finset.le_sup _ _ _ _ _ (fun r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      overlap (relabel r.1 G) (relabel r.2 H)) (p, 1) (Finset.mem_univ (p, 1))
  have hCG_card : (edges (C G)).card = (edges G).card := by
    rcases hC.1 G with ⟨q, hq⟩
    rw [hq, card_edges_relabel]
  have hEq : (edges (C G) ∩ edges (C H)).card = (edges (C G)).card := by
    have h1 : (edges (C G) ∩ edges (C H)).card ≤ (edges (C G)).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2 : overlap (C G) (C H) = bestOverlap G H := hopt G H
    unfold overlap at h2
    omega
  have hsub : edges (C G) ⊆ edges (C H) := by
    have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq hEq.symm)
    rw [← this]
    exact Finset.inter_subset_right
  intro u v huv
  exact mem_edges_iff.mp (hsub (mem_edges_iff.mpr huv))

private lemma not_all_optimal {n : ℕ} (hn : 4 ≤ n) {C : Graph n → Graph n} (hC : IsCanonical C) :
    ¬ ∀ G H : Graph n, overlap (C G) (C H) = bestOverlap G H := by
  intro hopt
  have hmono : ∀ {G H : Graph n} (p : Equiv.Perm (Fin n)), relabel p G ≤ H → C G ≤ C H :=
    fun p hGH => subgraph_of_optimal hC hopt p hGH
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let v₃ : Fin n := ⟨3, by omega⟩
  have h01 : v₀ ≠ v₁ := by simp [v₀, v₁]
  have h02 : v₀ ≠ v₂ := by simp [v₀, v₂]
  have h03 : v₀ ≠ v₃ := by simp [v₀, v₃]
  have h12 : v₁ ≠ v₂ := by simp [v₁, v₂]
  have h13 : v₁ ≠ v₃ := by simp [v₁, v₃]
  have h23 : v₂ ≠ v₃ := by simp [v₂, v₃]
  let mkG : Finset (Sym2 (Fin n)) → Graph n := fun S => SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
  let G_K2 := mkG {s(v₀, v₁)}
  let G_P3 := mkG {s(v₀, v₁), s(v₁, v₂)}
  let G_2K2 := mkG {s(v₀, v₁), s(v₂, v₃)}
  let G_K3 := mkG {s(v₀, v₁), s(v₁, v₂), s(v₀, v₂)}
  let G_P4 := mkG {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃)}
  let G_C4 := mkG {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)}
  let G_K4e := mkG {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀), s(v₀, v₂)}
  let G_K13 := mkG {s(v₁, v₀), s(v₁, v₂), s(v₁, v₃)}
  have hmk_le : ∀ {S T : Finset (Sym2 (Fin n))}, S ⊆ T → relabel 1 (mkG S) ≤ mkG T := by
    intro S T hST u v huv
    rw [relabel_adj_iff] at huv
    exact ⟨hST huv.1, huv.2⟩
  rcases hC.1 G_P3 with ⟨pP3, hpP3⟩
  let a₀ := pP3 v₀
  let b := pP3 v₁
  let c₀ := pP3 v₂
  have hab0 : a₀ ≠ b := pP3.injective.ne h01
  have hbc0 : b ≠ c₀ := pP3.injective.ne h12
  have hac0 : a₀ ≠ c₀ := pP3.injective.ne h02
  have hP3_ab : (C G_P3).Adj a₀ b := by
    rw [hpP3, relabel_adj]; exact ⟨by simp, h01⟩
  have hP3_bc : (C G_P3).Adj b c₀ := by
    rw [hpP3, relabel_adj]; exact ⟨by simp, h12⟩
  have hK2_le_P3 : C G_K2 ≤ C G_P3 := hmono 1 (hmk_le (by simp))
  rcases hC.1 G_K2 with ⟨pK2, hpK2⟩
  have hK2_adj : (C G_K2).Adj (pK2 v₀) (pK2 v₁) := by
    rw [hpK2, relabel_adj]; exact ⟨by simp, h01⟩
  have hK2_in_P3 : (C G_P3).Adj (pK2 v₀) (pK2 v₁) := hK2_le_P3 hK2_adj
  have hP3_adj_iff : ∀ u v, (C G_P3).Adj u v → s(u, v) = s(a₀, b) ∨ s(u, v) = s(b, c₀) := by
    intro u v huv
    rw [hpP3, relabel_adj_iff] at huv
    have hm : s(pP3.symm u, pP3.symm v) ∈ ({s(v₀, v₁), s(v₁, v₂)} : Finset (Sym2 (Fin n))) := huv.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · left
      have h' := congrArg (Sym2.map pP3) h
      simpa [Sym2.map_mk, a₀, b] using h'
    · right
      have h' := congrArg (Sym2.map pP3) h
      simpa [Sym2.map_mk, b, c₀] using h'
  have hex_ac : ∃ a c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (C G_K2).Adj a b ∧ (C G_P3).Adj a b ∧ (C G_P3).Adj b c := by
    rcases hP3_adj_iff _ _ hK2_in_P3 with h | h
    · refine ⟨a₀, c₀, hab0, hbc0, hac0, ?_, hP3_ab, hP3_bc⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hK2_adj
      · rw [← h1, ← h2]; exact hK2_adj.symm
    · refine ⟨c₀, a₀, hbc0.symm, hab0.symm, hac0.symm, ?_, hP3_bc.symm, hP3_ab.symm⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hK2_adj.symm
      · rw [← h1, ← h2]; exact hK2_adj
  rcases hex_ac with ⟨a, c, hab, hbc, hac, hK2_ab, hP3_ab', hP3_bc'⟩
  have hP3_le_K3 : C G_P3 ≤ C G_K3 := hmono 1 (hmk_le (by simp))
  have hK3_ac : (C G_K3).Adj a c := by
    rcases hC.1 G_K3 with ⟨pK3, hpK3⟩
    have h1 : G_K3.Adj (pK3.symm a) (pK3.symm b) :=
      (relabel_adj_iff pK3 G_K3 a b).mp (hpK3 ▸ hP3_le_K3 hP3_ab')
    have h2 : G_K3.Adj (pK3.symm b) (pK3.symm c) :=
      (relabel_adj_iff pK3 G_K3 b c).mp (hpK3 ▸ hP3_le_K3 hP3_bc')
    have hmem : ∀ x y, G_K3.Adj x y →
        x ∈ ({v₀, v₁, v₂} : Finset (Fin n)) ∧ y ∈ ({v₀, v₁, v₂} : Finset (Fin n)) := by
      intro x y hxy
      have hm : s(x, y) ∈ ({s(v₀, v₁), s(v₁, v₂), s(v₀, v₂)} : Finset (Sym2 (Fin n))) := hxy.1
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact ⟨by simp, by simp⟩
    have ha_mem := (hmem _ _ h1).1
    have hc_mem := (hmem _ _ h2).2
    rw [hpK3, relabel_adj_iff]
    refine ⟨?_, pK3.symm.injective.ne hac⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hc_mem
    rcases ha_mem with ha | ha | ha <;> rcases hc_mem with hc | hc | hc <;>
      rw [ha, hc]
    · exact absurd (ha.trans hc.symm) (pK3.symm.injective.ne hac)
    · simp
    · simp
    · rw [Sym2.eq_swap]; simp
    · exact absurd (ha.trans hc.symm) (pK3.symm.injective.ne hac)
    · simp
    · rw [Sym2.eq_swap]; simp
    · rw [Sym2.eq_swap]; simp
    · exact absurd (ha.trans hc.symm) (pK3.symm.injective.ne hac)
  have hK2_le_2K2 : C G_K2 ≤ C G_2K2 := hmono 1 (hmk_le (by simp))
  have hex_df : ∃ d f : Fin n, d ≠ f ∧ d ≠ a ∧ d ≠ b ∧ f ≠ a ∧ f ≠ b ∧ (C G_2K2).Adj d f := by
    rcases hC.1 G_2K2 with ⟨p, hp⟩
    have hab2 : G_2K2.Adj (p.symm a) (p.symm b) :=
      (relabel_adj_iff p G_2K2 a b).mp (hp ▸ hK2_le_2K2 hK2_ab)
    have hm : s(p.symm a, p.symm b) ∈ ({s(v₀, v₁), s(v₂, v₃)} : Finset (Sym2 (Fin n))) := hab2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
    rcases hm with (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · refine ⟨p v₂, p v₃, p.injective.ne h23,
        fun h => h02 (hx.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h12 (hy.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h03 (hx.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h13 (hy.symm.trans (by rw [← h, p.symm_apply_apply])), ?_⟩
      rw [hp, relabel_adj]; exact ⟨by simp, h23⟩
    · refine ⟨p v₂, p v₃, p.injective.ne h23,
        fun h => h12 (hx.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h02 (hy.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h13 (hx.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h03 (hy.symm.trans (by rw [← h, p.symm_apply_apply])), ?_⟩
      rw [hp, relabel_adj]; exact ⟨by simp, h23⟩
    · refine ⟨p v₀, p v₁, p.injective.ne h01,
        fun h => h02.symm (hx.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h03.symm (hy.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h12.symm (hx.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h13.symm (hy.symm.trans (by rw [← h, p.symm_apply_apply])), ?_⟩
      rw [hp, relabel_adj]; exact ⟨by simp, h01⟩
    · refine ⟨p v₀, p v₁, p.injective.ne h01,
        fun h => h03.symm (hx.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h02.symm (hy.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h13.symm (hx.symm.trans (by rw [← h, p.symm_apply_apply])),
        fun h => h12.symm (hy.symm.trans (by rw [← h, p.symm_apply_apply])), ?_⟩
      rw [hp, relabel_adj]; exact ⟨by simp, h01⟩
  rcases hex_df with ⟨d, f, hdf, hda, hdb, hfa, hfb, h2K2_df⟩
  have hP3_le_P4 : C G_P3 ≤ C G_P4 := hmono 1 (hmk_le (by simp))
  have h2K2_le_P4 : C G_2K2 ≤ C G_P4 := hmono 1 (hmk_le (by simp))
  have hP4_ab : (C G_P4).Adj a b := hP3_le_P4 hP3_ab'
  have hP4_bc : (C G_P4).Adj b c := hP3_le_P4 hP3_bc'
  have hP4_df : (C G_P4).Adj d f := h2K2_le_P4 h2K2_df
  have hex_f : ∃ f' : Fin n, f' ≠ a ∧ f' ≠ b ∧ f' ≠ c ∧ (C G_P4).Adj c f' := by
    rcases hC.1 G_P4 with ⟨p, hp⟩
    have h1 : G_P4.Adj (p.symm a) (p.symm b) := (relabel_adj_iff p G_P4 a b).mp (hp ▸ hP4_ab)
    have h2 : G_P4.Adj (p.symm b) (p.symm c) := (relabel_adj_iff p G_P4 b c).mp (hp ▸ hP4_bc)
    have h3 : G_P4.Adj (p.symm d) (p.symm f) := (relabel_adj_iff p G_P4 d f).mp (hp ▸ hP4_df)
    have hmem : ∀ x y, G_P4.Adj x y →
        x ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin n)) ∧ y ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin n)) := by
      intro x y hxy
      have hm : s(x, y) ∈ ({s(v₀, v₁), s(v₁, v₂), s(v₂, v₃)} : Finset (Sym2 (Fin n))) := hxy.1
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact ⟨by simp, by simp⟩
    have hsub : ({p.symm a, p.symm b, p.symm c, p.symm d, p.symm f} : Finset (Fin n)) ⊆
        {v₀, v₁, v₂, v₃} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (hmem _ _ h1).1
      · exact (hmem _ _ h1).2
      · exact (hmem _ _ h2).2
      · exact (hmem _ _ h3).1
      · exact (hmem _ _ h3).2
    have hcard_le : ({p.symm a, p.symm b, p.symm c, p.symm d, p.symm f} : Finset (Fin n)).card ≤ 4 :=
      (Finset.card_le_card hsub).trans (by
        exact Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ
          (Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ
            (Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ (by simp)))))))
    by_cases hdc : d = c
    · exact ⟨f, hfa, hfb, hdc ▸ hdf.symm, hdc ▸ hP4_df⟩
    · by_cases hfc : f = c
      · exact ⟨d, hda, hdb, hfc ▸ hdf, hfc ▸ hP4_df.symm⟩
      · exfalso
        have h5 : ({p.symm a, p.symm b, p.symm c, p.symm d, p.symm f} : Finset (Fin n)).card = 5 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [p.symm.injective.ne hdf]
          · simp [p.symm.injective.ne (Ne.symm hdc), p.symm.injective.ne (Ne.symm hfc)]
          · simp [p.symm.injective.ne hbc, p.symm.injective.ne hdb.symm, p.symm.injective.ne hfb.symm]
          · simp [p.symm.injective.ne hab, p.symm.injective.ne hac,
              p.symm.injective.ne hda.symm, p.symm.injective.ne hfa.symm]
        omega
  rcases hex_f with ⟨w, hwa, hwb, hwc, hP4_cw⟩
  have hP4_le_C4 : C G_P4 ≤ C G_C4 := hmono 1 (hmk_le (by simp))
  have hC4_aw : (C G_C4).Adj a w := by
    rcases hC.1 G_C4 with ⟨p, hp⟩
    have h1 : G_C4.Adj (p.symm a) (p.symm b) := (relabel_adj_iff p G_C4 a b).mp (hp ▸ hP4_le_C4 hP4_ab)
    have h2 : G_C4.Adj (p.symm b) (p.symm c) := (relabel_adj_iff p G_C4 b c).mp (hp ▸ hP4_le_C4 hP4_bc)
    have h3 : G_C4.Adj (p.symm c) (p.symm w) := (relabel_adj_iff p G_C4 c w).mp (hp ▸ hP4_le_C4 hP4_cw)
    have hpar : ∀ x y : Fin n, G_C4.Adj x y →
        x.val < 4 ∧ y.val < 4 ∧ (x.val + y.val) % 2 = 1 := by
      intro x y hxy
      have hm : s(x, y) ∈ ({s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)} : Finset (Sym2 (Fin n))) := hxy.1
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [v₀, v₁, v₂, v₃]
    have hp1 := hpar _ _ h1
    have hp2 := hpar _ _ h2
    have hp3 := hpar _ _ h3
    rw [hp, relabel_adj_iff]
    refine ⟨?_, p.symm.injective.ne hwa.symm⟩
    have hxa : (p.symm a).val < 4 := hp1.1
    have hxw : (p.symm w).val < 4 := hp3.2.1
    have hodd : ((p.symm a).val + (p.symm w).val) % 2 = 1 := by omega
    change s(p.symm a, p.symm w) ∈ ({s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)} : Finset (Sym2 (Fin n)))
    have hmem4 : ∀ x y : Fin n, x.val < 4 → y.val < 4 → (x.val + y.val) % 2 = 1 →
        s(x, y) ∈ ({s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)} : Finset (Sym2 (Fin n))) := by
      intro x y hx hy ho
      have hx' : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
      have hy' : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 := by omega
      rcases hx' with hxv | hxv | hxv | hxv <;> rcases hy' with hyv | hyv | hyv | hyv
      all_goals try omega
      · rw [show x = v₀ from Fin.ext hxv, show y = v₁ from Fin.ext hyv]; simp
      · rw [show x = v₀ from Fin.ext hxv, show y = v₃ from Fin.ext hyv]; rw [Sym2.eq_swap]; simp
      · rw [show x = v₁ from Fin.ext hxv, show y = v₀ from Fin.ext hyv]; rw [Sym2.eq_swap]; simp
      · rw [show x = v₁ from Fin.ext hxv, show y = v₂ from Fin.ext hyv]; simp
      · rw [show x = v₂ from Fin.ext hxv, show y = v₁ from Fin.ext hyv]; rw [Sym2.eq_swap]; simp
      · rw [show x = v₂ from Fin.ext hxv, show y = v₃ from Fin.ext hyv]; simp
      · rw [show x = v₃ from Fin.ext hxv, show y = v₀ from Fin.ext hyv]; simp
      · rw [show x = v₃ from Fin.ext hxv, show y = v₂ from Fin.ext hyv]; rw [Sym2.eq_swap]; simp
    exact hmem4 (p.symm a) (p.symm w) hxa hxw hodd
  have hC4_le_K4e : C G_C4 ≤ C G_K4e := hmono 1 (hmk_le (by intro e he; simp at he ⊢; tauto))
  have hK3_le_K4e : C G_K3 ≤ C G_K4e := hmono 1 (hmk_le (by intro e he; simp at he ⊢; tauto))
  have h5_sub : ({s(a, b), s(b, c), s(c, w), s(a, w), s(a, c)} : Finset (Sym2 (Fin n))) ⊆
      edges (C G_K4e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact mem_edges_iff.mpr (hC4_le_K4e (hP4_le_C4 hP4_ab))
    · exact mem_edges_iff.mpr (hC4_le_K4e (hP4_le_C4 hP4_bc))
    · exact mem_edges_iff.mpr (hC4_le_K4e (hP4_le_C4 hP4_cw))
    · exact mem_edges_iff.mpr (hC4_le_K4e hC4_aw)
    · exact mem_edges_iff.mpr (hK3_le_K4e hK3_ac)
  have h5_card : ({s(a, b), s(b, c), s(c, w), s(a, w), s(a, c)} : Finset (Sym2 (Fin n))).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hwa, hwc, hac]
    · simp [hwa, hwc, Ne.symm hwc, Ne.symm hac]
    · simp [hbc, Ne.symm hwb, Ne.symm hwc, Ne.symm hab, Ne.symm hac]
    · simp [hab, hbc, hac, Ne.symm hwa, Ne.symm hwb, Ne.symm hab]
  have hK4e_card : (edges (C G_K4e)).card ≤ 5 := by
    rcases hC.1 G_K4e with ⟨p, hp⟩
    rw [hp, card_edges_relabel]
    have hsub : edges G_K4e ⊆ {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀), s(v₀, v₂)} := by
      intro e he
      refine Sym2.ind (fun u v he => ?_) e he
      exact (mem_edges_iff.mp he).1
    exact (Finset.card_le_card hsub).trans (by
      exact Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ
        (Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ
          (Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ
            (Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ (by simp)))))))))
  have hK4e_eq : edges (C G_K4e) = {s(a, b), s(b, c), s(c, w), s(a, w), s(a, c)} :=
    (Finset.eq_of_subset_of_card_le h5_sub (h5_card ▸ hK4e_card)).symm
  have hP3_le_K13 : C G_P3 ≤ C G_K13 := by
    refine hmono 1 (hmk_le ?_)
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl
    · left; exact Sym2.eq_swap
    · right; left; rfl
  have hK13_le_K4e : C G_K13 ≤ C G_K4e := by
    refine hmono (Equiv.swap v₀ v₁) ?_
    intro u v huv
    rw [relabel_adj_iff] at huv
    refine ⟨?_, fun h => huv.2 (congrArg (Equiv.swap v₀ v₁).symm h)⟩
    have hm : s((Equiv.swap v₀ v₁).symm u, (Equiv.swap v₀ v₁).symm v) ∈
        ({s(v₁, v₀), s(v₁, v₂), s(v₁, v₃)} : Finset (Sym2 (Fin n))) := huv.1
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
    have happly : ∀ x y : Fin n, (Equiv.swap v₀ v₁).symm x = y → x = Equiv.swap v₀ v₁ y := by
      intro x y h; rw [← h, Equiv.apply_symm_apply]
    change s(u, v) ∈ ({s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀), s(v₀, v₂)} : Finset (Sym2 (Fin n)))
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [happly _ _ h1, happly _ _ h2]
      left; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · rw [happly _ _ h1, happly _ _ h2]
      left; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · rw [happly _ _ h1, happly _ _ h2]
      right; right; right; right
      simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    · rw [happly _ _ h1, happly _ _ h2]
      right; right; right; right
      simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    · rw [happly _ _ h1, happly _ _ h2]
      right; right; right; left
      simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
    · rw [happly _ _ h1, happly _ _ h2]
      right; right; right; left
      simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
  rcases hC.1 G_K13 with ⟨p, hp⟩
  have hK13_ab : G_K13.Adj (p.symm a) (p.symm b) :=
    (relabel_adj_iff p G_K13 a b).mp (hp ▸ hP3_le_K13 hP3_ab')
  have hK13_bc : G_K13.Adj (p.symm b) (p.symm c) :=
    (relabel_adj_iff p G_K13 b c).mp (hp ▸ hP3_le_K13 hP3_bc')
  have hp1_eq_b : p v₁ = b := by
    have h1 : s(p.symm a, p.symm b) ∈ ({s(v₁, v₀), s(v₁, v₂), s(v₁, v₃)} : Finset (Sym2 (Fin n))) := hK13_ab.1
    have h2 : s(p.symm b, p.symm c) ∈ ({s(v₁, v₀), s(v₁, v₂), s(v₁, v₃)} : Finset (Sym2 (Fin n))) := hK13_bc.1
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h1 h2
    by_contra hne
    have hne' : p.symm b ≠ v₁ := fun h => hne (by rw [← h, p.apply_symm_apply])
    have ha_eq : p.symm a = v₁ := by
      rcases h1 with (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
        first | exact hx | exact absurd hy hne'
    have hc_eq : p.symm c = v₁ := by
      rcases h2 with (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
        first | exact hy | exact absurd hx hne'
    exact hac (p.symm.injective (ha_eq.trans hc_eq.symm))
  have hnb : ∀ z ∈ ({p v₀, p v₂, p v₃} : Finset (Fin n)), (C G_K4e).Adj b z := by
    intro z hz
    apply hK13_le_K4e
    rw [hp, ← hp1_eq_b]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [relabel_adj]; exact ⟨by simp, h01.symm⟩
    · rw [relabel_adj]; exact ⟨by simp, h12⟩
    · rw [relabel_adj]; exact ⟨by simp, h13⟩
  have hsub2 : ({p v₀, p v₂, p v₃} : Finset (Fin n)) ⊆ {a, c} := by
    intro z hz
    have he : s(b, z) ∈ edges (C G_K4e) := mem_edges_iff.mpr (hnb z hz)
    rw [hK4e_eq] at he
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at he ⊢
    rcases he with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd h1 hab.symm
    · left; exact h2
    · right; exact h2
    · exact absurd h1 hbc
    · exact absurd h1 hbc
    · exact absurd h1 hwb.symm
    · exact absurd h1 hab.symm
    · exact absurd h1 hwb.symm
    · exact absurd h1 hab.symm
    · exact absurd h1 hbc
  have h3 : ({p v₀, p v₂, p v₃} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [p.injective.ne h23]
    · simp [p.injective.ne h02, p.injective.ne h03]
  have hle2 : ({p v₀, p v₂, p v₃} : Finset (Fin n)).card ≤ ({a, c} : Finset (Fin n)).card :=
    Finset.card_le_card hsub2
  have h2 : ({a, c} : Finset (Fin n)).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
  omega

end OMA.P_mo_221066

theorem OMA.solution : type_of% @OMA.S_mo_221066.main := by
  intro n C hC
  have hformula : ∀ law : PMF (OMA.S_mo_221066.Graph n × OMA.S_mo_221066.Graph n),
      OMA.S_mo_221066.expectedGap C law =
        2 * ∑ pair, (law pair).toReal *
          ((OMA.S_mo_221066.bestOverlap pair.1 pair.2 : ℝ) -
            (OMA.S_mo_221066.overlap (C pair.1) (C pair.2) : ℝ)) := by
    intro law
    unfold OMA.S_mo_221066.expectedGap
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pair _ => ?_
    rw [OMA.P_mo_221066.gap_term_eq hC]
    ring
  have hnonneg : ∀ law : PMF (OMA.S_mo_221066.Graph n × OMA.S_mo_221066.Graph n),
      0 ≤ OMA.S_mo_221066.expectedGap C law := by
    intro law
    rw [hformula]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun pair _ => ?_)
    refine mul_nonneg ENNReal.toReal_nonneg ?_
    have hle : (OMA.S_mo_221066.overlap (C pair.1) (C pair.2) : ℝ) ≤
        (OMA.S_mo_221066.bestOverlap pair.1 pair.2 : ℝ) := by
      exact_mod_cast OMA.P_mo_221066.overlap_canonical_le hC pair.1 pair.2
    linarith
  refine ⟨fun law => ⟨hnonneg law, hformula law⟩, fun hn => ?_⟩
  let law₀ : PMF (OMA.S_mo_221066.Graph n) := PMF.pure ⊥
  let law₁ : PMF (OMA.S_mo_221066.Graph n) :=
    PMF.ofFintype (fun _ : OMA.S_mo_221066.Graph n =>
      ((Fintype.card (OMA.S_mo_221066.Graph n) : ENNReal))⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))
  refine ⟨law₀, law₁, ?_, ?_⟩
  · rw [hformula]
    have hzero : ∀ pair : OMA.S_mo_221066.Graph n × OMA.S_mo_221066.Graph n,
        (OMA.S_mo_221066.iidLaw law₀ pair).toReal *
          ((OMA.S_mo_221066.bestOverlap pair.1 pair.2 : ℝ) -
            (OMA.S_mo_221066.overlap (C pair.1) (C pair.2) : ℝ)) = 0 := by
      intro pair
      by_cases hp : pair = (⊥, ⊥)
      · subst hp
        have hbot : C ⊥ = ⊥ := by
          rcases hC.1 ⊥ with ⟨p, hp'⟩
          rw [hp']; ext u v; rw [OMA.P_mo_221066.relabel_adj_iff]; simp
        have hov : OMA.S_mo_221066.overlap (C (⊥ : OMA.S_mo_221066.Graph n)) (C ⊥) = 0 := by
          rw [hbot]; simp [OMA.S_mo_221066.overlap, OMA.S_mo_221066.edges]
        have hbo : OMA.S_mo_221066.bestOverlap (⊥ : OMA.S_mo_221066.Graph n) ⊥ = 0 := by
          unfold OMA.S_mo_221066.bestOverlap
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun p _ => ?_
          have h1 : OMA.S_mo_221066.relabel p.1 (⊥ : OMA.S_mo_221066.Graph n) = ⊥ := by
            ext u v; rw [OMA.P_mo_221066.relabel_adj_iff]; simp
          have he : OMA.S_mo_221066.edges (⊥ : OMA.S_mo_221066.Graph n) = ∅ := by
            ext e
            refine Sym2.ind (fun u v => ?_) e
            simp [OMA.P_mo_221066.mem_edges_iff]
          rw [OMA.S_mo_221066.overlap, h1, he, Finset.empty_inter, Finset.card_empty]
        rw [hov, hbo]; simp
      · have h0 : OMA.S_mo_221066.iidLaw law₀ pair = 0 := by
          simp only [OMA.S_mo_221066.iidLaw, law₀, PMF.pure_bind, PMF.pure_map, PMF.pure_apply,
            ite_eq_right_iff]
          intro h; exact absurd h hp
        rw [h0]; simp
    simp [hzero]
  · rw [hformula]
    have hex : ∃ G H : OMA.S_mo_221066.Graph n,
        OMA.S_mo_221066.overlap (C G) (C H) < OMA.S_mo_221066.bestOverlap G H := by
      by_contra h
      push Not at h
      exact OMA.P_mo_221066.not_all_optimal hn hC fun G H =>
        le_antisymm (OMA.P_mo_221066.overlap_canonical_le hC G H) (h G H)
    rcases hex with ⟨G, H, hlt⟩
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun pair _ => ?_) ⟨(G, H), Finset.mem_univ _, ?_⟩
    · refine mul_nonneg ENNReal.toReal_nonneg ?_
      have hle : (OMA.S_mo_221066.overlap (C pair.1) (C pair.2) : ℝ) ≤
          (OMA.S_mo_221066.bestOverlap pair.1 pair.2 : ℝ) := by
        exact_mod_cast OMA.P_mo_221066.overlap_canonical_le hC pair.1 pair.2
      linarith
    · refine mul_pos ?_ ?_
      · have hpos : 0 < OMA.S_mo_221066.iidLaw law₁ (G, H) := by
          classical
          rw [OMA.S_mo_221066.iidLaw, PMF.bind_apply]
          refine lt_of_lt_of_le ?_ (ENNReal.le_tsum G)
          rw [PMF.map_apply]
          have hlaw_ne : ∀ X : OMA.S_mo_221066.Graph n, law₁ X ≠ 0 := by
            intro X
            change ((Fintype.card (OMA.S_mo_221066.Graph n) : ENNReal))⁻¹ ≠ 0
            exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
          refine ENNReal.mul_pos (hlaw_ne G) ?_
          refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hlaw_ne H)) ?_)
          have hle_t := ENNReal.le_tsum H (f := fun a : OMA.S_mo_221066.Graph n =>
            @ite ENNReal ((G, H) = (G, a)) (Classical.propDecidable _) (law₁ a) 0)
          simp at hle_t
          exact hle_t
        have hne_top : OMA.S_mo_221066.iidLaw law₁ (G, H) ≠ ⊤ := PMF.apply_ne_top _ _
        exact ENNReal.toReal_pos (ne_of_gt hpos) hne_top
      · have hltR : (OMA.S_mo_221066.overlap (C G) (C H) : ℝ) <
            (OMA.S_mo_221066.bestOverlap G H : ℝ) := by exact_mod_cast hlt
        linarith
