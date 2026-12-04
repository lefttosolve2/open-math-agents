import OMAReductions.R_erdos_1156_R1

section
open Classical

namespace OMA_Erdos1156_R1_H1

private noncomputable def edgesInside {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S)

private lemma card_edgesInside {n : ℕ} (S : Finset (Fin n)) :
    (edgesInside S).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e he
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2.1
    have hsub : ∀ v ∈ e, v ∈ S := (Finset.mem_filter.mp he).2.2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro v hv
      exact hsub v (Sym2.mem_toFinset.mp hv)
    · rcases e with ⟨a, b⟩
      have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hnd
      have htf : (s(a, b) : Sym2 (Fin n)).toFinset = {a, b} := by
        ext v; simp [Sym2.mem_toFinset, Sym2.mem_iff]
      rw [htf, Finset.card_pair hab]
  · intro e1 he1 e2 he2 h
    rcases e1 with ⟨a1, b1⟩
    rcases e2 with ⟨a2, b2⟩
    have h1 : (s(a1, b1) : Sym2 (Fin n)).toFinset = {a1, b1} := by
      ext v; simp [Sym2.mem_toFinset, Sym2.mem_iff]
    have h2 : (s(a2, b2) : Sym2 (Fin n)).toFinset = {a2, b2} := by
      ext v; simp [Sym2.mem_toFinset, Sym2.mem_iff]
    rw [h1, h2] at h
    have ha1 : a1 ∈ ({a2, b2} : Finset (Fin n)) := h ▸ Finset.mem_insert_self a1 {b1}
    have hb1 : b1 ∈ ({a2, b2} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)
    have hne1 : a1 ≠ b1 := by simpa [Sym2.isDiag_iff_proj_eq] using (Finset.mem_filter.mp he1).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · exact absurd rfl hne1
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne1
  · intro T hT
    obtain ⟨hTS, hT2⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT2
    refine ⟨s(a, b), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa [Sym2.isDiag_iff_proj_eq] using hab
      · intro v hv
        rcases Sym2.mem_iff.mp hv with hv | hv
        · rw [hv]; exact hTS (Finset.mem_insert_self a {b})
        · rw [hv]; exact hTS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    · ext v; simp [Sym2.mem_toFinset, Sym2.mem_iff]

private lemma edgesInside_inter {n : ℕ} (S T : Finset (Fin n)) :
    edgesInside S ∩ edgesInside T = edgesInside (S ∩ T) := by
  ext e
  simp only [edgesInside, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hnd, hS⟩, ⟨_, hT⟩⟩
    exact ⟨hnd, fun v hv => ⟨hS v hv, hT v hv⟩⟩
  · rintro ⟨hnd, hST⟩
    exact ⟨⟨hnd, fun v hv => (hST v hv).1⟩, ⟨hnd, fun v hv => (hST v hv).2⟩⟩

private lemma card_deleteEdges_fiber {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (H : SimpleGraph (Fin n))
    (hdisj : ∀ e ∈ E, e ∉ H.edgeSet) :
    (Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.deleteEdges (E : Set (Sym2 (Fin n))) = H)).card =
    2 ^ E.card := by
  rw [← Finset.card_powerset E]
  refine Finset.card_bij (fun G _ => G.edgeFinset ∩ E) ?_ ?_ ?_
  · intro G _
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  · intro G1 hG1 G2 hG2 heq
    have hd1 : G1.deleteEdges (E : Set (Sym2 (Fin n))) = H := (Finset.mem_filter.mp hG1).2
    have hd2 : G2.deleteEdges (E : Set (Sym2 (Fin n))) = H := (Finset.mem_filter.mp hG2).2
    ext u v
    by_cases he : s(u, v) ∈ E
    · have h1 : s(u, v) ∈ G1.edgeFinset ∩ E ↔ s(u, v) ∈ G2.edgeFinset ∩ E := by rw [heq]
      simpa [he, SimpleGraph.mem_edgeFinset] using h1
    · have h1 : (G1.deleteEdges (E : Set (Sym2 (Fin n)))).Adj u v ↔
          (G2.deleteEdges (E : Set (Sym2 (Fin n)))).Adj u v := by rw [hd1, hd2]
      simpa [SimpleGraph.deleteEdges_adj, he] using h1
  · intro F hF
    have hFE : F ⊆ E := Finset.mem_powerset.mp hF
    let G : SimpleGraph (Fin n) := H ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))
    have hG_adj : ∀ u v, G.Adj u v ↔ H.Adj u v ∨ s(u, v) ∈ F := by
      intro u v
      simp only [G, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, SetLike.mem_coe]
      constructor
      · rintro (h | ⟨hF', _⟩)
        · exact Or.inl h
        · exact Or.inr hF'
      · rintro (h | hF')
        · exact Or.inl h
        · right
          refine ⟨hF', ?_⟩
          have hnd := hE s(u, v) (hFE hF')
          simpa [Sym2.isDiag_iff_proj_eq] using hnd
    refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext u v
      simp only [SimpleGraph.deleteEdges_adj, hG_adj, SetLike.mem_coe]
      constructor
      · rintro ⟨hH | hF', hnotE⟩
        · exact hH
        · exact absurd (hFE hF') hnotE
      · intro hH
        refine ⟨Or.inl hH, fun hmem => hdisj s(u, v) hmem hH⟩
    · ext e
      rcases e with ⟨u, v⟩
      simp only [Finset.mem_inter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hG_adj]
      constructor
      · rintro ⟨hH | hF', hmemE⟩
        · exact absurd hH (hdisj s(u, v) hmemE)
        · exact hF'
      · intro hF'
        exact ⟨Or.inr hF', hFE hF'⟩

private lemma card_avoid_edges {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    2 ^ E.card * (Finset.univ.filter (fun H : SimpleGraph (Fin n) => ∀ e ∈ E, e ∉ H.edgeSet)).card =
    Fintype.card (SimpleGraph (Fin n)) := by
  let del : SimpleGraph (Fin n) → SimpleGraph (Fin n) :=
    fun G => G.deleteEdges (E : Set (Sym2 (Fin n)))
  let T : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter (fun H : SimpleGraph (Fin n) => ∀ e ∈ E, e ∉ H.edgeSet)
  have hmaps : ∀ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), del G ∈ T := by
    intro G _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he hmem => ?_⟩
    rcases e with ⟨u, v⟩
    simp only [del, SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, SetLike.mem_coe] at hmem
    exact hmem.2 he
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ] at hfib
  have hconst : ∀ H ∈ T,
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) => del G = H)).card = 2 ^ E.card := by
    intro H hH
    exact card_deleteEdges_fiber E hE H (Finset.mem_filter.mp hH).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
  exact hfib.symm

private noncomputable def plant1 {n b : ℕ} (G : SimpleGraph (Fin n))
    (s : {s : Finset (Fin n) // s.card = b}) : SimpleGraph (Fin n) :=
  G.deleteEdges {e | ∀ v ∈ e, v ∈ s.val}

private lemma plant1_eq_delete_edgesInside {n b : ℕ} (G : SimpleGraph (Fin n))
    (s : {s : Finset (Fin n) // s.card = b}) :
    plant1 G s = G.deleteEdges ((edgesInside s.val : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
  ext u v
  simp only [plant1, edgesInside, SimpleGraph.deleteEdges_adj, Set.mem_setOf_eq,
    SetLike.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hG, hnot⟩
    exact ⟨hG, fun ⟨_, hsub⟩ => hnot hsub⟩
  · rintro ⟨hG, hnot⟩
    refine ⟨hG, fun hsub => hnot ⟨?_, hsub⟩⟩
    simpa [Sym2.isDiag_iff_proj_eq] using hG.ne

private noncomputable def plantK {n b : ℕ} :
    ∀ k : ℕ, SimpleGraph (Fin n) → (Fin k → {s : Finset (Fin n) // s.card = b}) → SimpleGraph (Fin n)
  | 0, G, _ => G
  | k + 1, G, seeds => plant1 (plantK k G (Fin.init seeds)) (seeds (Fin.last k))

private lemma plantK_eq_delete {n b : ℕ} :
    ∀ (k : ℕ) (G : SimpleGraph (Fin n)) (seeds : Fin k → {s : Finset (Fin n) // s.card = b}),
      plantK k G seeds = G.deleteEdges {e | ∃ i : Fin k, ∀ v ∈ e, v ∈ (seeds i).val}
  | 0, G, seeds => by
    ext u v
    simp [plantK, SimpleGraph.deleteEdges_adj]
  | k + 1, G, seeds => by
    rw [plantK, plantK_eq_delete k G (Fin.init seeds)]
    ext u v
    simp only [plant1, SimpleGraph.deleteEdges_adj, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hG, hinit⟩, hlast⟩
      refine ⟨hG, ?_⟩
      rintro ⟨i, hi⟩
      revert hi
      refine Fin.lastCases ?_ ?_ i
      · intro hi
        exact hlast hi
      · intro j hi
        exact hinit ⟨j, hi⟩
    · rintro ⟨hG, hall⟩
      refine ⟨⟨hG, ?_⟩, ?_⟩
      · rintro ⟨j, hj⟩
        exact hall ⟨j.castSucc, hj⟩
      · intro hlast
        exact hall ⟨Fin.last k, hlast⟩

private noncomputable def markovK {n b : ℕ} (μ : SimpleGraph (Fin n) → ℝ) :
    SimpleGraph (Fin n) → ℝ :=
  fun H =>
    (∑ s : {s : Finset (Fin n) // s.card = b},
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => plant1 G s = H), μ G) /
      (Fintype.card {s : Finset (Fin n) // s.card = b} : ℝ)

private lemma sum_markovK {n b : ℕ} (hbn : b ≤ n) (μ : SimpleGraph (Fin n) → ℝ) :
    ∑ H : SimpleGraph (Fin n), markovK (b := b) μ H = ∑ G : SimpleGraph (Fin n), μ G := by
  let BType := {s : Finset (Fin n) // s.card = b}
  have hBpos : 0 < Fintype.card BType := by
    have hcard : Fintype.card BType = n.choose b := by
      rw [Fintype.card_subtype, show Finset.univ.filter (fun s : Finset (Fin n) => s.card = b) = Finset.powersetCard b Finset.univ from by ext s; simp [Finset.mem_powersetCard], Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]; exact Nat.choose_pos hbn
  have hBne : (Fintype.card BType : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
  unfold markovK
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ s : BType,
      ∑ H : SimpleGraph (Fin n),
        ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => plant1 G s = H), μ G =
      ∑ G : SimpleGraph (Fin n), μ G := by
    intro s
    have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (SimpleGraph (Fin n))))
      (t := Finset.univ) (g := fun G => plant1 G s) (f := μ) (fun _ _ => Finset.mem_univ _)
    exact h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hBne

private lemma l1_contract_markovK {n b : ℕ} (hbn : b ≤ n)
    (μ ν : SimpleGraph (Fin n) → ℝ) :
    ∑ H : SimpleGraph (Fin n), |markovK (b := b) μ H - markovK (b := b) ν H| ≤
      ∑ G : SimpleGraph (Fin n), |μ G - ν G| := by
  let BType := {s : Finset (Fin n) // s.card = b}
  have hBpos : 0 < Fintype.card BType := by
    have hcard : Fintype.card BType = n.choose b := by
      rw [Fintype.card_subtype, show Finset.univ.filter (fun s : Finset (Fin n) => s.card = b) = Finset.powersetCard b Finset.univ from by ext s; simp [Finset.mem_powersetCard], Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]; exact Nat.choose_pos hbn
  have hBposR : (0 : ℝ) < (Fintype.card BType : ℝ) := by exact_mod_cast hBpos
  have hpt : ∀ H : SimpleGraph (Fin n),
      |markovK (b := b) μ H - markovK (b := b) ν H| ≤
      (∑ s : BType, ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => plant1 G s = H),
        |μ G - ν G|) / (Fintype.card BType : ℝ) := by
    intro H
    unfold markovK
    rw [← sub_div, abs_div, abs_of_pos hBposR]
    refine div_le_div_of_nonneg_right ?_ hBposR.le
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ H : SimpleGraph (Fin n), |markovK (b := b) μ H - markovK (b := b) ν H|
      ≤ ∑ H : SimpleGraph (Fin n),
          (∑ s : BType, ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => plant1 G s = H),
            |μ G - ν G|) / (Fintype.card BType : ℝ) :=
        Finset.sum_le_sum fun H _ => hpt H
    _ = ∑ G : SimpleGraph (Fin n), |μ G - ν G| := by
        rw [← Finset.sum_div, Finset.sum_comm]
        have hinner : ∀ s : BType,
            ∑ H : SimpleGraph (Fin n),
              ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => plant1 G s = H),
                |μ G - ν G| =
            ∑ G : SimpleGraph (Fin n), |μ G - ν G| := fun s =>
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun G => plant1 G s) (f := fun G => |μ G - ν G|) (fun _ _ => Finset.mem_univ _)
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_div_cancel_left₀ _ hBposR.ne'

private lemma l1_iter_le {n b : ℕ} (hbn : b ≤ n) (μ : SimpleGraph (Fin n) → ℝ) :
    ∀ h : ℕ, ∑ H : SimpleGraph (Fin n), |(markovK (b := b))^[h] μ H - μ H| ≤
      (h : ℝ) * ∑ H : SimpleGraph (Fin n), |markovK (b := b) μ H - μ H|
  | 0 => by simp
  | h + 1 => by
    have ih := l1_iter_le hbn μ h
    have hstep : ∑ H : SimpleGraph (Fin n),
        |(markovK (b := b))^[h + 1] μ H - (markovK (b := b))^[h] μ H| ≤
        ∑ H : SimpleGraph (Fin n), |markovK (b := b) μ H - μ H| := by
      clear ih
      induction h with
      | zero => simp
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [Function.iterate_succ_apply'] at ihk
        exact le_trans (l1_contract_markovK hbn _ _) ihk
    have htri : ∑ H : SimpleGraph (Fin n), |(markovK (b := b))^[h + 1] μ H - μ H| ≤
        ∑ H : SimpleGraph (Fin n), |(markovK (b := b))^[h + 1] μ H - (markovK (b := b))^[h] μ H| +
        ∑ H : SimpleGraph (Fin n), |(markovK (b := b))^[h] μ H - μ H| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun H _ => abs_sub_le _ _ _
    push_cast
    linarith

private lemma freq_plantK_eq {n b : ℕ} (hbn : b ≤ n) :
    ∀ (k : ℕ) (H : SimpleGraph (Fin n)),
      ((Finset.univ.filter (fun z : SimpleGraph (Fin n) × (Fin k → {s : Finset (Fin n) // s.card = b}) =>
          plantK k z.1 z.2 = H)).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin n) × (Fin k → {s : Finset (Fin n) // s.card = b})) : ℝ) =
      (markovK (b := b))^[k] (fun _ => (1 : ℝ) / (Fintype.card (SimpleGraph (Fin n)) : ℝ)) H
  | 0, H => by
    have hcard_f : Fintype.card (Fin 0 → {s : Finset (Fin n) // s.card = b}) = 1 := by simp
    have hfilt : (Finset.univ.filter (fun z : SimpleGraph (Fin n) × (Fin 0 → {s : Finset (Fin n) // s.card = b}) =>
        plantK 0 z.1 z.2 = H)).card = 1 := by
      have hsing : Finset.univ.filter (fun z : SimpleGraph (Fin n) × (Fin 0 → {s : Finset (Fin n) // s.card = b}) =>
          plantK 0 z.1 z.2 = H) = {(H, Fin.elim0)} := by
        ext ⟨G, s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        change G = H ↔ G = H ∧ s = Fin.elim0
        exact ⟨fun hG => ⟨hG, funext fun i => Fin.elim0 i⟩, fun ⟨hG, _⟩ => hG⟩
      rw [hsing, Finset.card_singleton]
    rw [hfilt, Fintype.card_prod, hcard_f, mul_one]
    simp
  | k + 1, H => by
    let BType := {s : Finset (Fin n) // s.card = b}
    let GType := SimpleGraph (Fin n)
    have hBpos : 0 < Fintype.card BType := by
      have hcard : Fintype.card BType = n.choose b := by
        rw [Fintype.card_subtype, show Finset.univ.filter (fun s : Finset (Fin n) => s.card = b) = Finset.powersetCard b Finset.univ from by ext s; simp [Finset.mem_powersetCard], Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard]; exact Nat.choose_pos hbn
    have hBne : (Fintype.card BType : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
    have hGpos : 0 < Fintype.card GType := Fintype.card_pos
    have hPrev_ne : (Fintype.card (GType × (Fin k → BType)) : ℝ) ≠ 0 := by
      have : 0 < Fintype.card (GType × (Fin k → BType)) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        exact mul_pos hGpos (pow_pos hBpos k)
      exact_mod_cast this.ne'
    have hcard_split : (Fintype.card (GType × (Fin (k + 1) → BType)) : ℝ) =
        (Fintype.card (GType × (Fin k → BType)) : ℝ) * (Fintype.card BType : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ]
      push_cast; ring
    -- Biject Fin (k+1) → BType with (Fin k → BType) × BType via (Fin.init, last)
    let e : (GType × (Fin (k + 1) → BType)) ≃ (GType × (Fin k → BType)) × BType :=
      { toFun := fun z => ((z.1, Fin.init z.2), z.2 (Fin.last k))
        invFun := fun w => (w.1.1, Fin.snoc w.1.2 w.2)
        left_inv := fun ⟨G, f⟩ => by simp [Fin.snoc_init_self]
        right_inv := fun ⟨⟨G, f⟩, s⟩ => by simp }
    have hnum : ((Finset.univ.filter (fun z : GType × (Fin (k + 1) → BType) =>
          plantK (k + 1) z.1 z.2 = H)).card : ℝ) =
        ∑ s : BType, ∑ G' ∈ Finset.univ.filter (fun G' : GType => plant1 G' s = H),
          ((Finset.univ.filter (fun w : GType × (Fin k → BType) =>
            plantK k w.1 w.2 = G')).card : ℝ) := by
      norm_cast
      have h1 : (Finset.univ.filter (fun z : GType × (Fin (k + 1) → BType) =>
            plantK (k + 1) z.1 z.2 = H)).card =
          (Finset.univ.filter (fun w : (GType × (Fin k → BType)) × BType =>
            plant1 (plantK k w.1.1 w.1.2) w.2 = H)).card := by
        refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
        · intro z hz
          have := (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
        · intro z1 _ z2 _ h; exact e.injective h
        · intro w hw
          refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
          have := (Finset.mem_filter.mp hw).2
          simpa [e, plantK] using this
      rw [h1]
      have h2 := Finset.card_eq_sum_card_fiberwise
        (f := fun w : (GType × (Fin k → BType)) × BType => w.2)
        (s := Finset.univ.filter (fun w : (GType × (Fin k → BType)) × BType =>
          plant1 (plantK k w.1.1 w.1.2) w.2 = H))
        (t := (Finset.univ : Finset BType)) (fun _ _ => Finset.mem_univ _)
      rw [h2]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h3 := Finset.card_eq_sum_card_fiberwise
        (f := fun w : (GType × (Fin k → BType)) × BType => plantK k w.1.1 w.1.2)
        (s := (Finset.univ.filter (fun w : (GType × (Fin k → BType)) × BType =>
          plant1 (plantK k w.1.1 w.1.2) w.2 = H)).filter (fun w => w.2 = s))
        (t := Finset.univ.filter (fun G' : GType => plant1 G' s = H))
        (fun w hw => by
          have hw1 := Finset.mem_filter.mp hw
          have hw2 := Finset.mem_filter.mp hw1.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hw1.2]; exact hw2.2⟩)
      rw [h3]
      refine Finset.sum_congr rfl fun G' hG' => ?_
      have hG'eq : plant1 G' s = H := (Finset.mem_filter.mp hG').2
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · intro w1 hw1 w2 hw2 heq
        have hs1 : w1.2 = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
        have hs2 : w2.2 = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2
        exact Prod.ext heq (hs1.trans hs2.symm)
      · intro u hu
        have hu' : plantK k u.1 u.2 = G' := (Finset.mem_filter.mp hu).2
        refine ⟨(u, s), ?_, rfl⟩
        simp [hu', hG'eq]
    rw [Function.iterate_succ_apply', hnum, hcard_split]
    unfold markovK
    rw [div_mul_eq_div_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun G' _ => ?_
    exact freq_plantK_eq hbn k G'

private lemma card_inter_eq {n b : ℕ} (hbn : b ≤ n)
    (s : {s : Finset (Fin n) // s.card = b}) (j : ℕ) (hj : j ≤ b) :
    (Finset.univ.filter (fun t : {t : Finset (Fin n) // t.card = b} =>
      (s.val ∩ t.val).card = j)).card = b.choose j * (n - b).choose (b - j) := by
  have hs_card : s.val.card = b := s.2
  have hc_card : (Finset.univ \ s.val).card = n - b := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs_card]
  have hrhs : b.choose j * (n - b).choose (b - j) =
      ((s.val.powersetCard j) ×ˢ ((Finset.univ \ s.val).powersetCard (b - j))).card := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hs_card, hc_card]
  rw [hrhs]
  refine Finset.card_bij (fun t _ => (s.val ∩ t.val, t.val \ s.val)) ?_ ?_ ?_
  · intro t ht
    have hinter : (s.val ∩ t.val).card = j := (Finset.mem_filter.mp ht).2
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hinter⟩,
      Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ x, hx.2⟩
    · have hsp := Finset.card_sdiff_add_card_inter t.val s.val
      have hint' : (t.val ∩ s.val).card = j := by rw [Finset.inter_comm]; convert hinter
      have ht_card : t.val.card = b := t.2
      have hsub : (t.val \ s.val).card = b - j := by omega
      convert hsub
  · intro t1 _ t2 _ heq
    have h1 : s.val ∩ t1.val = s.val ∩ t2.val := congrArg Prod.fst heq
    have h2 : t1.val \ s.val = t2.val \ s.val := congrArg Prod.snd heq
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ s.val
    · have : x ∈ s.val ∩ t1.val ↔ x ∈ s.val ∩ t2.val := by rw [h1]
      simpa [hx] using this
    · have : x ∈ t1.val \ s.val ↔ x ∈ t2.val \ s.val := by rw [h2]
      simpa [hx] using this
  · rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨huS, hu_card⟩ := Finset.mem_powersetCard.mp hu
    obtain ⟨hvC, hv_card⟩ := Finset.mem_powersetCard.mp hv
    have hdisj : Disjoint u v := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact (Finset.mem_sdiff.mp (hvC hxv)).2 (huS hxu)
    have hcard_uv : (u ∪ v).card = b := by
      rw [Finset.card_union_of_disjoint hdisj, hu_card, hv_card]; omega
    have hint_eq : s.val ∩ (u ∪ v) = u := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxS, hxu | hxv⟩
        · exact hxu
        · exact absurd hxS (Finset.mem_sdiff.mp (hvC hxv)).2
      · intro hxu; exact ⟨huS hxu, Or.inl hxu⟩
    have hsdiff_eq : (u ∪ v) \ s.val = v := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxu | hxv, hnotS⟩
        · exact absurd (huS hxu) hnotS
        · exact hxv
      · intro hxv; exact ⟨Or.inr hxv, (Finset.mem_sdiff.mp (hvC hxv)).2⟩
    refine ⟨⟨u ∪ v, hcard_uv⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hint_eq, hu_card]⟩
    · exact Prod.ext hint_eq hsdiff_eq

end OMA_Erdos1156_R1_H1

theorem OMA.solution : OMA.R_erdos_1156_R1.H1 := by
  open OMA_Erdos1156_R1_H1 in
  intro n b h hbn A Seeds Ω plant freq hbudget E
  by_cases hh0 : h = 0
  · subst hh0
    have hpeq : ∀ z : Ω, plant z = z.1 := by
      intro z
      ext u v
      simp [plant, SimpleGraph.deleteEdges_adj]
    have hfeq : freq (fun z => E (plant z)) = freq (fun z => E z.1) := by
      dsimp only [freq]
      have hfilt : Finset.univ.filter (fun z : Ω => E (plant z)) =
          Finset.univ.filter (fun z : Ω => E z.1) := by
        ext z; simp [hpeq z]
      rw [hfilt]
    rw [hfeq, sub_self, abs_zero]
    norm_num
  · have hh_pos : 0 < h := Nat.pos_of_ne_zero hh0
    let BType := {s : Finset (Fin n) // s.card = b}
    let GType := SimpleGraph (Fin n)
    have hB_card : Fintype.card BType = n.choose b := by
      rw [Fintype.card_subtype, show Finset.univ.filter (fun s : Finset (Fin n) => s.card = b) = Finset.powersetCard b Finset.univ from by ext s; simp [Finset.mem_powersetCard], Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hB_pos : 0 < Fintype.card BType := by rw [hB_card]; exact Nat.choose_pos hbn
    have hG_pos : 0 < Fintype.card GType := Fintype.card_pos
    have hB_posR : (0 : ℝ) < (Fintype.card BType : ℝ) := by exact_mod_cast hB_pos
    have hG_posR : (0 : ℝ) < (Fintype.card GType : ℝ) := by exact_mod_cast hG_pos
    let μ₀ : GType → ℝ := fun _ => (1 : ℝ) / (Fintype.card GType : ℝ)
    let μh : GType → ℝ := (markovK (b := b))^[h] μ₀
    -- Express both frequencies via μh and μ₀
    have hfreq_plant : freq (fun z => E (plant z)) =
        ∑ H ∈ Finset.univ.filter E, μh H := by
      dsimp only [freq]
      have hcard_eq : (Finset.univ.filter (fun z : Ω => E (plant z))).card =
          ∑ H ∈ Finset.univ.filter E,
            (Finset.univ.filter (fun z : Ω => plantK h z.1 z.2 = H)).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun z : Ω => plantK h z.1 z.2)
          (s := Finset.univ.filter (fun z : Ω => E (plant z)))
          (t := Finset.univ.filter E)
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only
            rw [plantK_eq_delete]
            exact (Finset.mem_filter.mp hz).2⟩)
        rw [hfib]
        refine Finset.sum_congr rfl fun H hH => ?_
        congr 1; ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hHE : E H := (Finset.mem_filter.mp hH).2
        constructor
        · rintro ⟨_, hEq⟩; exact hEq
        · intro hEq; exact ⟨by dsimp only [plant]; rw [← plantK_eq_delete, hEq]; exact hHE, hEq⟩
      rw [hcard_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun H _ => freq_plantK_eq hbn h H
    have hfreq_unif : freq (fun z => E z.1) =
        ∑ H ∈ Finset.univ.filter E, μ₀ H := by
      dsimp only [freq, μ₀]
      have hcard_eq : (Finset.univ.filter (fun z : Ω => E z.1)).card =
          (Finset.univ.filter E).card * Fintype.card Seeds := by
        have hprod : Finset.univ.filter (fun z : Ω => E z.1) =
            (Finset.univ.filter E) ×ˢ (Finset.univ : Finset Seeds) := by
          apply Finset.ext; rintro ⟨G, s⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
          simp
        rw [hprod, Finset.card_product, Finset.card_univ]
      have hS_pos : 0 < Fintype.card Seeds := by
        dsimp only [Seeds]; rw [Fintype.card_fun, Fintype.card_fin]
        exact pow_pos hB_pos h
      have hS_ne : (Fintype.card Seeds : ℝ) ≠ 0 := by exact_mod_cast hS_pos.ne'
      rw [hcard_eq, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_right _ _ hS_ne, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    -- Total variation bound: |∑_E (μh - μ₀)| ≤ (1/2) ∑ |μh - μ₀|
    have hsum_mu0 : ∑ H : GType, μ₀ H = 1 := by
      simp [μ₀, Finset.sum_const, nsmul_eq_mul, div_self hG_posR.ne']
    have hsum_muh : ∑ H : GType, μh H = 1 := by
      dsimp only [μh]
      have hiter : ∀ k : ℕ, ∑ H : GType, (markovK (b := b))^[k] μ₀ H = 1 := by
        intro k
        induction k with
        | zero => exact hsum_mu0
        | succ k ih => rw [Function.iterate_succ_apply', sum_markovK hbn, ih]
      exact hiter h
    have htv : |freq (fun z => E (plant z)) - freq (fun z => E z.1)| ≤
        (1 / 2 : ℝ) * ∑ H : GType, |μh H - μ₀ H| := by
      rw [hfreq_plant, hfreq_unif, ← Finset.sum_sub_distrib]
      have hsum_zero : ∑ H : GType, (μh H - μ₀ H) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_muh, hsum_mu0, sub_self]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset GType) E (fun H => μh H - μ₀ H)
      have hneg : ∑ H ∈ Finset.univ.filter E, (μh H - μ₀ H) =
          -(∑ H ∈ Finset.univ.filter (fun H => ¬ E H), (μh H - μ₀ H)) := by linarith
      have h1 : |∑ H ∈ Finset.univ.filter E, (μh H - μ₀ H)| ≤
          ∑ H ∈ Finset.univ.filter E, |μh H - μ₀ H| := Finset.abs_sum_le_sum_abs _ _
      have h2 : |∑ H ∈ Finset.univ.filter E, (μh H - μ₀ H)| ≤
          ∑ H ∈ Finset.univ.filter (fun H => ¬ E H), |μh H - μ₀ H| := by
        rw [hneg, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
      have habs_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset GType) E (fun H => |μh H - μ₀ H|)
      linarith
    -- Compute one-step L1 distance via second moment of X(H)
    let X : GType → ℕ := fun H =>
      (Finset.univ.filter (fun s : BType => ∀ e ∈ edgesInside s.val, e ∉ H.edgeSet)).card
    have hK_eq : ∀ H : GType, markovK (b := b) μ₀ H =
        ((2 ^ b.choose 2 : ℝ) * (X H : ℝ)) / ((Fintype.card BType : ℝ) * (Fintype.card GType : ℝ)) := by
      intro H
      unfold markovK
      have hinner : ∀ s : BType,
          ∑ G ∈ Finset.univ.filter (fun G : GType => plant1 G s = H), μ₀ G =
          (if ∀ e ∈ edgesInside s.val, e ∉ H.edgeSet then (2 ^ b.choose 2 : ℝ) else 0) /
            (Fintype.card GType : ℝ) := by
        intro s
        simp only [μ₀, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        congr 1
        by_cases hind : ∀ e ∈ edgesInside s.val, e ∉ H.edgeSet
        · rw [if_pos hind]
          have hfib : (Finset.univ.filter (fun G : GType => plant1 G s = H)).card =
              2 ^ (edgesInside s.val).card := by
            have hfilt_eq : Finset.univ.filter (fun G : GType => plant1 G s = H) =
                Finset.univ.filter (fun G : GType =>
                  G.deleteEdges ((edgesInside s.val : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) = H) := by
              ext G; simp [plant1_eq_delete_edgesInside]
            rw [hfilt_eq]
            exact card_deleteEdges_fiber (edgesInside s.val)
              (fun e he => (Finset.mem_filter.mp he).2.1) H hind
          rw [hfib, card_edgesInside, s.2]
          push_cast; rfl
        · rw [if_neg hind]
          have hemp : Finset.univ.filter (fun G : GType => plant1 G s = H) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro G _ hEq
            apply hind
            intro e he hmem
            rw [← hEq, plant1_eq_delete_edgesInside] at hmem
            rcases e with ⟨u, v⟩
            simp only [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, SetLike.mem_coe] at hmem
            exact hmem.2 he
          rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hsum_eq : (∑ s : BType, ∑ G ∈ Finset.univ.filter (fun G : GType => plant1 G s = H), μ₀ G) =
          ∑ s : BType, (if ∀ e ∈ edgesInside s.val, e ∉ H.edgeSet then (2 ^ b.choose 2 : ℝ) else 0) /
            (Fintype.card GType : ℝ) := Finset.sum_congr rfl fun s _ => hinner s
      change (∑ s : BType, ∑ G ∈ Finset.univ.filter (fun G : GType => plant1 G s = H), μ₀ G) / (Fintype.card BType : ℝ) = _
      rw [hsum_eq, ← Finset.sum_div, div_div, mul_comm (Fintype.card GType : ℝ)]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- First moment: 2^(b choose 2) * ∑ X(H) = |BType| * |GType|
    have hM1 : (2 ^ b.choose 2 : ℝ) * (∑ H : GType, (X H : ℝ)) =
        (Fintype.card BType : ℝ) * (Fintype.card GType : ℝ) := by
      have hnat : 2 ^ b.choose 2 * ∑ H : GType, X H = Fintype.card BType * Fintype.card GType := by
        have hswap : ∑ H : GType, X H =
            ∑ s : BType, (Finset.univ.filter (fun H : GType => ∀ e ∈ edgesInside s.val, e ∉ H.edgeSet)).card := by
          simp_rw [X, Finset.card_filter]
          exact Finset.sum_comm
        rw [hswap, Finset.mul_sum]
        have hterm : ∀ s : BType,
            2 ^ b.choose 2 * (Finset.univ.filter (fun H : GType => ∀ e ∈ edgesInside s.val, e ∉ H.edgeSet)).card =
            Fintype.card GType := by
          intro s
          have hc : (edgesInside s.val).card = b.choose 2 := by rw [card_edgesInside, s.2]
          rw [← hc]
          exact card_avoid_edges (edgesInside s.val) (fun e he => (Finset.mem_filter.mp he).2.1)
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact_mod_cast hnat
    -- Second moment: 2^(2*(b choose 2)) * ∑ X(H)^2 = |BType| * A * |GType|
    have hM2 : (2 ^ b.choose 2 : ℝ) ^ 2 * (∑ H : GType, (X H : ℝ) ^ 2) =
        (Fintype.card BType : ℝ) * (A : ℝ) * (Fintype.card GType : ℝ) := by
      have hnat : (2 ^ b.choose 2) ^ 2 * ∑ H : GType, X H ^ 2 =
          Fintype.card BType * A * Fintype.card GType := by
        have hswap : ∑ H : GType, X H ^ 2 =
            ∑ s : BType, ∑ t : BType,
              (Finset.univ.filter (fun H : GType =>
                ∀ e ∈ edgesInside s.val ∪ edgesInside t.val, e ∉ H.edgeSet)).card := by
          have hsq : ∀ H : GType, X H ^ 2 =
              ∑ s : BType, ∑ t : BType,
                if ∀ e ∈ edgesInside s.val ∪ edgesInside t.val, e ∉ H.edgeSet then 1 else 0 := by
            intro H
            dsimp only [X]
            rw [sq, Finset.card_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases hs : ∀ e ∈ edgesInside s.val, e ∉ H.edgeSet <;>
            by_cases ht : ∀ e ∈ edgesInside t.val, e ∉ H.edgeSet
            · have hun : ∀ e ∈ edgesInside s.val ∪ edgesInside t.val, e ∉ H.edgeSet := by
                intro e he; rcases Finset.mem_union.mp he with h1 | h2
                · exact hs e h1
                · exact ht e h2
              rw [if_pos hs, if_pos ht, if_pos hun, mul_one]
            · have hun : ¬ ∀ e ∈ edgesInside s.val ∪ edgesInside t.val, e ∉ H.edgeSet :=
                fun h => ht (fun e he => h e (Finset.mem_union_right _ he))
              rw [if_pos hs, if_neg ht, if_neg hun, mul_zero]
            · have hun : ¬ ∀ e ∈ edgesInside s.val ∪ edgesInside t.val, e ∉ H.edgeSet :=
                fun h => hs (fun e he => h e (Finset.mem_union_left _ he))
              rw [if_neg hs, if_pos ht, if_neg hun, zero_mul]
            · have hun : ¬ ∀ e ∈ edgesInside s.val ∪ edgesInside t.val, e ∉ H.edgeSet :=
                fun h => hs (fun e he => h e (Finset.mem_union_left _ he))
              rw [if_neg hs, if_neg ht, if_neg hun, zero_mul]
          simp_rw [hsq]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => (Finset.card_filter _ _).symm
        rw [hswap, Finset.mul_sum]
        have hinner : ∀ s : BType,
            (2 ^ b.choose 2) ^ 2 *
              ∑ t : BType, (Finset.univ.filter (fun H : GType =>
                ∀ e ∈ edgesInside s.val ∪ edgesInside t.val, e ∉ H.edgeSet)).card =
            A * Fintype.card GType := by
          intro s
          rw [Finset.mul_sum]
          have hpair : ∀ t : BType,
              (2 ^ b.choose 2) ^ 2 *
                (Finset.univ.filter (fun H : GType =>
                  ∀ e ∈ edgesInside s.val ∪ edgesInside t.val, e ∉ H.edgeSet)).card =
              2 ^ (s.val ∩ t.val).card.choose 2 * Fintype.card GType := by
            intro t
            have hcu := Finset.card_union_add_card_inter (edgesInside s.val) (edgesInside t.val)
            rw [card_edgesInside, s.2, card_edgesInside, t.2, edgesInside_inter, card_edgesInside] at hcu
            have hpow : (2 ^ b.choose 2) ^ 2 =
                2 ^ (s.val ∩ t.val).card.choose 2 * 2 ^ (edgesInside s.val ∪ edgesInside t.val).card := by
              rw [← pow_mul, ← pow_add, mul_comm (b.choose 2) 2, add_comm ((s.val ∩ t.val).card.choose 2), hcu]; ring_nf
            rw [hpow, mul_assoc]
            congr 1
            exact card_avoid_edges (edgesInside s.val ∪ edgesInside t.val) (fun e he => by
              rcases Finset.mem_union.mp he with h1 | h2
              · exact (Finset.mem_filter.mp h1).2.1
              · exact (Finset.mem_filter.mp h2).2.1)
          simp_rw [hpair, ← Finset.sum_mul]
          congr 1
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset BType)) (t := Finset.range (b + 1))
            (g := fun t : BType => (s.val ∩ t.val).card)
            (f := fun t : BType => 2 ^ (s.val ∩ t.val).card.choose 2)
            (fun t _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
              calc (s.val ∩ t.val).card ≤ s.val.card := Finset.card_le_card Finset.inter_subset_left
                _ = b := s.2)))
          rw [← hfib]
          dsimp only [A]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hconst : ∀ t ∈ Finset.univ.filter (fun t : BType => (s.val ∩ t.val).card = j),
              2 ^ (s.val ∩ t.val).card.choose 2 = 2 ^ j.choose 2 :=
            fun t ht => by rw [(Finset.mem_filter.mp ht).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_inter_eq hbn s j hj_le]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
      exact_mod_cast hnat
    -- Variance identity and Cauchy-Schwarz
    have hvar : (Fintype.card GType : ℝ) *
        ∑ H : GType, (markovK (b := b) μ₀ H - μ₀ H) ^ 2 =
        ((A : ℝ) - (n.choose b : ℝ)) / (n.choose b : ℝ) := by
      have hterm : ∀ H : GType, (markovK (b := b) μ₀ H - μ₀ H) ^ 2 =
          ((2 ^ b.choose 2 : ℝ) ^ 2 * (X H : ℝ) ^ 2 -
            2 * (Fintype.card BType : ℝ) * (2 ^ b.choose 2 : ℝ) * (X H : ℝ) +
            (Fintype.card BType : ℝ) ^ 2) /
          ((Fintype.card BType : ℝ) ^ 2 * (Fintype.card GType : ℝ) ^ 2) := by
        intro H
        rw [hK_eq H]
        dsimp only [μ₀]
        field_simp [hB_posR.ne', hG_posR.ne']
        ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hM2, mul_assoc (2 * (Fintype.card BType : ℝ)), hM1, ← hB_card]
      field_simp [hB_posR.ne', hG_posR.ne']
      ring
    have hA_ge : n.choose b ≤ A := by
      have hnn : 0 ≤ ((A : ℝ) - (n.choose b : ℝ)) / (n.choose b : ℝ) := by
        rw [← hvar]
        exact mul_nonneg hG_posR.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hc_pos : (0 : ℝ) < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hbn
      have hle : (n.choose b : ℝ) ≤ (A : ℝ) := by
        have := (div_nonneg_iff.mp hnn).resolve_right (fun h => by linarith)
        linarith
      exact_mod_cast hle
    have hcs : (∑ H : GType, |markovK (b := b) μ₀ H - μ₀ H|) ^ 2 ≤
        ((A : ℝ) - (n.choose b : ℝ)) / (n.choose b : ℝ) := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset GType))
        (f := fun H => |markovK (b := b) μ₀ H - μ₀ H|)
      simp_rw [sq_abs] at h1
      rw [Finset.card_univ, hvar] at h1
      exact h1
    have hbudR : 16 * (h : ℝ) ^ 2 * ((A : ℝ) - (n.choose b : ℝ)) ≤ (n.choose b : ℝ) := by
      have hsub : ((A - n.choose b : ℕ) : ℝ) = (A : ℝ) - (n.choose b : ℝ) := Nat.cast_sub hA_ge
      have hnatR : ((16 * h ^ 2 * (A - n.choose b) : ℕ) : ℝ) ≤ ((n.choose b : ℕ) : ℝ) := by
        exact_mod_cast hbudget
      push_cast [hsub] at hnatR
      exact hnatR
    have hl1_one : (h : ℝ) * (∑ H : GType, |markovK (b := b) μ₀ H - μ₀ H|) ≤ 1 / 4 := by
      set S1 := ∑ H : GType, |markovK (b := b) μ₀ H - μ₀ H|
      have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hh_posR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
      have hc_pos : (0 : ℝ) < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hbn
      have hsq : ((h : ℝ) * S1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        have hratio : ((A : ℝ) - (n.choose b : ℝ)) / (n.choose b : ℝ) ≤ 1 / (16 * (h : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ hc_pos (by positivity)]
          linarith
        have h1 : (h : ℝ) ^ 2 * S1 ^ 2 ≤ (h : ℝ) ^ 2 * (1 / (16 * (h : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_trans hcs hratio) (sq_nonneg _)
        have h2 : (h : ℝ) ^ 2 * (1 / (16 * (h : ℝ) ^ 2)) = (1 / 4 : ℝ) ^ 2 := by
          field_simp [hh_posR.ne']; norm_num
        nlinarith
      nlinarith [mul_nonneg hh_posR.le hS1_nn]
    have hl1_h := l1_iter_le hbn μ₀ h
    linarith

end
