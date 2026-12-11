import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H2_R1

open SimpleGraph Finset OMA.S_opg_coloring_the_union_of_degenerate_graphs
open OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1 (edge_bound_union)

private theorem incident_pair_card_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 2)
    {x y : V} (hxy : G.Adj x y) :
    (G.incidenceFinset x ∪ G.incidenceFinset y).card ≤ 3 := by
  have he : s(x, y) ∈ G.incidenceFinset x ∩ G.incidenceFinset y := by
    exact mem_inter.mpr ⟨(G.mem_incidenceFinset x _).mpr (G.mk'_mem_incidenceSet_left_iff.mpr hxy),
      (G.mem_incidenceFinset y _).mpr (G.mk'_mem_incidenceSet_right_iff.mpr hxy)⟩
  have hp := card_pos.mpr ⟨_, he⟩
  have hc := card_union_add_card_inter (G.incidenceFinset x) (G.incidenceFinset y)
  simp only [card_incidenceFinset_eq_degree, hdeg] at hc
  omega

private theorem disjoint_edge_of_card_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V))
    (hcard : S.card < G.edgeFinset.card) :
    ∃ x y, G.Adj x y ∧ ∀ z, G.incidenceFinset z ⊆ S → z ≠ x ∧ z ≠ y := by
  obtain ⟨e, he, hes⟩ := exists_mem_notMem_of_card_lt_card hcard
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hxy : G.Adj x y := mem_edgeFinset.mp he
    have hx := (G.mem_incidenceFinset x s(x, y)).mpr (G.mk'_mem_incidenceSet_left_iff.mpr hxy)
    have hy := (G.mem_incidenceFinset y s(x, y)).mpr (G.mk'_mem_incidenceSet_right_iff.mpr hxy)
    refine ⟨x, y, hxy, fun z hz => ⟨?_, ?_⟩⟩
    · rintro rfl
      exact hes (hz hx)
    · rintro rfl
      exact hes (hz hy)

private theorem colorable_of_three_pairs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : Fintype.card V = 8)
    {a b c d e f : V} (hab : (Gᶜ).Adj a b) (hcd : (Gᶜ).Adj c d) (hef : (Gᶜ).Adj e f)
    (hac : a ≠ c ∧ a ≠ d) (hbc : b ≠ c ∧ b ≠ d)
    (hae : a ≠ e ∧ a ≠ f) (hbe : b ≠ e ∧ b ≠ f)
    (hce : c ≠ e ∧ c ≠ f) (hde : d ≠ e ∧ d ≠ f) : G.Colorable 5 := by
  have hab' := (Gᶜ).ne_of_adj hab
  have hcd' := (Gᶜ).ne_of_adj hcd
  have hef' := (Gᶜ).ne_of_adj hef
  let U := (((univ : Finset V).erase b).erase d).erase f
  let rep (v : V) := if v = b then a else if v = d then c else if v = f then e else v
  have hmem (v : V) : rep v ∈ U := by
    dsimp [rep, U]
    split_ifs <;> simp only [mem_erase, mem_univ, and_true] <;> grind
  have hb : b ∈ (univ : Finset V) := mem_univ _
  have hd : d ∈ (univ : Finset V).erase b := by simp [hbc.2.symm]
  have hf : f ∈ ((univ : Finset V).erase b).erase d := by simp [hbe.2.symm, hde.2.symm]
  have hU : Fintype.card ↥U ≤ 5 := by
    simp only [Fintype.card_coe, U, card_erase_of_mem hf, card_erase_of_mem hd,
      card_erase_of_mem hb, card_univ, hn]
    decide
  have hrep {u v : V} (huv : G.Adj u v) : rep u ≠ rep v := by
    have hnab := ((G.compl_adj a b).mp hab).2
    have hncd := ((G.compl_adj c d).mp hcd).2
    have hnef := ((G.compl_adj e f).mp hef).2
    have hne := G.ne_of_adj huv
    have hsym := huv.symm
    dsimp [rep]
    split_ifs <;> grind
  let enum := Fintype.equivFin ↥U
  let color (v : V) : Fin 5 :=
    ⟨(enum ⟨rep v, hmem v⟩).val, (enum ⟨rep v, hmem v⟩).isLt.trans_le hU⟩
  refine ⟨Coloring.mk color (fun {u v} huv heq => hrep huv ?_)⟩
  have hc : (color u).val = (color v).val := congrArg Fin.val heq
  exact congrArg Subtype.val (enum.injective (Fin.ext hc))

private theorem colorable_of_order_eight {V : Type} [Fintype V] [DecidableEq V]
    (F D : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel D.Adj]
    (hn : Fintype.card V = 8) (hF : IsDegenerate F 1) (hD : IsDegenerate D 2)
    (hmin : ∀ v, 5 ≤ (F ⊔ D).degree v) : (F ⊔ D).Colorable 5 := by
  let G := F ⊔ D
  let _ : DecidableRel G.Adj := inferInstanceAs (DecidableRel (F ⊔ D).Adj)
  have hmin' (v : V) : 5 ≤ G.degree v := hmin v
  have he : G.edgeFinset.card ≤ 20 := by
    simpa [G, hn] using edge_bound_union F D hF hD (by omega)
  have heq : @edgeFinset V G G.fintypeEdgeSet = @edgeFinset V G (F.fintypeEdgeSetSup D) := by
    ext e
    simp only [mem_edgeFinset]
  have he' : (@edgeFinset V G G.fintypeEdgeSet).card ≤ 20 := by
    rw [heq]
    exact he
  have hdeg (v : V) : G.degree v = 5 := by
    by_contra hne
    have hlt : (∑ _ : V, 5) < ∑ w : V, G.degree w :=
      sum_lt_sum (fun w _ => hmin' w) ⟨v, mem_univ v, by have := hmin' v; omega⟩
    have hsum : (∑ w : V, G.degree w) ≤ 40 :=
      G.sum_degrees_eq_twice_card_edges.trans_le (Nat.mul_le_mul_left 2 he')
    rw [sum_const, nsmul_eq_mul, card_univ, hn] at hlt
    exact (not_lt_of_ge hsum) hlt
  let C := Gᶜ
  have hC (v : V) : C.degree v = 2 := by
    simpa [C, hn, hdeg] using G.degree_compl (v := v)
  have hcount : C.edgeFinset.card = 8 := by
    have hs := C.sum_degrees_eq_twice_card_edges
    simp only [hC, sum_const, nsmul_eq_mul, card_univ, hn] at hs
    omega
  obtain ⟨a, b, hab, _⟩ := disjoint_edge_of_card_lt C ∅ (by simp [hcount])
  let A := C.incidenceFinset a ∪ C.incidenceFinset b
  have hA : A.card ≤ 3 := incident_pair_card_le C hC hab
  obtain ⟨c, d, hcd, havoidA⟩ := disjoint_edge_of_card_lt C A (by omega)
  let B := C.incidenceFinset c ∪ C.incidenceFinset d
  have hB : B.card ≤ 3 := incident_pair_card_le C hC hcd
  have hAB := card_union_le A B
  obtain ⟨e, f, hef, havoidAB⟩ := disjoint_edge_of_card_lt C (A ∪ B) (by omega)
  exact colorable_of_three_pairs G hn hab hcd hef
    (havoidA a subset_union_left) (havoidA b subset_union_right)
    (havoidAB a (subset_union_left.trans subset_union_left))
    (havoidAB b (subset_union_right.trans subset_union_left))
    (havoidAB c (subset_union_left.trans subset_union_right))
    (havoidAB d (subset_union_right.trans subset_union_right))

/-- The remaining minimum obstructions on nine to eleven vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    9 ≤ Fintype.card V → Fintype.card V ≤ 11 →
    IsDegenerate F 1 → IsDegenerate D 2 → Disjoint F D →
    (F ⊔ D).Connected → (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Connected) →
    (∀ x y : V, x ≠ y → ((F ⊔ D).induce {u : V | u ≠ x ∧ u ≠ y}).Connected) →
    (∀ v : V, 5 ≤ (F ⊔ D).degree v) → 3 ≤ F.maxDegree → 4 ≤ D.maxDegree →
    (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Colorable 5) →
    (∀ (U : Type) [Fintype U] [DecidableEq U] (E K : SimpleGraph U)
      [DecidableRel E.Adj] [DecidableRel K.Adj], Fintype.card U < Fintype.card V →
      IsDegenerate E 1 → IsDegenerate K 2 → (E ⊔ K).Colorable 5) → (F ⊔ D).Colorable 5

/-- Minimum obstructions on at least twelve vertices with total degree excess at most two. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    12 ≤ Fintype.card V → IsDegenerate F 1 → IsDegenerate D 2 → Disjoint F D →
    (F ⊔ D).Connected → (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Connected) →
    (∀ x y : V, x ≠ y → ((F ⊔ D).induce {u : V | u ≠ x ∧ u ≠ y}).Connected) →
    (∀ v : V, 5 ≤ (F ⊔ D).degree v) → 3 ≤ F.maxDegree → 4 ≤ D.maxDegree →
    (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Colorable 5) →
    (∀ (U : Type) [Fintype U] [DecidableEq U] (E K : SimpleGraph U)
      [DecidableRel E.Adj] [DecidableRel K.Adj], Fintype.card U < Fintype.card V →
      IsDegenerate E 1 → IsDegenerate K 2 → (E ⊔ K).Colorable 5) →
    5 * Fintype.card V ≤ 2 * (F ⊔ D).edgeFinset.card →
    2 * (F ⊔ D).edgeFinset.card ≤ 5 * Fintype.card V + 2 → (F ⊔ D).Colorable 5

theorem main : H1 → H2 → OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1.H2 := by
  intro hsmall hsparse V _ _ F D _ _ h8 hF hD hdis hc hsingle hpair hmin hmaxF hmaxD
    hcrit hsmaller hcases
  rcases hcases with h11 | ⟨h12, hlower, hupper⟩
  · by_cases h : Fintype.card V = 8
    · exact colorable_of_order_eight F D h hF hD hmin
    · exact hsmall V F D (by omega) h11 hF hD hdis hc hsingle hpair hmin hmaxF hmaxD hcrit hsmaller
  · exact hsparse V F D h12 hF hD hdis hc hsingle hpair hmin hmaxF hmaxD hcrit hsmaller hlower hupper

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H2_R1
