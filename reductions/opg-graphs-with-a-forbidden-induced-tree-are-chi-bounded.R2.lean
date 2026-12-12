import OMAStatements.S_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded

/-!
# Forbidden induced tree chi-boundedness: star trees, connected components, and small-order split

Unconditionally proves:
1. A self-contained Ramsey bound (`|V| < (a + b).choose a`) for graphs with no `a`-independent set
   and no `b`-clique, together with greedy `(Δ + 1)`-coloring.
2. Full chi-boundedness for every star tree `T` (`∃ r, ∀ x, x = r ∨ T.Adj r x`), which covers all
   trees of diameter at most `2` (in particular all trees on at most `3` vertices).
3. Reduction to connected graphs `G` with `2 ≤ G.cliqueNum`.

Splits the remaining non-star trees (`¬ ∃ r, ∀ x, x = r ∨ T.Adj r x`) into:
- `H1`: non-star trees on at most `9` vertices,
- `H2`: non-star trees on at least `10` vertices.
-/

namespace OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R2

open Classical SimpleGraph

private lemma ramsey_card_lt : ∀ (s a b : ℕ), a + b = s → 1 ≤ a → 1 ≤ b →
    ∀ {U : Type*} [Fintype U] (H : SimpleGraph U),
      (∀ t : Finset U, t.card = a → ¬ H.IsIndepSet (t : Set U)) →
      (∀ t : Finset U, t.card = b → ¬ H.IsClique (t : Set U)) →
      Fintype.card U < Nat.choose (a + b) a := by
  intro s
  induction s with
  | zero =>
    intro a b hs ha _
    omega
  | succ s ih =>
    intro a b hs ha hb U _ H hind hclq
    by_cases hU : IsEmpty U
    · rw [Fintype.card_eq_zero]
      exact Nat.choose_pos (by omega)
    · rw [not_isEmpty_iff] at hU
      obtain ⟨v⟩ := hU
      by_cases ha1 : a = 1
      · exfalso
        apply hind {v} (by simp [ha1])
        intro x hx y hy hne
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hne
      · by_cases hb1 : b = 1
        · exfalso
          apply hclq {v} (by simp [hb1])
          intro x hx y hy hne
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
          exact absurd (hx.trans hy.symm) hne
        · let N : Finset U := Finset.univ.filter (fun u => H.Adj v u)
          let M : Finset U := Finset.univ.filter (fun u => u ≠ v ∧ ¬ H.Adj v u)
          have hN_lt : Fintype.card {u : U // u ∈ N} < Nat.choose (a + (b - 1)) a := by
            refine ih a (b - 1) (by omega) ha (by omega) (H.induce (N : Set U)) ?_ ?_
            · intro t ht hti
              let t' : Finset U := t.map ⟨Subtype.val, Subtype.val_injective⟩
              apply hind t' (by simpa [t'] using ht)
              intro x hx y hy hne
              rw [Finset.coe_map, Set.mem_image] at hx hy
              rcases hx with ⟨⟨x, hxN⟩, hxmem, rfl⟩
              rcases hy with ⟨⟨y, hyN⟩, hymem, rfl⟩
              exact hti hxmem hymem (fun h => hne (congrArg Subtype.val h))
            · intro t ht htc
              let t' : Finset U := insert v (t.map ⟨Subtype.val, Subtype.val_injective⟩)
              have hv_not : v ∉ t.map ⟨Subtype.val, Subtype.val_injective⟩ := by
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
                intro x _ hxv
                have hxN : x.1 ∈ N := x.2
                rw [Finset.mem_filter] at hxN
                exact H.loopless.irrefl v (hxv ▸ hxN.2)
              have ht'_card : t'.card = b := by
                rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, ht]
                omega
              apply hclq t' ht'_card
              intro x hx y hy hne
              simp only [t', Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image] at hx hy
              rcases hx with rfl | ⟨⟨x, hxN⟩, hxmem, rfl⟩ <;> rcases hy with rfl | ⟨⟨y, hyN⟩, hymem, rfl⟩
              · exact absurd rfl hne
              · exact (Finset.mem_filter.mp hyN).2
              · exact (Finset.mem_filter.mp hxN).2.symm
              · exact htc hxmem hymem (fun h => hne (congrArg Subtype.val h))
          have hM_lt : Fintype.card {u : U // u ∈ M} < Nat.choose ((a - 1) + b) (a - 1) := by
            refine ih (a - 1) b (by omega) (by omega) hb (H.induce (M : Set U)) ?_ ?_
            · intro t ht hti
              let t' : Finset U := insert v (t.map ⟨Subtype.val, Subtype.val_injective⟩)
              have hv_not : v ∉ t.map ⟨Subtype.val, Subtype.val_injective⟩ := by
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
                intro x _ hxv
                exact (Finset.mem_filter.mp x.2).2.1 hxv
              have ht'_card : t'.card = a := by
                rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, ht]
                omega
              apply hind t' ht'_card
              intro x hx y hy hne
              simp only [t', Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image] at hx hy
              rcases hx with rfl | ⟨⟨x, hxM⟩, hxmem, rfl⟩ <;> rcases hy with rfl | ⟨⟨y, hyM⟩, hymem, rfl⟩
              · exact absurd rfl hne
              · exact (Finset.mem_filter.mp hyM).2.2
              · intro hadj; exact (Finset.mem_filter.mp hxM).2.2 hadj.symm
              · exact hti hxmem hymem (fun h => hne (congrArg Subtype.val h))
            · intro t ht htc
              let t' : Finset U := t.map ⟨Subtype.val, Subtype.val_injective⟩
              apply hclq t' (by simpa [t'] using ht)
              intro x hx y hy hne
              rw [Finset.coe_map, Set.mem_image] at hx hy
              rcases hx with ⟨⟨x, hxM⟩, hxmem, rfl⟩
              rcases hy with ⟨⟨y, hyM⟩, hymem, rfl⟩
              exact htc hxmem hymem (fun h => hne (congrArg Subtype.val h))
          have hpart : Fintype.card U ≤ 1 + N.card + M.card := by
            have hsub : (Finset.univ : Finset U) ⊆ insert v (N ∪ M) := by
              intro u _
              rw [Finset.mem_insert, Finset.mem_union]
              by_cases huv : u = v
              · exact Or.inl huv
              · by_cases hadj : H.Adj v u
                · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
                · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hadj⟩))
            have hc := Finset.card_le_card hsub
            rw [Finset.card_univ] at hc
            have h1 := Finset.card_insert_le v (N ∪ M)
            have h2 := Finset.card_union_le N M
            omega
          rw [Fintype.card_coe] at hN_lt hM_lt
          have hchoose : Nat.choose (a + b) a =
              Nat.choose ((a - 1) + b) (a - 1) + Nat.choose (a + (b - 1)) a := by
            have hsum1 : (a - 1) + b = a + b - 1 := by omega
            have hsum2 : a + (b - 1) = a + b - 1 := by omega
            rw [hsum1, hsum2]
            have hmain := Nat.choose_succ_succ (a + b - 1) (a - 1)
            have he1 : (a + b - 1).succ = a + b := by omega
            have he2 : (a - 1).succ = a := by omega
            rw [he1, he2] at hmain
            exact hmain
          omega

private lemma greedy_chromatic_le {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hdeg : ∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card < k) :
    G.chromaticNumber ≤ (k : ℕ∞) := by
  suffices G.Colorable k from this.chromaticNumber_le
  have hS : ∀ S : Finset V, ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      by_cases hV : IsEmpty V
      · exact ⟨fun v => hV.elim v, by simp⟩
      · rw [not_isEmpty_iff] at hV
        obtain ⟨v₀⟩ := hV
        have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (hdeg v₀)
        exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let used : Finset (Fin k) := (s.filter (G.Adj a)).image c
      have hused : used.card < (Finset.univ : Finset (Fin k)).card := by
        have h1 : used.card ≤ (Finset.univ.filter (G.Adj a)).card :=
          (Finset.card_image_le).trans (Finset.card_le_card (fun u hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩))
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt h1 (hdeg a)
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun x => if x = a then col else c x, ?_⟩
      intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl (G.ne_of_adj huv)
      · have hva : v ≠ u := fun h => ha (h ▸ hv)
        simp only [↓reduceIte, if_neg hva]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩, heq.symm⟩)
      · have hua : u ≠ v := fun h => ha (h ▸ hu)
        simp only [if_neg hua, ↓reduceIte]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huv.symm⟩, heq⟩)
      · have hua : u ≠ a := fun h => ha (h ▸ hu)
        have hva : v ≠ a := fun h => ha (h ▸ hv)
        simp only [if_neg hua, if_neg hva]
        exact hc u hu v hv huv
  obtain ⟨c, hc⟩ := hS Finset.univ
  exact ⟨Coloring.mk c (fun {u v} huv => hc u (Finset.mem_univ _) v (Finset.mem_univ _) huv)⟩

private lemma star_tree_chi_bounded {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (hstar : ∃ r : W, ∀ x : W, x = r ∨ T.Adj r x) :
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  rcases hstar with ⟨r, hr⟩
  let k : ℕ := Fintype.card W - 1
  refine ⟨fun ω => if ω = 0 then 0 else if k = 0 then 0 else Nat.choose (k + ω) k, ?_⟩
  intro V _ G hfree
  by_cases hω0 : G.cliqueNum = 0
  · have hV : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨v⟩ := hne
      have h1 : 1 ≤ G.cliqueNum := by
        have hclq : G.IsClique (({v} : Finset V) : Set V) := by simp
        have hle := SimpleGraph.IsClique.card_le_cliqueNum (tc := hclq)
        simpa using hle
      omega
    have h0 : G.Colorable 0 := ⟨Coloring.mk (fun v => hV.elim v) (fun {u} => hV.elim u)⟩
    simp only [hω0, ↓reduceIte, Nat.cast_zero]
    exact h0.chromaticNumber_le
  · by_cases hk0 : k = 0
    · exfalso
      apply hfree
      have hVne : Nonempty V := by
        obtain ⟨s, hs, hsc⟩ := G.exists_isNClique_cliqueNum
        have hpos : 0 < s.card := by omega
        obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
        exact ⟨v⟩
      obtain ⟨v₀⟩ := hVne
      have hW1 : ∀ x : W, x = r := by
        intro x
        have hcard : Fintype.card W = 1 := by
          have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
          omega
        have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact Subsingleton.elim x r
      refine ⟨⟨⟨fun _ => v₀, fun a b _ => (hW1 a).trans (hW1 b).symm⟩, ?_⟩⟩
      intro a b
      have ha := hW1 a
      have hb := hW1 b
      subst ha; subst hb
      simp
    · simp only [if_neg hω0, if_neg hk0]
      refine greedy_chromatic_le G (Nat.choose (k + G.cliqueNum) k) ?_
      intro v
      let N : Finset V := Finset.univ.filter (fun u => G.Adj v u)
      have hN : Fintype.card {u : V // u ∈ N} < Nat.choose (k + G.cliqueNum) k := by
        refine ramsey_card_lt (k + G.cliqueNum) k G.cliqueNum rfl (by omega) (by omega)
          (G.induce (N : Set V)) ?_ ?_
        · intro t ht hti
          exfalso
          apply hfree
          -- Build induced embedding T ↪g G mapping r ↦ v and W \ {r} ≃ t
          let W' : Finset W := Finset.univ.erase r
          have hW'_card : W'.card = t.card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
            exact ht.symm
          let eWt : {x : W // x ∈ W'} ≃ {y : {u : V // u ∈ N} // y ∈ t} :=
            Fintype.equivOfCardEq (by simp [hW'_card])
          let φ : W → V := fun x =>
            if hx : x = r then v else (eWt ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩).1.1
          have hφ_inj : Function.Injective φ := by
            intro a b hab
            by_cases ha : a = r <;> by_cases hb : b = r
            · exact ha.trans hb.symm
            · simp only [φ, dif_pos ha, dif_neg hb] at hab
              have hm := (eWt ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩).1.2
              have hadj : G.Adj v v := by
                have := (Finset.mem_filter.mp hm).2
                rwa [← hab] at this
              exact absurd hadj (G.loopless.irrefl v)
            · simp only [φ, dif_neg ha, dif_pos hb] at hab
              have hm := (eWt ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩).1.2
              have hadj : G.Adj v v := by
                have := (Finset.mem_filter.mp hm).2
                rwa [hab] at this
              exact absurd hadj (G.loopless.irrefl v)
            · simp only [φ, dif_neg ha, dif_neg hb] at hab
              have hsub : eWt ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩ =
                  eWt ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩ :=
                Subtype.ext (Subtype.ext hab)
              exact congrArg Subtype.val (eWt.injective hsub)
          refine ⟨⟨⟨φ, hφ_inj⟩, ?_⟩⟩
          intro a b
          by_cases ha : a = r <;> by_cases hb : b = r
          · subst ha; subst hb
            simp
          · subst ha
            change G.Adj (φ a) (φ b) ↔ T.Adj a b
            simp only [φ, ↓reduceDIte, dif_neg hb]
            have hTadj : T.Adj a b := (hr b).resolve_left hb
            have hGadj : G.Adj v (eWt ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩).1.1 :=
              (Finset.mem_filter.mp (eWt ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩).1.2).2
            exact iff_of_true hGadj hTadj
          · subst hb
            change G.Adj (φ a) (φ b) ↔ T.Adj a b
            simp only [φ, dif_neg ha, ↓reduceDIte]
            have hTadj : T.Adj a b := ((hr a).resolve_left ha).symm
            have hGadj : G.Adj (eWt ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩).1.1 v :=
              ((Finset.mem_filter.mp (eWt ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩).1.2).2).symm
            exact iff_of_true hGadj hTadj
          · change G.Adj (φ a) (φ b) ↔ T.Adj a b
            simp only [φ, dif_neg ha, dif_neg hb]
            have hnotT : ¬ T.Adj a b := by
              intro hab
              have hra : T.Adj r a := (hr a).resolve_left ha
              have hrb : T.Adj r b := (hr b).resolve_left hb
              let cyc : T.Walk r r := Walk.cons hra (Walk.cons hab (Walk.cons hrb.symm Walk.nil))
              have hcyc : cyc.IsCycle := by
                refine Walk.IsCycle.mk (Walk.IsCircuit.mk (Walk.IsTrail.mk ?_) (by simp [cyc])) ?_
                · simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
                    List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
                  refine ⟨⟨?_, ?_⟩, ?_⟩
                  · intro h; rw [Sym2.eq_iff] at h
                    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact ha h1.symm
                    · exact hb h1.symm
                  · intro h; rw [Sym2.eq_iff] at h
                    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hb h1.symm
                    · exact hab.ne h2
                  · refine ⟨?_, not_false⟩
                    intro h; rw [Sym2.eq_iff] at h
                    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hab.ne h1
                    · exact ha h1
                · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                    List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
                  exact ⟨⟨hab.ne, ha⟩, hb, not_false⟩
              exact hT.isAcyclic cyc hcyc
            have hnotG : ¬ G.Adj (eWt ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩).1.1
                (eWt ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩).1.1 := by
              by_cases hab : a = b
              · subst hab; exact G.loopless.irrefl _
              · have hne' : (eWt ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩).1 ≠
                    (eWt ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩).1 := by
                  intro h
                  have := eWt.injective (Subtype.ext h)
                  exact hab (congrArg Subtype.val this)
                exact hti (eWt ⟨a, _⟩).2 (eWt ⟨b, _⟩).2 hne'
            exact iff_of_false hnotG hnotT
        · intro t ht htc
          let t' : Finset V := insert v (t.map ⟨Subtype.val, Subtype.val_injective⟩)
          have hv_not : v ∉ t.map ⟨Subtype.val, Subtype.val_injective⟩ := by
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
            intro x _ hxv
            exact G.loopless.irrefl v (hxv ▸ (Finset.mem_filter.mp x.2).2)
          have ht'_clq : G.IsClique (t' : Set V) := by
            intro x hx y hy hne
            simp only [t', Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image] at hx hy
            rcases hx with rfl | ⟨⟨x, hxN⟩, hxmem, rfl⟩ <;> rcases hy with rfl | ⟨⟨y, hyN⟩, hymem, rfl⟩
            · exact absurd rfl hne
            · exact (Finset.mem_filter.mp hyN).2
            · exact (Finset.mem_filter.mp hxN).2.symm
            · exact htc hxmem hymem (fun h => hne (congrArg Subtype.val h))
          have ht'_card : t'.card = G.cliqueNum + 1 := by
            rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, ht]
          have hle := SimpleGraph.IsClique.card_le_cliqueNum (tc := ht'_clq)
          omega
      simpa [Fintype.card_coe] using hN

private lemma reduce_to_connected_and_clique_ge_two {W : Type} [Fintype W] (T : SimpleGraph W)
    (hf : ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.Connected → 2 ≤ G.cliqueNum → ¬ T.IsIndContained G →
      G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)) :
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  rcases hf with ⟨f, hf⟩
  let g : ℕ → ℕ := fun ω =>
    if ω = 0 then 0 else if ω = 1 then 1 else ((Finset.Icc 2 ω).image f).sup id ⊔ 1
  refine ⟨g, ?_⟩
  intro V _ G hfree
  by_cases hω0 : G.cliqueNum = 0
  · have hV : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨v⟩ := hne
      have h1 : 1 ≤ G.cliqueNum := by
        have hclq : G.IsClique (({v} : Finset V) : Set V) := by simp
        have hle := SimpleGraph.IsClique.card_le_cliqueNum (tc := hclq)
        simpa using hle
      omega
    have h0 : G.Colorable 0 := ⟨Coloring.mk (fun v => hV.elim v) (fun {u} => hV.elim u)⟩
    simp only [g, hω0, ↓reduceIte, Nat.cast_zero]
    exact h0.chromaticNumber_le
  · by_cases hω1 : G.cliqueNum = 1
    · have hno : ∀ u v : V, ¬ G.Adj u v := by
        intro u v huv
        have hclq : G.IsClique (({u, v} : Finset V) : Set V) := by
          intro x hx y hy hne
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact absurd rfl hne | exact huv | exact huv.symm
        have h2 : 2 ≤ G.cliqueNum := by
          have hle := SimpleGraph.IsClique.card_le_cliqueNum (tc := hclq)
          rwa [Finset.card_pair huv.ne] at hle
        omega
      have h1 : G.Colorable 1 := ⟨Coloring.mk (fun _ => 0) (fun {u v} huv => absurd huv (hno u v))⟩
      simpa [g, hω0, hω1] using h1.chromaticNumber_le
    · have hω2 : 2 ≤ G.cliqueNum := by omega
      suffices hcol : G.Colorable (g G.cliqueNum) from hcol.chromaticNumber_le
      have hcomp : ∀ C : G.ConnectedComponent,
          (G.induce {v : V | G.connectedComponentMk v = C}).Colorable (g G.cliqueNum) := by
        intro C
        let GC := G.induce {v : V | G.connectedComponentMk v = C}
        have hGC_conn : GC.Connected := by
          obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
          have : Nonempty {v : V | G.connectedComponentMk v = C} := ⟨⟨v₀, hv₀⟩⟩
          refine ⟨fun a b => ?_⟩
          have hreach : G.Reachable a.1 b.1 := ConnectedComponent.exact (a.2.trans b.2.symm)
          obtain ⟨p⟩ := hreach
          suffices ∀ {x y : V} (w : G.Walk x y) (hx : G.connectedComponentMk x = C)
              (hy : G.connectedComponentMk y = C), GC.Reachable ⟨x, hx⟩ ⟨y, hy⟩ from this p a.2 b.2
          intro x y w
          induction w with
          | nil => intro hx _; exact Reachable.refl _
          | @cons u v w huv p ih =>
            intro hu hw
            have hv : G.connectedComponentMk v = C :=
              (ConnectedComponent.sound huv.reachable).symm.trans hu
            have huv' : GC.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
            exact huv'.reachable.trans (ih hv hw)
        have hGC_free : ¬ T.IsIndContained GC := by
          rintro ⟨e⟩
          exact hfree ⟨e.trans (SimpleGraph.Embedding.induce _)⟩
        have hGC_ω_le : GC.cliqueNum ≤ G.cliqueNum := by
          obtain ⟨s, hs, hsc⟩ := GC.exists_isNClique_cliqueNum
          have hclq : G.IsClique ((s.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
            intro x hx y hy hne
            rw [Finset.coe_map, Set.mem_image] at hx hy
            rcases hx with ⟨a, ha, rfl⟩
            rcases hy with ⟨b, hb, rfl⟩
            exact hs ha hb (fun h => hne (congrArg Subtype.val h))
          have hle := SimpleGraph.IsClique.card_le_cliqueNum (tc := hclq)
          rwa [Finset.card_map, hsc] at hle
        have hGC_ω_pos : 1 ≤ GC.cliqueNum := by
          obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
          have hclq : GC.IsClique (({(⟨v₀, hv₀⟩ : {v : V | G.connectedComponentMk v = C})} : Finset _) : Set _) := by simp
          have hle := SimpleGraph.IsClique.card_le_cliqueNum (tc := hclq)
          simpa using hle
        by_cases hGC1 : GC.cliqueNum = 1
        · have hno : ∀ u v, ¬ GC.Adj u v := by
            intro u v huv
            have hclq : GC.IsClique (({u, v} : Finset _) : Set _) := by
              intro x hx y hy hne
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact absurd rfl hne | exact huv | exact huv.symm
            have h2 : 2 ≤ GC.cliqueNum := by
              have hle := SimpleGraph.IsClique.card_le_cliqueNum (tc := hclq)
              rwa [Finset.card_pair huv.ne] at hle
            omega
          have hg1 : 1 ≤ g G.cliqueNum := by
            simp only [g, if_neg hω0, if_neg hω1]
            exact le_sup_right
          exact ⟨Coloring.mk (fun _ => ⟨0, by omega⟩) (fun {u v} huv => absurd huv (hno u v))⟩
        · have hGC2 : 2 ≤ GC.cliqueNum := by omega
          have hχ := hf _ GC hGC_conn hGC2 hGC_free
          have hfg : f GC.cliqueNum ≤ g G.cliqueNum := by
            simp only [g, if_neg hω0, if_neg hω1]
            have hmem : f GC.cliqueNum ∈ (Finset.Icc 2 G.cliqueNum).image f :=
              Finset.mem_image.mpr ⟨GC.cliqueNum, Finset.mem_Icc.mpr ⟨hGC2, hGC_ω_le⟩, rfl⟩
            exact le_trans (Finset.le_sup (f := id) hmem) le_sup_left
          have hcolC : GC.Colorable (f GC.cliqueNum) :=
            (GC.chromaticNumber_le_iff_colorable).mp (by simpa using hχ)
          exact hcolC.mono hfg
      let colC := fun C => Classical.choice (hcomp C)
      refine ⟨Coloring.mk (fun v => colC (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
      intro u v huv
      have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
        ConnectedComponent.sound huv.reachable
      have hcast : ∀ C₁ C₂ (h : C₁ = C₂) (x : V) (hx₁ : G.connectedComponentMk x = C₁)
          (hx₂ : G.connectedComponentMk x = C₂),
          colC C₂ ⟨x, hx₂⟩ = colC C₁ ⟨x, hx₁⟩ := by
        intro C₁ C₂ h x hx₁ hx₂
        subst h; rfl
      rw [hcast (G.connectedComponentMk u) (G.connectedComponentMk v) hC v hC.symm rfl]
      exact (colC (G.connectedComponentMk u)).valid huv

/-- Chi-boundedness for non-star trees on at most `9` vertices, on connected graphs
with clique number at least `2`. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree →
    (¬ ∃ r : W, ∀ x : W, x = r ∨ T.Adj r x) → Fintype.card W ≤ 9 →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.Connected → 2 ≤ G.cliqueNum → ¬ T.IsIndContained G →
      G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

/-- Chi-boundedness for non-star trees on at least `10` vertices, on connected graphs
with clique number at least `2`. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree →
    (¬ ∃ r : W, ∀ x : W, x = r ∨ T.Adj r x) → 10 ≤ Fintype.card W →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.Connected → 2 ≤ G.cliqueNum → ¬ T.IsIndContained G →
      G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

theorem main : H1 → H2 → type_of% @OMA.S_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded.main := by
  intro h1 h2 W _ T hT
  by_cases hstar : ∃ r : W, ∀ x : W, x = r ∨ T.Adj r x
  · exact star_tree_chi_bounded T hT hstar
  · by_cases h9 : Fintype.card W ≤ 9
    · exact reduce_to_connected_and_clique_ge_two T (h1 W T hT hstar h9)
    · exact reduce_to_connected_and_clique_ge_two T (h2 W T hT hstar (by omega))

end OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R2
