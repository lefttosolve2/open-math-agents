import OMAReductions.R_RingelConjecture_ringel_conjecture_R2_H2_R1

/-!
Cyclic Ringel Decomposition for Trees of Radius at Most Two

Every finite tree `T` with `n` edges and a root `c` at distance at most 2 from every vertex has
an explicit Rosa rho-labeling `g : V ↪ Fin (2 * n + 1)` whose edge differences `(g v).val - (g u).val`
bijectively cover `{1, ..., n}`:
- `g c = 0`,
- the `k` children `u_0, ..., u_{k-1}` of `c` receive labels `1, ..., k` (realizing differences
  `1, ..., k` along edges from `c`),
- the `j`-th leaf of `u_i` receives label `(i + 1) + k + (∑_{r < i} d_r) + (j + 1)` (realizing
  differences `k + 1, ..., n` along edges from `u_i`, strictly increasing in `(i, j)` and bounded
  above by `k + n ≤ 2 * n`).

Cyclic shifts `v ↦ i + g v` in `ZMod (2 * n + 1)` then yield an edge-disjoint decomposition of
`K_{2n+1}` into `2n + 1` copies of `T`.
-/

namespace OMA.RingelRad2

open SimpleGraph Finset
open scoped Classical

private lemma rho_implies_ringel {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (g : V ↪ Fin (2 * n + 1))
    (hrho : ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  let E : Fin (2 * n + 1) ≃ ZMod (2 * n + 1) := ZMod.finEquiv (2 * n + 1)
  let gv : V → ZMod (2 * n + 1) := fun v => ((g v).val : ZMod (2 * n + 1))
  have hgv_inj : Function.Injective gv := by
    intro u v heq
    have hu : (gv u).val = (g u).val := ZMod.val_natCast_of_lt (g u).isLt
    have hv : (gv v).val = (g v).val := ZMod.val_natCast_of_lt (g v).isLt
    exact g.injective (Fin.ext (by rw [← hu, ← hv, heq]))
  let elen : Sym2 V → ℕ := Sym2.lift
    ⟨fun u v => if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val,
      fun u v => by
        dsimp only
        by_cases h1 : (g u).val ≤ (g v).val <;> by_cases h2 : (g v).val ≤ (g u).val
        · have : (g u).val = (g v).val := le_antisymm h1 h2
          simp [this]
        · simp [h1, h2]
        · simp [h1, h2]
        · omega⟩
  have helen_mk : ∀ u v : V,
      elen s(u, v) = if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val :=
    fun _ _ => rfl
  have hcard_ef : T.edgeFinset.card = n := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact hn
  have himg_sub : (Finset.univ : Finset (Fin n)).image (fun d => d.val + 1) ⊆ T.edgeFinset.image elen := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨d, _, rfl⟩ := hx
    obtain ⟨u, v, huv, hdiff⟩ := hrho d
    refine ⟨s(u, v), mem_edgeFinset.mpr huv, ?_⟩
    rw [helen_mk, if_pos (by omega)]
    omega
  have hcard_range : ((Finset.univ : Finset (Fin n)).image (fun d => d.val + 1)).card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
  have himg_card : (T.edgeFinset.image elen).card = T.edgeFinset.card := by
    have h1 : (T.edgeFinset.image elen).card ≤ T.edgeFinset.card := Finset.card_image_le
    have h2 : n ≤ (T.edgeFinset.image elen).card := by
      rw [← hcard_range]
      exact Finset.card_le_card himg_sub
    omega
  have himg_eq : T.edgeFinset.image elen = (Finset.univ : Finset (Fin n)).image (fun d => d.val + 1) :=
    (Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hcard_ef, hcard_range])).symm
  have helen_le : ∀ a b : V, T.Adj a b → elen s(a, b) ≤ n := fun a b hab => by
    have hm : elen s(a, b) ∈ (Finset.univ : Finset (Fin n)).image (fun d => d.val + 1) :=
      himg_eq ▸ Finset.mem_image_of_mem elen (mem_edgeFinset.mpr hab)
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hm
    have := d.isLt
    omega
  have helen_inj : Set.InjOn elen (T.edgeFinset : Set (Sym2 V)) :=
    Finset.injOn_of_card_image_eq himg_card
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
    ⟨fun v => E.symm (gv v + E i), fun u v heq => hgv_inj (add_right_cancel (E.symm.injective heq))⟩
  have hEf : ∀ i v, E (f i v) = gv v + E i := fun i v => E.apply_symm_apply _
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      change (T.map (f i)).Adj x y at he1
      change (T.map (f j)).Adj x y at he2
      rw [map_adj] at he1 he2
      rcases he1 with ⟨u₁, v₁, he1_mem, hx1, hy1⟩
      rcases he2 with ⟨u₂, v₂, he2_mem, hx2, hy2⟩
      have hs : s(f i u₁, f i v₁) = s(f j u₂, f j v₂) := by
        rw [hx1, hy1, hx2, hy2]
      have hlt_ord : ∀ a b : V, T.Adj a b → (g a).val ≠ (g b).val := fun a b hab h =>
        T.ne_of_adj hab (g.injective (Fin.ext h))
      have hori : ∀ a b : V, T.Adj a b → ∃ a' b' : V, s(a, b) = s(a', b') ∧ T.Adj a' b' ∧ (g a').val < (g b').val := by
        intro a b hab
        rcases lt_or_gt_of_ne (hlt_ord a b hab) with hlt | hgt
        · exact ⟨a, b, rfl, hab, hlt⟩
        · exact ⟨b, a, Sym2.eq_swap, hab.symm, hgt⟩
      obtain ⟨a₁, b₁, hs1, hadj1, hlt1⟩ := hori u₁ v₁ he1_mem
      obtain ⟨a₂, b₂, hs2, hadj2, hlt2⟩ := hori u₂ v₂ he2_mem
      have hs' : s(f i a₁, f i b₁) = s(f j a₂, f j b₂) := by
        have h1 : s(f i u₁, f i v₁) = s(f i a₁, f i b₁) := by
          simpa only [Sym2.map_mk] using congrArg (Sym2.map (f i)) hs1
        have h2 : s(f j u₂, f j v₂) = s(f j a₂, f j b₂) := by
          simpa only [Sym2.map_mk] using congrArg (Sym2.map (f j)) hs2
        exact h1.symm.trans (hs.trans h2)
      let d₁ : ℕ := (g b₁).val - (g a₁).val
      let d₂ : ℕ := (g b₂).val - (g a₂).val
      have hd1_pos : 1 ≤ d₁ := by omega
      have hd1_le : d₁ ≤ n := by
        have hle := helen_le a₁ b₁ hadj1
        rw [helen_mk, if_pos (le_of_lt hlt1)] at hle
        exact hle
      have hd2_pos : 1 ≤ d₂ := by omega
      have hd2_le : d₂ ≤ n := by
        have hle := helen_le a₂ b₂ hadj2
        rw [helen_mk, if_pos (le_of_lt hlt2)] at hle
        exact hle
      have hdiff1 : gv b₁ - gv a₁ = (d₁ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₁]
        rw [← Nat.cast_sub (le_of_lt hlt1)]
      have hdiff2 : gv b₂ - gv a₂ = (d₂ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₂]
        rw [← Nat.cast_sub (le_of_lt hlt2)]
      rw [Sym2.eq_iff] at hs'
      rcases hs' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hEa : gv a₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E hb
        have hdeq : (d₁ : ZMod (2 * n + 1)) = (d₂ : ZMod (2 * n + 1)) := by
          rw [← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ = (gv b₁ + E i) - (gv a₁ + E i) := by abel
            _ = (gv b₂ + E j) - (gv a₂ + E j) := by rw [hEa, hEb]
            _ = gv b₂ - gv a₂ := by abel
        have hd_nat : d₁ = d₂ := by
          have hv1 : ((d₁ : ZMod (2 * n + 1))).val = d₁ := ZMod.val_natCast_of_lt (by omega)
          have hv2 : ((d₂ : ZMod (2 * n + 1))).val = d₂ := ZMod.val_natCast_of_lt (by omega)
          rw [← hv1, ← hv2, hdeq]
        have hel_eq : elen s(a₁, b₁) = elen s(a₂, b₂) := by
          rw [helen_mk, helen_mk, if_pos (le_of_lt hlt1), if_pos (le_of_lt hlt2)]
          exact hd_nat
        have hedge_eq : s(a₁, b₁) = s(a₂, b₂) :=
          helen_inj (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj1))
            (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj2)) hel_eq
        rw [Sym2.eq_iff] at hedge_eq
        rcases hedge_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij (E.injective (add_left_cancel hEa))
        · omega
      · have hEa : gv a₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E hb
        have hsum0 : ((d₁ + d₂ : ℕ) : ZMod (2 * n + 1)) = 0 := by
          rw [Nat.cast_add, ← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ + (gv b₂ - gv a₂)
              = (gv b₁ + E i) - (gv a₁ + E i) + ((gv b₂ + E j) - (gv a₂ + E j)) := by abel
            _ = (gv a₂ + E j) - (gv b₂ + E j) + ((gv b₂ + E j) - (gv a₂ + E j)) := by rw [hEa, hEb]
            _ = 0 := by abel
        have hval := congrArg ZMod.val hsum0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
  · ext x y
    simp only [iSup_adj, map_adj, top_adj]
    constructor
    · rintro ⟨i, u, v, huv, rfl, rfl⟩
      exact fun heq => T.ne_of_adj huv ((f i).injective heq)
    · intro hxy
      let d : ZMod (2 * n + 1) := E y - E x
      have hd_ne : d ≠ 0 := fun h => hxy (E.injective (sub_eq_zero.mp h).symm)
      have hd_pos : 0 < d.val := by
        by_contra h
        exact hd_ne ((ZMod.val_eq_zero d).mp (by omega))
      have hd_lt : d.val < 2 * n + 1 := d.val_lt
      by_cases hle : d.val ≤ n
      · obtain ⟨u, v, huv, hdiff⟩ := hrho ⟨d.val - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E x - gv u)
        refine ⟨i, u, v, huv, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have : (g v).val - (g u).val = d.val := by omega
            rw [this, ZMod.natCast_zmod_val]
          calc gv v + (E x - gv u) = (gv v - gv u) + E x := by abel
            _ = (E y - E x) + E x := by rw [hgv_diff]
            _ = E y := by abel
      · let d' : ℕ := 2 * n + 1 - d.val
        have hd'_pos : 1 ≤ d' := by omega
        have hd'_le : d' ≤ n := by omega
        obtain ⟨u, v, huv, hdiff⟩ := hrho ⟨d' - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E y - gv u)
        refine ⟨i, v, u, huv.symm, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = -d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have h1 : (g v).val - (g u).val = d' := by omega
            rw [h1]
            have hsum : ((d' + d.val : ℕ) : ZMod (2 * n + 1)) = 0 := by
              rw [show d' + d.val = 2 * n + 1 by omega]
              exact ZMod.natCast_self (2 * n + 1)
            rw [Nat.cast_add, ZMod.natCast_zmod_val] at hsum
            exact eq_neg_of_add_eq_zero_left hsum
          calc gv v + (E y - gv u) = (gv v - gv u) + E y := by abel
            _ = -(E y - E x) + E y := by rw [hgv_diff]
            _ = E x := by abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel

private lemma radius_two_rho {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (c : V) (hrad : ∀ v : V, T.dist c v ≤ 2)
    (n : ℕ) (hn : T.edgeSet.ncard = n) :
    ∃ g : V ↪ Fin (2 * n + 1),
      ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val := by
  have hcov : ∀ v : V, v = c ∨ T.Adj c v ∨ ∃ x : V, T.Adj c x ∧ T.Adj x v := by
    intro v
    obtain ⟨w, hw⟩ := (hT.connected.preconnected c v).exists_walk_length_eq_dist
    have hlen : w.length ≤ 2 := hw ▸ hrad v
    cases w with
    | nil => exact Or.inl rfl
    | cons h1 w1 =>
      cases w1 with
      | nil => exact Or.inr (Or.inl h1)
      | cons h2 w2 =>
        cases w2 with
        | nil => exact Or.inr (Or.inr ⟨_, h1, h2⟩)
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen
          omega
  let U : Finset V := Finset.univ.filter (fun v => T.Adj c v)
  let k : ℕ := U.card
  let eqU : ↥U ≃ Fin k := U.equivFin
  let u : Fin k → V := fun i => (eqU.symm i).1
  have hu_adj : ∀ i : Fin k, T.Adj c (u i) := fun i => (Finset.mem_filter.mp (eqU.symm i).2).2
  have hu_mem : ∀ i : Fin k, u i ∈ U := fun i => (eqU.symm i).2
  have hu_ne_c : ∀ i : Fin k, u i ≠ c := fun i => (T.ne_of_adj (hu_adj i)).symm
  have hu_inj : Function.Injective u := fun _ _ h => eqU.symm.injective (Subtype.ext h)
  let L : Fin k → Finset V := fun i => Finset.univ.filter (fun v => v ≠ c ∧ T.Adj (u i) v)
  have hL_not_U : ∀ (i : Fin k) (v : V), v ∈ L i → v ∉ U := by
    intro i v hvi hvU
    obtain ⟨hvc, huv⟩ := (Finset.mem_filter.mp hvi).2
    have hcv : T.Adj c v := (Finset.mem_filter.mp hvU).2
    let p1 : T.Walk c v := Walk.cons hcv Walk.nil
    let p2 : T.Walk c v := Walk.cons (hu_adj i) (Walk.cons huv Walk.nil)
    have hp1 : p1.IsPath := by
      rw [Walk.isPath_def]
      simp [p1, T.ne_of_adj hcv]
    have hp2 : p2.IsPath := by
      rw [Walk.isPath_def]
      simp [p2, T.ne_of_adj (hu_adj i), T.ne_of_adj huv, hvc.symm]
    have heq : p1 = p2 := (hT.existsUnique_path c v).unique hp1 hp2
    have hlen := congrArg Walk.length heq
    simp [p1, p2] at hlen
  have hL_disj : ∀ i j : Fin k, i ≠ j → Disjoint (L i) (L j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨hvc, hiu⟩ := (Finset.mem_filter.mp hvi).2
    obtain ⟨_, hju⟩ := (Finset.mem_filter.mp hvj).2
    let p1 : T.Walk c v := Walk.cons (hu_adj i) (Walk.cons hiu Walk.nil)
    let p2 : T.Walk c v := Walk.cons (hu_adj j) (Walk.cons hju Walk.nil)
    have hp1 : p1.IsPath := by
      rw [Walk.isPath_def]
      simp [p1, T.ne_of_adj (hu_adj i), T.ne_of_adj hiu, hvc.symm]
    have hp2 : p2.IsPath := by
      rw [Walk.isPath_def]
      simp [p2, T.ne_of_adj (hu_adj j), T.ne_of_adj hju, hvc.symm]
    have heq : p1 = p2 := (hT.existsUnique_path c v).unique hp1 hp2
    exact hij (hu_inj (congrArg (fun p => p.getVert 1) heq))
  have hV_part : ∀ v : V, v = c ∨ (∃ i : Fin k, v = u i) ∨ ∃ i : Fin k, v ∈ L i := by
    intro v
    rcases hcov v with rfl | hcv | ⟨x, hcx, hxv⟩
    · exact Or.inl rfl
    · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩
      refine Or.inr (Or.inl ⟨eqU ⟨v, hvU⟩, ?_⟩)
      dsimp only [u]
      exact (congrArg Subtype.val (eqU.symm_apply_apply ⟨v, hvU⟩)).symm
    · by_cases hvc : v = c
      · exact Or.inl hvc
      · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩
        let i : Fin k := eqU ⟨x, hxU⟩
        have hui : u i = x := congrArg Subtype.val (eqU.symm_apply_apply ⟨x, hxU⟩)
        exact Or.inr (Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvc, hui.symm ▸ hxv⟩⟩)
  have hcard_V : Fintype.card V = n + 1 := by
    have h1 := hT.card_edgeFinset
    rw [← Set.ncard_coe_finset, coe_edgeFinset, hn] at h1
    omega
  have hc_not_U : c ∉ U := fun h => T.loopless.irrefl c (Finset.mem_filter.mp h).2
  have hc_not_bi : c ∉ Finset.univ.biUnion L := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hi).2.1 rfl
  have hdisj_U_bi : Disjoint U (Finset.univ.biUnion L) := by
    rw [Finset.disjoint_left]
    intro v hvU hvL
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hvL
    exact hL_not_U i v hi hvU
  have hunion_V : insert c (U ∪ Finset.univ.biUnion L) = Finset.univ := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases hV_part v with rfl | ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hu_mem i))
    · exact Or.inr (Or.inr ⟨i, hi⟩)
  have hk_sum : k + ∑ i : Fin k, (L i).card = n := by
    have hcard_bi : (Finset.univ.biUnion L).card = ∑ i : Fin k, (L i).card :=
      Finset.card_biUnion (fun i _ j _ hij => hL_disj i j hij)
    have hc_not_ub : c ∉ U ∪ Finset.univ.biUnion L := fun h =>
      (Finset.mem_union.mp h).elim hc_not_U hc_not_bi
    have htot : (insert c (U ∪ Finset.univ.biUnion L)).card = n + 1 := by
      rw [hunion_V, Finset.card_univ, hcard_V]
    rw [Finset.card_insert_of_notMem hc_not_ub, Finset.card_union_of_disjoint hdisj_U_bi, hcard_bi] at htot
    dsimp only [k] at htot ⊢
    omega
  let P : ℕ → ℕ := fun t => ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < t), (L i).card
  have hP_zero : P 0 = 0 := by simp [P]
  have hP_k : P k = ∑ i : Fin k, (L i).card := by
    dsimp only [P]
    have hfilt : Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ := by
      ext i; simp
    rw [hfilt]
  have hP_step : ∀ i : Fin k, P (i.val + 1) = P i.val + (L i).card := by
    intro i
    dsimp only [P]
    have hfilt : Finset.univ.filter (fun j : Fin k => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hP_mono : ∀ a b : ℕ, a ≤ b → P a ≤ P b := fun a b hab =>
    Finset.sum_le_sum_of_subset (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega)
  let eL : ∀ i : Fin k, ↥(L i) ≃ Fin (L i).card := fun i => (L i).equivFin
  let labelVal : V → ℕ := fun v =>
    if _ : v = c then 0
    else if hvU : v ∈ U then (eqU ⟨v, hvU⟩).val + 1
    else if hvL : ∃ i : Fin k, v ∈ L i then
      let i := Classical.choose hvL
      (i.val + 1) + k + P i.val + ((eL i ⟨v, Classical.choose_spec hvL⟩).val + 1)
    else 0
  have hval_c : labelVal c = 0 := by simp [labelVal]
  have hval_u : ∀ i : Fin k, labelVal (u i) = i.val + 1 := by
    intro i
    dsimp only [labelVal]
    rw [dif_neg (hu_ne_c i), dif_pos (hu_mem i)]
    have heq : eqU ⟨u i, hu_mem i⟩ = i := by
      apply eqU.symm.injective
      rw [eqU.symm_apply_apply]
    rw [heq]
  have hval_L : ∀ (i : Fin k) (v : V) (hv : v ∈ L i),
      labelVal v = (i.val + 1) + k + P i.val + ((eL i ⟨v, hv⟩).val + 1) := by
    intro i v hv
    have hvc : v ≠ c := (Finset.mem_filter.mp hv).2.1
    have hvU : v ∉ U := hL_not_U i v hv
    have hex : ∃ j : Fin k, v ∈ L j := ⟨i, hv⟩
    dsimp only [labelVal]
    rw [dif_neg hvc, dif_neg hvU, dif_pos hex]
    have hci : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hL_disj _ _ hne) (Classical.choose_spec hex) hv
    subst hci
    rfl
  have hval_lt : ∀ v : V, labelVal v < 2 * n + 1 := by
    intro v
    rcases hV_part v with rfl | ⟨i, rfl⟩ | ⟨i, hv⟩
    · rw [hval_c]; omega
    · rw [hval_u i]; have := i.isLt; omega
    · rw [hval_L i v hv]
      have hi := i.isLt
      have he := (eL i ⟨v, hv⟩).isLt
      have h1 := hP_step i
      have h2 := hP_mono (i.val + 1) k (by omega)
      omega
  have hval_inj : Function.Injective labelVal := by
    intro x y hxy
    rcases hV_part x with rfl | ⟨i, rfl⟩ | ⟨i, hxi⟩ <;>
    rcases hV_part y with rfl | ⟨j, rfl⟩ | ⟨j, hyj⟩
    · rfl
    · rw [hval_c, hval_u j] at hxy; omega
    · rw [hval_c, hval_L j y hyj] at hxy; omega
    · rw [hval_u i, hval_c] at hxy; omega
    · rw [hval_u i, hval_u j] at hxy
      exact congrArg u (Fin.ext (by omega))
    · rw [hval_u i, hval_L j y hyj] at hxy
      have := i.isLt; omega
    · rw [hval_L i x hxi, hval_c] at hxy; omega
    · rw [hval_L i x hxi, hval_u j] at hxy
      have := j.isLt; omega
    · rw [hval_L i x hxi, hval_L j y hyj] at hxy
      have h1 := hP_step i
      have h2 := hP_step j
      have h3 := (eL i ⟨x, hxi⟩).isLt
      have h4 := (eL j ⟨y, hyj⟩).isLt
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have := hP_mono (i.val + 1) j.val hlt; omega
      · have hij : i = j := Fin.ext heq
        subst hij
        have heval : (eL i ⟨x, hxi⟩).val = (eL i ⟨y, hyj⟩).val := by omega
        exact congrArg Subtype.val ((eL i).injective (Fin.ext heval))
      · have := hP_mono (j.val + 1) i.val hgt; omega
  let g : V ↪ Fin (2 * n + 1) :=
    ⟨fun v => ⟨labelVal v, hval_lt v⟩, fun x y h => hval_inj (congrArg (fun z : Fin (2 * n + 1) => z.val) h)⟩
  refine ⟨g, fun d => ?_⟩
  by_cases hdk : d.val < k
  · let i : Fin k := ⟨d.val, hdk⟩
    refine ⟨c, u i, hu_adj i, ?_⟩
    change labelVal c + (d.val + 1) = labelVal (u i)
    rw [hval_c, hval_u i]
    dsimp only [i]
    omega
  · let t : ℕ := d.val - k
    have ht_lt : t < P k := by
      have := d.isLt
      dsimp only [t]
      omega
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, hP_zero] at ht_lt
      omega
    have hex_m : ∃ m : ℕ, t < P (m + 1) ∧ m < k := by
      refine ⟨k - 1, ?_, by omega⟩
      rw [show k - 1 + 1 = k by omega]
      exact ht_lt
    let m : ℕ := Nat.find hex_m
    have hm_spec := Nat.find_spec hex_m
    let i : Fin k := ⟨m, hm_spec.2⟩
    have hi_lt : t < P (i.val + 1) := hm_spec.1
    have hi_le : P i.val ≤ t := by
      change P m ≤ t
      by_cases hm0 : m = 0
      · rw [hm0, hP_zero]; omega
      · by_contra hlt
        have hmin := Nat.find_min hex_m (show m - 1 < m by omega)
        have h1 : t < P (m - 1 + 1) := by rw [show m - 1 + 1 = m by omega]; omega
        exact hmin ⟨h1, by omega⟩
    let r : ℕ := t - P i.val
    have hr_lt : r < (L i).card := by
      have := hP_step i
      dsimp only [r]
      omega
    let w : ↥(L i) := (eL i).symm ⟨r, hr_lt⟩
    have hw_adj : T.Adj (u i) w.1 := (Finset.mem_filter.mp w.2).2.2
    have heL_w : (eL i w).val = r := by
      change (eL i ((eL i).symm ⟨r, hr_lt⟩)).val = r
      rw [(eL i).apply_symm_apply]
    refine ⟨u i, w.1, hw_adj, ?_⟩
    change labelVal (u i) + (d.val + 1) = labelVal w.1
    rw [hval_u i, hval_L i w.1 w.2, heL_w]
    dsimp only [r, t]
    omega

end OMA.RingelRad2

theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1.H1 := by
  intro V _ T hT _ hrad n _ hn
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := hrad
  obtain ⟨g, hg⟩ := OMA.RingelRad2.radius_two_rho T hT c hc n hn
  exact OMA.RingelRad2.rho_implies_ringel T n hn g hg
