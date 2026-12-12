import OMAReductions.R_opg_fractional_hadwiger_R1

/-!
# Fractional Hadwiger part (a): empty, edgeless, bipartite, and connected-component reduction

Unconditionally proves `chif G ≤ (had G : ℝ)` for:
1. Empty graphs (`chif G = 0 ≤ had G`),
2. Edgeless graphs (`chif G ≤ 1 ≤ had G`),
3. Bipartite graphs (`G.Colorable 2` with an edge: `chif G ≤ 2 ≤ had G`),
4. Connected-component decomposition via independent product weightings: if every connected
   component `C` satisfies `chif (G[C]) ≤ M`, then `chif G ≤ M`, while `had (G[C]) ≤ had G`.

Reduces `OMA.R_opg_fractional_hadwiger_R1.H2` (`chif G ≤ had G`) to connected non-bipartite
graphs split at the classical/open Hadwiger boundary:
- `H1`: connected non-bipartite graphs with `had G ≤ 6`,
- `H2`: connected non-bipartite graphs with `7 ≤ had G`.
-/

namespace OMA.R_opg_fractional_hadwiger_R1_H2_R1

open Classical OMA.S_opg_fractional_hadwiger SimpleGraph

private lemma chif_bddBelow {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddBelow {s : ℝ | ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧
      (∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I) ∧
      s = ∑ I, w I} := by
  refine ⟨0, ?_⟩
  rintro s ⟨w, hw0, _, _, rfl⟩
  exact Finset.sum_nonneg (fun I _ => hw0 I)

private lemma chif_nonempty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    {s : ℝ | ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧
      (∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I) ∧
      s = ∑ I, w I}.Nonempty := by
  let w : Finset V → ℝ := fun I => if I.card = 1 then 1 else 0
  refine ⟨∑ I, w I, w, ?_, ?_, ?_, rfl⟩
  · intro I; dsimp [w]; split_ifs <;> norm_num
  · intro I hI
    have hcard : I.card = 1 := by
      dsimp [w] at hI
      by_contra hc
      simp [hc] at hI
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    intro x hx y hy hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hne
  · intro v
    have hmem : ({v} : Finset V) ∈ Finset.univ.filter (fun I : Finset V => v ∈ I) := by simp
    have hge : w {v} ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I :=
      Finset.single_le_sum (fun I _ => by dsimp [w]; split_ifs <;> norm_num) hmem
    have hwv : w {v} = 1 := by simp [w]
    linarith

private lemma chif_le_of_valid {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℝ) (hw0 : ∀ I, 0 ≤ w I)
    (hwind : ∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V))
    (hwcov : ∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I) :
    chif G ≤ ∑ I, w I :=
  csInf_le (chif_bddBelow G) ⟨w, hw0, hwind, hwcov, rfl⟩

private lemma had_bddAbove {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddAbove {t : ℕ | ∃ f : Fin t → Finset V, (∀ i, IsConn G (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (f i) (f j) ∧ ∃ x ∈ f i, ∃ y ∈ f j, G.Adj x y} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro t ⟨f, hconn, hdisj⟩
  have hne : ∀ i : Fin t, (f i).Nonempty := by
    intro i
    obtain ⟨⟨x, hx⟩⟩ := (hconn i).nonempty
    exact ⟨x, hx⟩
  have hcard_ge : ∀ i : Fin t, 1 ≤ (f i).card := fun i => Finset.card_pos.mpr (hne i)
  have hsum : t ≤ ∑ i : Fin t, (f i).card := by
    calc t = ∑ _i : Fin t, 1 := by simp
      _ ≤ ∑ i : Fin t, (f i).card := Finset.sum_le_sum (fun i _ => hcard_ge i)
  have hbi : (Finset.univ.biUnion f).card = ∑ i : Fin t, (f i).card :=
    Finset.card_biUnion (fun i _ j _ hij => (hdisj i j hij).1)
  have hle : (Finset.univ.biUnion f).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private lemma le_had_of_minor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : ℕ) (f : Fin t → Finset V) (hconn : ∀ i, IsConn G (f i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (f i) (f j) ∧ ∃ x ∈ f i, ∃ y ∈ f j, G.Adj x y) :
    t ≤ had G :=
  le_csSup (had_bddAbove G) ⟨f, hconn, hdisj⟩

private lemma one_le_had_of_nonempty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) : 1 ≤ had G := by
  refine le_had_of_minor G 1 (fun _ => {v}) ?_ ?_
  · intro _
    have : Nonempty ({x : V // x ∈ ({v} : Finset V)}) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : a.1 = v := Finset.mem_singleton.mp a.2
    have hb : b.1 = v := Finset.mem_singleton.mp b.2
    have : a = b := Subtype.ext (ha.trans hb.symm)
    subst this
    exact Reachable.refl _
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

private lemma two_le_had_of_adj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) : 2 ≤ had G := by
  refine le_had_of_minor G 2 (fun i => if i = 0 then {u} else {v}) ?_ ?_
  · intro i
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      have : Nonempty ({x : V // x ∈ ({u} : Finset V)}) := ⟨⟨u, Finset.mem_singleton_self u⟩⟩
      refine ⟨fun a b => ?_⟩
      have : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)
      subst this; exact Reachable.refl _
    · simp only [if_neg hi]
      have : Nonempty ({x : V // x ∈ ({v} : Finset V)}) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
      refine ⟨fun a b => ?_⟩
      have : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)
      subst this; exact Reachable.refl _
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine ⟨Finset.disjoint_singleton.mpr huv.ne, u, Finset.mem_singleton_self u, v, Finset.mem_singleton_self v, huv⟩
    · refine ⟨Finset.disjoint_singleton.mpr huv.ne.symm, v, Finset.mem_singleton_self v, u, Finset.mem_singleton_self u, huv.symm⟩
    · exact absurd rfl hij

private lemma had_induce_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Set V) [Fintype P] [DecidableEq P] :
    had (G.induce P) ≤ had G := by
  unfold had
  apply csSup_le_csSup (had_bddAbove G)
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · rintro t ⟨f, hconn, hdisj⟩
    let g : Fin t → Finset V := fun i => (f i).map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨g, ?_, ?_⟩
    · intro i
      have : Nonempty ({x : V // x ∈ (g i : Set V)}) := by
        obtain ⟨⟨a, ha⟩⟩ := (hconn i).nonempty
        exact ⟨⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp x.2
      obtain ⟨b, hb, hby⟩ := Finset.mem_map.mp y.2
      obtain ⟨w⟩ := (hconn i).preconnected ⟨a, ha⟩ ⟨b, hb⟩
      have hlift : ∀ {p q : {z : P // z ∈ (f i : Set P)}} (u : ((G.induce P).induce (f i : Set P)).Walk p q),
          (G.induce (g i : Set V)).Reachable
            ⟨p.1.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩
            ⟨q.1.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩ := by
        intro p q u
        induction u with
        | nil => exact Reachable.refl _
        | @cons r s t hrs _ ih =>
          have hrs' : (G.induce (g i : Set V)).Adj
              ⟨r.1.1, Finset.mem_map.mpr ⟨r.1, r.2, rfl⟩⟩
              ⟨s.1.1, Finset.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩ := hrs
          exact hrs'.reachable.trans ih
      have hx' : x = ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩ := Subtype.ext hax.symm
      have hy' : y = ⟨b.1, Finset.mem_map.mpr ⟨b, hb, rfl⟩⟩ := Subtype.ext hby.symm
      rw [hx', hy']
      exact hlift w
    · intro i j hij
      rcases hdisj i j hij with ⟨hd, x, hx, y, hy, hadj⟩
      refine ⟨?_, x.1, Finset.mem_map.mpr ⟨x, hx, rfl⟩, y.1, Finset.mem_map.mpr ⟨y, hy, rfl⟩, hadj⟩
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz1
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hz2
      have hab : b = a := Subtype.ext hba
      exact Finset.disjoint_left.mp hd ha (hab ▸ hb)

private lemma chif_le_one_of_edgeless {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hedg : ∀ u v : V, ¬ G.Adj u v) : chif G ≤ 1 := by
  let w : Finset V → ℝ := fun I => if I = Finset.univ then 1 else 0
  have hsum : ∑ I : Finset V, w I = 1 := by simp [w]
  rw [← hsum]
  refine chif_le_of_valid G w ?_ ?_ ?_
  · intro I; dsimp [w]; split_ifs <;> norm_num
  · intro I _ x _ y _ _
    exact hedg x y
  · intro v
    have hmem : (Finset.univ : Finset V) ∈ Finset.univ.filter (fun I : Finset V => v ∈ I) := by simp
    have hge : w Finset.univ ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I :=
      Finset.single_le_sum (fun I _ => by dsimp [w]; split_ifs <;> norm_num) hmem
    have hw1 : w Finset.univ = 1 := by simp [w]
    linarith

private lemma chif_le_two_of_colorable_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2 : G.Colorable 2) : chif G ≤ 2 := by
  obtain ⟨c⟩ := h2
  let I0 : Finset V := Finset.univ.filter (fun v => c v = 0)
  let I1 : Finset V := Finset.univ.filter (fun v => c v = 1)
  let w : Finset V → ℝ := fun I => (if I = I0 then 1 else 0) + (if I = I1 then 1 else 0)
  have hsum : ∑ I : Finset V, w I = 2 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [← hsum]
  refine chif_le_of_valid G w ?_ ?_ ?_
  · intro I; dsimp [w]; split_ifs <;> norm_num
  · intro I hI x hx y hy _ hadj
    have hcases : I = I0 ∨ I = I1 := by
      by_contra h
      push Not at h
      simp [w, h.1, h.2] at hI
    rcases hcases with rfl | rfl
    · have hx0 : c x = 0 := (Finset.mem_filter.mp hx).2
      have hy0 : c y = 0 := (Finset.mem_filter.mp hy).2
      exact c.valid hadj (hx0.trans hy0.symm)
    · have hx1 : c x = 1 := (Finset.mem_filter.mp hx).2
      have hy1 : c y = 1 := (Finset.mem_filter.mp hy).2
      exact c.valid hadj (hx1.trans hy1.symm)
  · intro v
    have hcv : c v = 0 ∨ c v = 1 := by
      have := (c v).isLt
      omega
    rcases hcv with h0 | h1
    · have hmem : I0 ∈ Finset.univ.filter (fun I : Finset V => v ∈ I) := by
        simp [I0, h0]
      have hge : w I0 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I :=
        Finset.single_le_sum (fun I _ => by dsimp [w]; split_ifs <;> norm_num) hmem
      have hw0 : 1 ≤ w I0 := by dsimp [w]; rw [if_pos rfl]; split_ifs <;> norm_num
      linarith
    · have hmem : I1 ∈ Finset.univ.filter (fun I : Finset V => v ∈ I) := by
        simp [I1, h1]
      have hge : w I1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I :=
        Finset.single_le_sum (fun I _ => by dsimp [w]; split_ifs <;> norm_num) hmem
      have hw1 : 1 ≤ w I1 := by dsimp [w]; rw [if_pos rfl]; split_ifs <;> norm_num
      linarith

private lemma chif_le_of_components {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (M : ℝ) (hM : 0 ≤ M)
    (hcomp : ∀ C : G.ConnectedComponent,
      chif (G.induce {v : V | G.connectedComponentMk v = C}) ≤ M) :
    chif G ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let T : ℝ := M + ε
  have hTpos : 0 < T := by linarith
  have hex : ∀ C : G.ConnectedComponent,
      ∃ p : Finset {v : V | G.connectedComponentMk v = C} → ℝ,
        (∀ I, 0 ≤ p I) ∧
        (∀ I, p I ≠ 0 → (G.induce {v : V | G.connectedComponentMk v = C}).IsIndepSet (I : Set _)) ∧
        (∑ I, p I = 1) ∧
        (∀ v : {v : V | G.connectedComponentMk v = C},
          1 / T ≤ ∑ I ∈ Finset.univ.filter (fun I => v ∈ I), p I) := by
    intro C
    let GC := G.induce {v : V | G.connectedComponentMk v = C}
    have hlt : chif GC < T := lt_of_le_of_lt (hcomp C) (by linarith)
    obtain ⟨s, ⟨w, hw0, hwind, hwcov, rfl⟩, hs_lt⟩ := exists_lt_of_csInf_lt (chif_nonempty GC) hlt
    let pad : ℝ := T - ∑ I, w I
    have hpad_pos : 0 ≤ pad := by linarith
    let w' : Finset {v : V | G.connectedComponentMk v = C} → ℝ :=
      fun I => w I + if I = ∅ then pad else 0
    have hw'_sum : ∑ I, w' I = T := by
      simp only [w', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pad]
      ring
    refine ⟨fun I => w' I / T, ?_, ?_, ?_, ?_⟩
    · intro I
      apply div_nonneg _ hTpos.le
      have : 0 ≤ (if I = ∅ then pad else 0) := by split_ifs <;> linarith
      linarith [hw0 I]
    · intro I hI
      by_cases hIe : I = ∅
      · subst hIe
        intro x hx; simp at hx
      · have hwI : w I ≠ 0 := by
          intro h0
          apply hI
          simp [w', hIe, h0]
        exact hwind I hwI
    · rw [← Finset.sum_div, hw'_sum, div_self hTpos.ne']
    · intro v
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hTpos.le
      calc (1 : ℝ) ≤ ∑ I ∈ Finset.univ.filter (fun I => v ∈ I), w I := hwcov v
        _ ≤ ∑ I ∈ Finset.univ.filter (fun I => v ∈ I), w' I := by
            refine Finset.sum_le_sum fun I _ => ?_
            have : 0 ≤ (if I = ∅ then pad else 0) := by split_ifs <;> linarith
            dsimp [w']; linarith
  choose p hp0 hpind hpsum hpcov using hex
  let assemble : (∀ C : G.ConnectedComponent, Finset {v : V | G.connectedComponentMk v = C}) → Finset V :=
    fun f => Finset.univ.biUnion (fun C => (f C).map ⟨Subtype.val, Subtype.val_injective⟩)
  let W : Finset V → ℝ := fun J =>
    T * ∑ f ∈ Finset.univ.filter (fun f => assemble f = J), ∏ C : G.ConnectedComponent, p C (f C)
  have hWsum : ∑ J : Finset V, W J = T := by
    have h1 : ∑ J : Finset V, W J =
        T * ∑ J : Finset V, ∑ f ∈ Finset.univ.filter (fun f => assemble f = J),
          ∏ C : G.ConnectedComponent, p C (f C) := by
      rw [Finset.mul_sum]
    rw [h1]
    have hfib : ∑ J : Finset V, ∑ f ∈ Finset.univ.filter (fun f => assemble f = J),
        ∏ C : G.ConnectedComponent, p C (f C) =
        ∑ f : (∀ C : G.ConnectedComponent, Finset {v : V | G.connectedComponentMk v = C}),
          ∏ C : G.ConnectedComponent, p C (f C) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := assemble) (fun _ _ => Finset.mem_univ _)]
    rw [hfib, ← Fintype.prod_sum]
    simp [hpsum]
  change chif G ≤ T
  rw [← hWsum]
  refine chif_le_of_valid G W ?_ ?_ ?_
  · intro J
    apply mul_nonneg hTpos.le
    exact Finset.sum_nonneg (fun f _ => Finset.prod_nonneg (fun C _ => hp0 C (f C)))
  · intro J hJ
    have hex_f : ∃ f, assemble f = J ∧ ∏ C : G.ConnectedComponent, p C (f C) ≠ 0 := by
      by_contra h
      push Not at h
      apply hJ
      dsimp [W]
      have hzero : ∑ f ∈ Finset.univ.filter (fun f => assemble f = J),
          ∏ C : G.ConnectedComponent, p C (f C) = 0 :=
        Finset.sum_eq_zero (fun f hf => h f (Finset.mem_filter.mp hf).2)
      rw [hzero, mul_zero]
    rcases hex_f with ⟨f, rfl, hprod⟩
    intro x hx y hy hne hadj
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx hy
    rcases hx with ⟨Cx, _, hx'⟩
    rcases hy with ⟨Cy, _, hy'⟩
    obtain ⟨ax, hax, rfl⟩ := Finset.mem_map.mp hx'
    obtain ⟨ay, hay, rfl⟩ := Finset.mem_map.mp hy'
    have hCeq : Cx = Cy :=
      ax.2.symm.trans ((ConnectedComponent.sound hadj.reachable).trans ay.2)
    subst hCeq
    have hpne : p Cx (f Cx) ≠ 0 := by
      intro h0
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ Cx) h0)
    have hind := hpind Cx (f Cx) hpne
    exact hind hax hay (fun h => hne (congrArg Subtype.val h)) hadj
  · intro v
    let C0 := G.connectedComponentMk v
    let v0 : {u : V | G.connectedComponentMk u = C0} := ⟨v, rfl⟩
    have hmem_iff : ∀ f : (∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C}),
        v ∈ assemble f ↔ v0 ∈ f C0 := by
      intro f
      simp only [assemble, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨C, a, ha, hav⟩
        have hCC0 : C = C0 := a.2.symm.trans (by rw [hav])
        subst hCC0
        have : a = v0 := Subtype.ext hav
        rwa [← this]
      · intro hv0
        exact ⟨C0, v0, hv0, rfl⟩
    have hsum_v : ∑ J ∈ Finset.univ.filter (fun J : Finset V => v ∈ J), W J =
        T * ∑ f ∈ Finset.univ.filter (fun f : (∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C}) => v0 ∈ f C0),
          ∏ C : G.ConnectedComponent, p C (f C) := by
      dsimp [W]
      rw [← Finset.mul_sum]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun f : (∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C}) => v ∈ assemble f))
        (t := Finset.univ.filter (fun J : Finset V => v ∈ J)) (g := assemble)
        (f := fun f => ∏ C : G.ConnectedComponent, p C (f C))
        (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)
      have hfilt : Finset.univ.filter (fun f : (∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C}) => v ∈ assemble f) =
          Finset.univ.filter (fun f : (∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C}) => v0 ∈ f C0) := by
        ext f; simp [hmem_iff]
      rw [← hfilt, ← hfib]
      refine Finset.sum_congr rfl fun J hJ => ?_
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨(Finset.mem_filter.mp hJ).2, rfl⟩
      · rintro ⟨_, h⟩; exact h
    rw [hsum_v]
    have hfactor : ∑ f ∈ Finset.univ.filter (fun f : (∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C}) => v0 ∈ f C0),
        ∏ C : G.ConnectedComponent, p C (f C) =
        ∑ I ∈ Finset.univ.filter (fun I => v0 ∈ I), p C0 I := by
      let q : ∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C} → ℝ :=
        fun C I => if hC : C = C0 then (if v0 ∈ hC ▸ I then p C I else 0) else p C I
      have hq_prod : ∀ f : (∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C}),
          (∏ C : G.ConnectedComponent, q C (f C)) =
            if v0 ∈ f C0 then ∏ C : G.ConnectedComponent, p C (f C) else 0 := by
        intro f
        by_cases hv : v0 ∈ f C0
        · rw [if_pos hv]
          refine Finset.prod_congr rfl fun C _ => ?_
          by_cases hC : C = C0
          · subst hC; simp [q, hv]
          · simp [q, hC]
        · rw [if_neg hv]
          refine Finset.prod_eq_zero (Finset.mem_univ C0) ?_
          simp [q, hv]
      have hleft : ∑ f ∈ Finset.univ.filter (fun f : (∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C}) => v0 ∈ f C0),
          ∏ C : G.ConnectedComponent, p C (f C) =
          ∑ f : (∀ C : G.ConnectedComponent, Finset {u : V | G.connectedComponentMk u = C}),
            ∏ C : G.ConnectedComponent, q C (f C) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun f _ => (hq_prod f).symm)
      rw [hleft, ← Fintype.prod_sum]
      have hq_sum : ∀ C : G.ConnectedComponent, C ≠ C0 → ∑ I, q C I = 1 := by
        intro C hC
        have : ∀ I, q C I = p C I := fun I => by simp [q, hC]
        simp_rw [this]
        exact hpsum C
      rw [Finset.prod_eq_single C0 (fun C _ hC => hq_sum C hC) (fun h => absurd (Finset.mem_univ C0) h)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp [q]
    rw [hfactor]
    have hcov := hpcov C0 v0
    have := mul_le_mul_of_nonneg_left hcov hTpos.le
    rwa [mul_one_div_cancel hTpos.ne'] at this

private lemma induce_component_connected {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce {v : V | G.connectedComponentMk v = C}).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  have : Nonempty {v : V | G.connectedComponentMk v = C} := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (a.2.trans b.2.symm)
  suffices ∀ {x y : V} (w : G.Walk x y) (hx : G.connectedComponentMk x = C)
      (hy : G.connectedComponentMk y = C),
      (G.induce {v : V | G.connectedComponentMk v = C}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from this p a.2 b.2
  intro x y w
  induction w with
  | nil => intro hx _; exact Reachable.refl _
  | @cons u v w huv p ih =>
    intro hu hw
    have hv : G.connectedComponentMk v = C :=
      (ConnectedComponent.sound huv.reachable).symm.trans hu
    have huv' : (G.induce {v : V | G.connectedComponentMk v = C}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    exact huv'.reachable.trans (ih hv hw)

/-- Fractional Hadwiger part (a) for connected non-bipartite graphs with `had G ≤ 6`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → ¬ G.Colorable 2 → had G ≤ 6 → chif G ≤ (had G : ℝ)

/-- Fractional Hadwiger part (a) for connected non-bipartite graphs with `7 ≤ had G`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → ¬ G.Colorable 2 → 7 ≤ had G → chif G ≤ (had G : ℝ)

theorem main : H1 → H2 → OMA.R_opg_fractional_hadwiger_R1.H2 := by
  intro h1 h2 V _ _ G
  by_cases hV : IsEmpty V
  · have hchif : chif G ≤ 0 := by
      have h0 : ∑ _I : Finset V, (0 : ℝ) = 0 := by simp
      rw [← h0]
      refine chif_le_of_valid G (fun _ => 0) (fun _ => le_refl 0) (fun _ h => absurd rfl h) (fun v => hV.elim v)
    exact hchif.trans (Nat.cast_nonneg _)
  · refine chif_le_of_components G (had G : ℝ) (Nat.cast_nonneg _) ?_
    intro C
    let GC := G.induce {v : V | G.connectedComponentMk v = C}
    have hhadC : (had GC : ℝ) ≤ (had G : ℝ) := Nat.cast_le.mpr (had_induce_le G _)
    have hconn : GC.Connected := induce_component_connected G C
    by_cases hedg : ∀ u v, ¬ GC.Adj u v
    · obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
      have h1_had : (1 : ℝ) ≤ (had G : ℝ) := by exact_mod_cast one_le_had_of_nonempty G v₀
      exact (chif_le_one_of_edgeless GC hedg).trans h1_had
    · push Not at hedg
      rcases hedg with ⟨u, v, huv⟩
      by_cases hbip : GC.Colorable 2
      · have h2_had : (2 : ℝ) ≤ (had G : ℝ) :=
          (Nat.cast_le.mpr (two_le_had_of_adj GC huv)).trans hhadC
        exact (chif_le_two_of_colorable_two GC hbip).trans h2_had
      · by_cases h6 : had GC ≤ 6
        · exact (h1 _ GC hconn hbip h6).trans hhadC
        · exact (h2 _ GC hconn hbip (by omega)).trans hhadC

end OMA.R_opg_fractional_hadwiger_R1_H2_R1
