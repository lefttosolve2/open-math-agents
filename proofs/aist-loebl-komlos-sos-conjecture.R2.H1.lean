import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R2

-- Step aist-loebl-komlos-sos-conjecture.R2.H1
-- Loebl-Komlos-Sos conjecture for all trees of diameter <= 5:
-- Combines Barr-Johansson / Sun (diameter <= 4) and Piguet-Stein (2008, EJC 15 R106, diameter = 5).

-- Step aist-loebl-komlos-sos-conjecture.R3.H1
-- Barr-Johansson / Sun: Loebl-Komlos-Sos conjecture for trees of diameter <= 4.

namespace LKS_Diam4

open SimpleGraph Finset

section TreeCenter

variable {V : Type*} {T : SimpleGraph V}

private lemma isPath_length_eq_dist [DecidableEq V] (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hqp : q.bypass.IsPath := q.bypass_isPath
  have heq : p = q.bypass := (hT.existsUnique_path u v).unique hp hqp
  have hle1 : p.length ≤ T.dist u v := by
    rw [heq, ← hq]
    exact q.length_bypass_le_length
  have hle2 : T.dist u v ≤ p.length := SimpleGraph.dist_le p
  omega

private lemma support_head? {u v : V} (p : T.Walk u v) : p.support.head? = some u := by
  cases p <;> rfl

private lemma walk_cons_snd_eq {u a b v : V} {ha : T.Adj u a} {hb : T.Adj u b}
    {p : T.Walk a v} {q : T.Walk b v}
    (h : (Walk.cons ha p : T.Walk u v) = Walk.cons hb q) : a = b := by
  have hs := congrArg Walk.support h
  simp only [Walk.support_cons, List.cons.injEq] at hs
  have h1 := congrArg List.head? hs.2
  rw [support_head?, support_head?] at h1
  exact Option.some.inj h1

private lemma not_mem_support_of_first_ne [DecidableEq V] (hT : T.IsTree)
    {u a b w x : V}
    {ha : T.Adj u a} {p' : T.Walk a b} (hp : (Walk.cons ha p').IsPath)
    {hx : T.Adj u x} {q' : T.Walk x w} (hq : (Walk.cons hx q').IsPath)
    (hxa : x ≠ a) (hbu : b ≠ u) : b ∉ (Walk.cons hx q').support := by
  intro hb
  have htu_path : ((Walk.cons hx q').takeUntil b hb).IsPath := hq.takeUntil hb
  have heq : (Walk.cons hx q').takeUntil b hb = Walk.cons ha p' :=
    (hT.existsUnique_path u b).unique htu_path hp
  have hb' : b ∈ q'.support := by
    simp only [Walk.support_cons, List.mem_cons] at hb
    exact hb.resolve_left hbu
  have hcons : (Walk.cons hx q').takeUntil b hb = Walk.cons hx (q'.takeUntil b hb') := by
    simp [Walk.takeUntil, hbu.symm]
  rw [hcons] at heq
  exact hxa (walk_cons_snd_eq heq)

private lemma exists_center_dist_le_two {k : ℕ} (T : SimpleGraph (Fin (k + 1)))
    (hT : T.IsTree) (hdiam : T.diam ≤ 4) :
    ∃ r : Fin (k + 1), ∀ v : Fin (k + 1), T.dist r v ≤ 2 := by
  have : Nonempty (Fin (k + 1)) := ⟨⟨0, Nat.succ_pos k⟩⟩
  have hediam : T.ediam ≠ ⊤ := (T.connected_iff_ediam_ne_top).1 hT.connected
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := T)
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u v
  have hplen : p.length = T.diam := (isPath_length_eq_dist hT p hp).trans huv
  have hlen_le : p.length ≤ 4 := by omega
  by_cases hle2 : p.length ≤ 2
  · refine ⟨u, fun w => ?_⟩
    have := SimpleGraph.dist_le_diam hediam (u := u) (v := w)
    omega
  · match p with
    | .nil => simp at hle2
    | .cons _ .nil => simp at hle2
    | .cons _ (.cons _ .nil) => simp at hle2
    | .cons (v := v1) h01 (.cons (v := v2) h12 (.cons h23 .nil)) =>
      have hdiam3 : T.diam = 3 := by simp at hplen; omega
      have hp_nd : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))).support.Nodup :=
        hp.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hp_nd
      obtain ⟨⟨hu1, hu2, huv_ne⟩, ⟨h12_ne, h1v_ne⟩, h2v_ne, _⟩ := hp_nd
      refine ⟨v1, fun w => ?_⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨q, hq, _⟩ := hT.existsUnique_path v1 w
      have hqlen : q.length = T.dist v1 w := isPath_length_eq_dist hT q hq
      match q with
      | .nil => simp [SimpleGraph.dist_self] at hgt
      | .cons (v := x) hx q' =>
        by_cases hxv2 : x = v2
        · have hp_u : (Walk.cons h01.symm Walk.nil).IsPath := by
            rw [Walk.cons_isPath_iff]
            exact ⟨Walk.IsPath.nil, by simp [Ne.symm hu1]⟩
          have hu_nmem : u ∉ (Walk.cons hx q').support :=
            not_mem_support_of_first_ne hT hp_u hq (by rw [hxv2]; exact Ne.symm hu2) hu1
          have hpath : (Walk.cons h01 (Walk.cons hx q')).IsPath :=
            (Walk.cons_isPath_iff _ _).2 ⟨hq, hu_nmem⟩
          have hdist : (Walk.cons h01 (Walk.cons hx q')).length = T.dist u w :=
            isPath_length_eq_dist hT _ hpath
          have hle := SimpleGraph.dist_le_diam hediam (u := u) (v := w)
          simp only [Walk.length_cons] at hdist hqlen
          omega
        · have hp_v2 : (Walk.cons h12 Walk.nil).IsPath := by
            rw [Walk.cons_isPath_iff]
            exact ⟨Walk.IsPath.nil, by simp [h12_ne]⟩
          have hv2_nmem : v2 ∉ (Walk.cons hx q').support :=
            not_mem_support_of_first_ne hT hp_v2 hq hxv2 (Ne.symm h12_ne)
          have hp_v : (Walk.cons h12 (Walk.cons h23 Walk.nil)).IsPath := by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            exact ⟨⟨Walk.IsPath.nil, by simp [h2v_ne]⟩, by simp [h12_ne, h1v_ne]⟩
          have hv_nmem : v ∉ (Walk.cons hx q').support :=
            not_mem_support_of_first_ne hT hp_v hq hxv2 (Ne.symm h1v_ne)
          have hpath1 : (Walk.cons h12.symm (Walk.cons hx q')).IsPath :=
            (Walk.cons_isPath_iff _ _).2 ⟨hq, hv2_nmem⟩
          have hv_nmem1 : v ∉ (Walk.cons h12.symm (Walk.cons hx q')).support := by
            rw [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨Ne.symm h2v_ne, hv_nmem⟩
          have hpath2 : (Walk.cons h23.symm (Walk.cons h12.symm (Walk.cons hx q'))).IsPath :=
            (Walk.cons_isPath_iff _ _).2 ⟨hpath1, hv_nmem1⟩
          have hdist := isPath_length_eq_dist hT _ hpath2
          have hle := SimpleGraph.dist_le_diam hediam (u := v) (v := w)
          simp only [Walk.length_cons] at hdist hqlen
          omega
    | .cons (v := v1) h01 (.cons (v := v2) h12 (.cons (v := v3) h23 (.cons h34 .nil))) =>
      have hdiam4 : T.diam = 4 := by simp at hplen; omega
      have hp_nd : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil)))).support.Nodup :=
        hp.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hp_nd
      obtain ⟨⟨hu1, hu2, hu3, huv_ne⟩, ⟨h12_ne, h13_ne, h1v_ne⟩, ⟨h23_ne, h2v_ne⟩, h3v_ne, _⟩ := hp_nd
      refine ⟨v2, fun w => ?_⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨q, hq, _⟩ := hT.existsUnique_path v2 w
      have hqlen : q.length = T.dist v2 w := isPath_length_eq_dist hT q hq
      match q with
      | .nil => simp [SimpleGraph.dist_self] at hgt
      | .cons (v := x) hx q' =>
        by_cases hxv1 : x ≠ v1
        · have hp_v1 : (Walk.cons h12.symm Walk.nil).IsPath := by
            rw [Walk.cons_isPath_iff]
            exact ⟨Walk.IsPath.nil, by simp [Ne.symm h12_ne]⟩
          have hv1_nmem : v1 ∉ (Walk.cons hx q').support :=
            not_mem_support_of_first_ne hT hp_v1 hq hxv1 h12_ne
          have hp_u : (Walk.cons h12.symm (Walk.cons h01.symm Walk.nil)).IsPath := by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            exact ⟨⟨Walk.IsPath.nil, by simp [Ne.symm hu1]⟩, by simp [Ne.symm h12_ne, Ne.symm hu2]⟩
          have hu_nmem : u ∉ (Walk.cons hx q').support :=
            not_mem_support_of_first_ne hT hp_u hq hxv1 hu2
          have hpath1 : (Walk.cons h12 (Walk.cons hx q')).IsPath :=
            (Walk.cons_isPath_iff _ _).2 ⟨hq, hv1_nmem⟩
          have hu_nmem1 : u ∉ (Walk.cons h12 (Walk.cons hx q')).support := by
            rw [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨hu1, hu_nmem⟩
          have hpath2 : (Walk.cons h01 (Walk.cons h12 (Walk.cons hx q'))).IsPath :=
            (Walk.cons_isPath_iff _ _).2 ⟨hpath1, hu_nmem1⟩
          have hdist := isPath_length_eq_dist hT _ hpath2
          have hle := SimpleGraph.dist_le_diam hediam (u := u) (v := w)
          simp only [Walk.length_cons] at hdist hqlen
          omega
        · push Not at hxv1
          have hxv3 : x ≠ v3 := by rw [hxv1]; exact h13_ne
          have hp_v3 : (Walk.cons h23 Walk.nil).IsPath := by
            rw [Walk.cons_isPath_iff]
            exact ⟨Walk.IsPath.nil, by simp [h23_ne]⟩
          have hv3_nmem : v3 ∉ (Walk.cons hx q').support :=
            not_mem_support_of_first_ne hT hp_v3 hq hxv3 (Ne.symm h23_ne)
          have hp_v : (Walk.cons h23 (Walk.cons h34 Walk.nil)).IsPath := by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            exact ⟨⟨Walk.IsPath.nil, by simp [h3v_ne]⟩, by simp [h23_ne, h2v_ne]⟩
          have hv_nmem : v ∉ (Walk.cons hx q').support :=
            not_mem_support_of_first_ne hT hp_v hq hxv3 (Ne.symm h2v_ne)
          have hpath1 : (Walk.cons h23.symm (Walk.cons hx q')).IsPath :=
            (Walk.cons_isPath_iff _ _).2 ⟨hq, hv3_nmem⟩
          have hv_nmem1 : v ∉ (Walk.cons h23.symm (Walk.cons hx q')).support := by
            rw [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨Ne.symm h3v_ne, hv_nmem⟩
          have hpath2 : (Walk.cons h34.symm (Walk.cons h23.symm (Walk.cons hx q'))).IsPath :=
            (Walk.cons_isPath_iff _ _).2 ⟨hpath1, hv_nmem1⟩
          have hdist := isPath_length_eq_dist hT _ hpath2
          have hle := SimpleGraph.dist_le_diam hediam (u := v) (v := w)
          simp only [Walk.length_cons] at hdist hqlen
          omega
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hlen_le; omega

end TreeCenter

section DoubleCount

private lemma exists_good_center {n k m t : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hL : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (hm : 1 ≤ m) (htm : t ≤ m) (hmt : m + t ≤ k) :
    ∃ x : Fin n, m ≤ G.degree x ∧
      t ≤ (G.neighborFinset x ∩ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v)).card := by
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hL' : n ≤ 2 * L.card := hL
  have hLpos : 0 < L.card := by omega
  by_cases ht0 : t = 0
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp hLpos
    have hxdeg : k ≤ G.degree x := (Finset.mem_filter.mp hx).2
    exact ⟨x, by omega, by omega⟩
  · have ht1 : 1 ≤ t := by omega
    by_contra hall
    push Not at hall
    let S : Finset (Fin n) := Finset.univ \ L
    have hSL_disj : Disjoint L S := Finset.disjoint_sdiff
    have hSL_union : L ∪ S = Finset.univ := by
      ext v; simp [S]
    have hScard : S.card ≤ L.card := by
      have hsum : L.card + S.card = n := by
        rw [← Finset.card_union_of_disjoint hSL_disj, hSL_union, Finset.card_univ, Fintype.card_fin]
      omega
    have hdc : ∑ x : Fin n, (G.neighborFinset x ∩ L).card = ∑ v ∈ L, G.degree v := by
      calc ∑ x : Fin n, (G.neighborFinset x ∩ L).card
          = ∑ x : Fin n, ∑ v ∈ L, if G.Adj x v then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1
              ext v
              simp [SimpleGraph.mem_neighborFinset, and_comm]
        _ = ∑ v ∈ L, ∑ x : Fin n, if G.Adj x v then 1 else 0 := Finset.sum_comm
        _ = ∑ v ∈ L, G.degree v := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
              congr 1
              ext x
              simp [SimpleGraph.mem_neighborFinset, adj_comm]
    have hlow : L.card * k ≤ ∑ v ∈ L, G.degree v := by
      calc L.card * k = ∑ _v ∈ L, k := by simp
        _ ≤ ∑ v ∈ L, G.degree v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    have hupL : ∑ x ∈ L, (G.neighborFinset x ∩ L).card ≤ L.card * (t - 1) := by
      calc ∑ x ∈ L, (G.neighborFinset x ∩ L).card
          ≤ ∑ _x ∈ L, (t - 1) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxdeg : k ≤ G.degree x := (Finset.mem_filter.mp hx).2
              have hlt : (G.neighborFinset x ∩ L).card < t := hall x (by omega)
              omega
        _ = L.card * (t - 1) := by simp
    have hupS : ∑ x ∈ S, (G.neighborFinset x ∩ L).card ≤ S.card * (m - 1) := by
      calc ∑ x ∈ S, (G.neighborFinset x ∩ L).card
          ≤ ∑ _x ∈ S, (m - 1) := by
              refine Finset.sum_le_sum fun x _ => ?_
              by_cases hxm : m ≤ G.degree x
              · have hlt : (G.neighborFinset x ∩ L).card < t := hall x hxm; omega
              · have hle : (G.neighborFinset x ∩ L).card ≤ G.degree x := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]
                  exact Finset.card_le_card Finset.inter_subset_left
                omega
        _ = S.card * (m - 1) := by simp
    have hup : ∑ x : Fin n, (G.neighborFinset x ∩ L).card ≤ L.card * (t - 1) + L.card * (m - 1) := by
      rw [← hSL_union, Finset.sum_union hSL_disj]
      have hSm : S.card * (m - 1) ≤ L.card * (m - 1) := Nat.mul_le_mul_right (m - 1) hScard
      omega
    have hcomb : L.card * k ≤ L.card * (t - 1 + (m - 1)) := by
      rw [Nat.mul_add]
      omega
    have hkle : k ≤ t - 1 + (m - 1) := Nat.le_of_mul_le_mul_left hcomb hLpos
    omega

end DoubleCount

section Embedding

private lemma exists_inj_map_finset {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (A : Finset α) (B : Finset β) (hcard : A.card ≤ B.card) :
    ∃ f : α → β, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hcard
    have hBpos : 0 < B.card := by omega
    obtain ⟨b, hbB⟩ := Finset.card_pos.mp hBpos
    have hcard' : s.card ≤ (B.erase b).card := by
      rw [Finset.card_erase_of_mem hbB]
      omega
    obtain ⟨f, hfB, hfinj⟩ := ih (B.erase b) hcard'
    refine ⟨Function.update f a b, ?_, ?_⟩
    · intro x hx
      by_cases hxa : x = a
      · subst hxa; simp [hbB]
      · have hxs : x ∈ s := (Finset.mem_insert.mp hx).resolve_left hxa
        rw [Function.update_of_ne hxa]
        exact Finset.erase_subset b B (hfB x hxs)
    · intro x hx y hy hxy
      have hx' := Finset.mem_insert.mp hx
      have hy' := Finset.mem_insert.mp hy
      by_cases hxa : x = a
      · by_cases hya : y = a
        · rw [hxa, hya]
        · have hys : y ∈ s := hy'.resolve_left hya
          rw [hxa, Function.update_self, Function.update_of_ne hya] at hxy
          exact absurd hxy.symm (Finset.mem_erase.mp (hfB y hys)).1
      · by_cases hya : y = a
        · have hxs : x ∈ s := hx'.resolve_left hxa
          rw [hya, Function.update_self, Function.update_of_ne hxa] at hxy
          exact absurd hxy (Finset.mem_erase.mp (hfB x hxs)).1
        · have hxs : x ∈ s := hx'.resolve_left hxa
          have hys : y ∈ s := hy'.resolve_left hya
          rw [Function.update_of_ne hxa, Function.update_of_ne hya] at hxy
          exact hfinj hxs hys hxy

theorem lks_diam_le_four : ∀ (n k : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card → ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.diam ≤ 4 → Nonempty (T.Copy G) := by
  classical
  intro n k hn G hdecG hL T hT hdiam
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨⟨⟨fun _ => ⟨0, by omega⟩, fun {a b} hab => ?_⟩, fun a b _ => Fin.ext (by omega)⟩⟩
    exact absurd (Fin.ext (by omega) : a = b) (T.ne_of_adj hab)
  have hk1 : 1 ≤ k := by omega
  obtain ⟨r, hr_dist⟩ := exists_center_dist_le_two T hT hdiam
  let C : Finset (Fin (k + 1)) := T.neighborFinset r
  let D : Finset (Fin (k + 1)) := Finset.univ \ insert r C
  have hr_nmem_C : r ∉ C := by simp [C, SimpleGraph.mem_neighborFinset]
  have hCD_disj : Disjoint (insert r C) D := Finset.disjoint_sdiff
  have hCD_union : insert r C ∪ D = Finset.univ := by
    ext v; simp [D]
  -- Every vertex in D has a neighbor in C
  have hex_par : ∀ v ∈ D, ∃ c ∈ C, T.Adj c v := by
    intro v hv
    have hv' : v ∉ insert r C := (Finset.mem_sdiff.mp hv).2
    have hvr : v ≠ r := fun h => hv' (Finset.mem_insert.mpr (Or.inl h))
    have hvC : v ∉ C := fun h => hv' (Finset.mem_insert.mpr (Or.inr h))
    have hnadj : ¬ T.Adj r v := by simpa [C, SimpleGraph.mem_neighborFinset] using hvC
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path r v
    have hplen : p.length ≤ 2 := by
      rw [isPath_length_eq_dist hT p hp]
      exact hr_dist v
    match p with
    | .nil => exact absurd rfl hvr
    | .cons h1 .nil => exact absurd h1 hnadj
    | .cons (v := c) h1 (.cons h2 .nil) =>
      exact ⟨c, (SimpleGraph.mem_neighborFinset T r c).2 h1, h2⟩
    | .cons _ (.cons _ (.cons _ _)) => simp at hplen
  let parent : Fin (k + 1) → Fin (k + 1) := fun v =>
    if hv : v ∈ D then (hex_par v hv).choose else r
  have hpar_mem : ∀ v ∈ D, parent v ∈ C := fun v hv => by
    simp only [parent, dif_pos hv]
    exact (hex_par v hv).choose_spec.1
  have hpar_adj : ∀ v ∈ D, T.Adj (parent v) v := fun v hv => by
    simp only [parent, dif_pos hv]
    exact (hex_par v hv).choose_spec.2
  have hpar_uniq : ∀ v ∈ D, ∀ c ∈ C, T.Adj c v → c = parent v := by
    intro v hv c hc hcv
    have hv' : v ∉ insert r C := (Finset.mem_sdiff.mp hv).2
    have hvr : v ≠ r := fun h => hv' (Finset.mem_insert.mpr (Or.inl h))
    have hrc : T.Adj r c := (SimpleGraph.mem_neighborFinset T r c).1 hc
    have hrp : T.Adj r (parent v) := (SimpleGraph.mem_neighborFinset T r _).1 (hpar_mem v hv)
    have hpv : T.Adj (parent v) v := hpar_adj v hv
    have hp1 : (Walk.cons hrc (Walk.cons hcv Walk.nil)).IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      exact ⟨⟨Walk.IsPath.nil, by simp [T.ne_of_adj hcv]⟩,
        by simp [T.ne_of_adj hrc, hvr.symm]⟩
    have hp2 : (Walk.cons hrp (Walk.cons hpv Walk.nil)).IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      exact ⟨⟨Walk.IsPath.nil, by simp [T.ne_of_adj hpv]⟩,
        by simp [T.ne_of_adj hrp, hvr.symm]⟩
    have heq := (hT.existsUnique_path r v).unique hp1 hp2
    exact walk_cons_snd_eq heq
  -- No edges within C
  have hno_C : ∀ c1 ∈ C, ∀ c2 ∈ C, ¬ T.Adj c1 c2 := by
    intro c1 hc1 c2 hc2 h12
    have hrc1 : T.Adj r c1 := (SimpleGraph.mem_neighborFinset T r c1).1 hc1
    have hrc2 : T.Adj r c2 := (SimpleGraph.mem_neighborFinset T r c2).1 hc2
    have hp1 : (Walk.cons hrc1 Walk.nil).IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hrc1]⟩
    have hp2 : (Walk.cons hrc2 (Walk.cons h12.symm Walk.nil)).IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      exact ⟨⟨Walk.IsPath.nil, by simp [(T.ne_of_adj h12).symm]⟩,
        by simp [T.ne_of_adj hrc2, T.ne_of_adj hrc1]⟩
    have heq := (hT.existsUnique_path r c1).unique hp1 hp2
    have hlen := congrArg Walk.length heq
    simp at hlen
  -- No edges within D
  have hno_D : ∀ v1 ∈ D, ∀ v2 ∈ D, ¬ T.Adj v1 v2 := by
    intro v1 hv1 v2 hv2 h12
    have hne12 : v1 ≠ v2 := T.ne_of_adj h12
    have hv1r : v1 ≠ r := fun h => (Finset.mem_sdiff.mp hv1).2 (Finset.mem_insert.mpr (Or.inl h))
    have hv2r : v2 ≠ r := fun h => (Finset.mem_sdiff.mp hv2).2 (Finset.mem_insert.mpr (Or.inl h))
    let c1 := parent v1
    let c2 := parent v2
    have hc1 : c1 ∈ C := hpar_mem v1 hv1
    have hc2 : c2 ∈ C := hpar_mem v2 hv2
    have hrc1 : T.Adj r c1 := (SimpleGraph.mem_neighborFinset T r c1).1 hc1
    have hrc2 : T.Adj r c2 := (SimpleGraph.mem_neighborFinset T r c2).1 hc2
    have hc1v1 : T.Adj c1 v1 := hpar_adj v1 hv1
    have hc2v2 : T.Adj c2 v2 := hpar_adj v2 hv2
    have hc2_ne_v1 : c2 ≠ v1 := fun h =>
      (Finset.mem_sdiff.mp hv1).2 (Finset.mem_insert.mpr (Or.inr (h ▸ hc2)))
    by_cases hcc : c1 = c2
    · have hp1 : (Walk.cons hc1v1 Walk.nil).IsPath := by
        rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hc1v1]⟩
      have hc1v2 : T.Adj c1 v2 := hcc ▸ hc2v2
      have hp2 : (Walk.cons hc1v2 (Walk.cons h12.symm Walk.nil)).IsPath := by
        rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        exact ⟨⟨Walk.IsPath.nil, by simp [hne12.symm]⟩,
          by simp [T.ne_of_adj hc1v2, T.ne_of_adj hc1v1]⟩
      have heq := (hT.existsUnique_path c1 v1).unique hp1 hp2
      have hlen := congrArg Walk.length heq
      simp at hlen
    · have hp1 : (Walk.cons hrc1 (Walk.cons hc1v1 Walk.nil)).IsPath := by
        rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        exact ⟨⟨Walk.IsPath.nil, by simp [T.ne_of_adj hc1v1]⟩,
          by simp [T.ne_of_adj hrc1, hv1r.symm]⟩
      have hp2 : (Walk.cons hrc2 (Walk.cons hc2v2 (Walk.cons h12.symm Walk.nil))).IsPath := by
        rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        exact ⟨⟨⟨Walk.IsPath.nil, by simp [hne12.symm]⟩,
          by simp [T.ne_of_adj hc2v2, hc2_ne_v1]⟩,
          by simp [T.ne_of_adj hrc2, hv2r.symm, hv1r.symm]⟩
      have heq := (hT.existsUnique_path r v1).unique hp1 hp2
      have hlen := congrArg Walk.length heq
      simp at hlen
  -- 1 <= C.card
  have hm : 1 ≤ C.card := by
    have hex_ne : ∃ w : Fin (k + 1), w ≠ r := by
      by_cases hr0 : r = ⟨0, Nat.succ_pos k⟩
      · exact ⟨⟨1, by omega⟩, by intro h; rw [hr0] at h; simp [Fin.ext_iff] at h⟩
      · exact ⟨⟨0, Nat.succ_pos k⟩, fun h => hr0 h.symm⟩
    obtain ⟨w, hwr⟩ := hex_ne
    obtain ⟨p, _, _⟩ := hT.existsUnique_path r w
    match p with
    | .nil => exact absurd rfl hwr
    | .cons (v := c) h1 _ =>
      exact Finset.card_pos.mpr ⟨c, (SimpleGraph.mem_neighborFinset T r c).2 h1⟩
  let C_int : Finset (Fin (k + 1)) := C.filter fun c => ∃ v ∈ D, parent v = c
  have htm : C_int.card ≤ C.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hCint_le_D : C_int.card ≤ D.card := by
    let g : Fin (k + 1) → Fin (k + 1) := fun c =>
      if hc : c ∈ C_int then (Finset.mem_filter.mp hc).2.choose else r
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro c hc
      have hc' : c ∈ C_int := hc
      change g c ∈ D
      dsimp only [g]
      rw [dif_pos hc']
      exact (Finset.mem_filter.mp hc').2.choose_spec.1
    · intro c1 hc1 c2 hc2 hEq
      have hc1' : c1 ∈ C_int := hc1
      have hc2' : c2 ∈ C_int := hc2
      have h1 : parent (g c1) = c1 := by
        dsimp only [g]
        rw [dif_pos hc1']
        exact (Finset.mem_filter.mp hc1').2.choose_spec.2
      have h2 : parent (g c2) = c2 := by
        dsimp only [g]
        rw [dif_pos hc2']
        exact (Finset.mem_filter.mp hc2').2.choose_spec.2
      rw [← h1, ← h2, hEq]
  have hmt : C.card + C_int.card ≤ k := by
    have hsum : (insert r C).card + D.card = k + 1 := by
      rw [← Finset.card_union_of_disjoint hCD_disj, hCD_union, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_insert_of_notMem hr_nmem_C] at hsum
    omega
  -- Apply double counting to get center x in G
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  obtain ⟨x, hxm, hxt⟩ := exists_good_center hn G hL hm htm hmt
  -- Build initial embedding f0 on insert r C
  obtain ⟨f1, hf1_mem, hf1_inj⟩ := exists_inj_map_finset C_int (G.neighborFinset x ∩ L) hxt
  let img1 : Finset (Fin n) := C_int.image f1
  have himg1_sub : img1 ⊆ G.neighborFinset x := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_inter.mp (hf1_mem c hc)).1
  have himg1_card : img1.card = C_int.card := Finset.card_image_of_injOn hf1_inj
  let B2 : Finset (Fin n) := G.neighborFinset x \ img1
  have hB2_card : (C \ C_int).card ≤ B2.card := by
    have hsub : C_int ⊆ C := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset himg1_sub, himg1_card,
      SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := x)]
    omega
  obtain ⟨f2, hf2_mem, hf2_inj⟩ := exists_inj_map_finset (C \ C_int) B2 hB2_card
  let f0 : Fin (k + 1) → Fin n := fun u =>
    if u = r then x else if u ∈ C_int then f1 u else f2 u
  have hf0_base : Set.InjOn f0 (↑(insert r C ∪ (∅ : Finset (Fin (k + 1)))) : Set (Fin (k + 1))) ∧
      (∀ c ∈ C, G.Adj (f0 r) (f0 c)) ∧
      (∀ c ∈ C_int, f0 c ∈ L) ∧
      (∀ v ∈ (∅ : Finset (Fin (k + 1))), G.Adj (f0 (parent v)) (f0 v)) := by
    refine ⟨?_, ?_, ?_, by simp⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.union_empty, Finset.mem_insert] at ha hb
      have hx_nmem : x ∉ G.neighborFinset x := by simp [SimpleGraph.mem_neighborFinset]
      have hmem_N : ∀ u, u ∈ C → f0 u ∈ G.neighborFinset x := by
        intro u hu
        have hur : u ≠ r := fun h => hr_nmem_C (h ▸ hu)
        by_cases hui : u ∈ C_int
        · simp only [f0, if_neg hur, if_pos hui]
          exact (Finset.mem_inter.mp (hf1_mem u hui)).1
        · simp only [f0, if_neg hur, if_neg hui]
          exact (Finset.mem_sdiff.mp (hf2_mem u (Finset.mem_sdiff.mpr ⟨hu, hui⟩))).1
      rcases ha with rfl | haC
      · rcases hb with rfl | hbC
        · rfl
        · simp only [f0, if_pos rfl] at hab
          exact absurd (hab ▸ hmem_N b hbC) hx_nmem
      · rcases hb with rfl | hbC
        · simp only [f0, if_pos rfl] at hab
          exact absurd (hab.symm ▸ hmem_N a haC) hx_nmem
        · have har : a ≠ r := fun h => hr_nmem_C (h ▸ haC)
          have hbr : b ≠ r := fun h => hr_nmem_C (h ▸ hbC)
          by_cases hai : a ∈ C_int
          · by_cases hbi : b ∈ C_int
            · simp only [f0, if_neg har, if_pos hai, if_neg hbr, if_pos hbi] at hab
              exact hf1_inj hai hbi hab
            · simp only [f0, if_neg har, if_pos hai, if_neg hbr, if_neg hbi] at hab
              have h1 : f1 a ∈ img1 := Finset.mem_image_of_mem f1 hai
              have h2 : f2 b ∉ img1 :=
                (Finset.mem_sdiff.mp (hf2_mem b (Finset.mem_sdiff.mpr ⟨hbC, hbi⟩))).2
              exact absurd (hab ▸ h1) h2
          · by_cases hbi : b ∈ C_int
            · simp only [f0, if_neg har, if_neg hai, if_neg hbr, if_pos hbi] at hab
              have h1 : f1 b ∈ img1 := Finset.mem_image_of_mem f1 hbi
              have h2 : f2 a ∉ img1 :=
                (Finset.mem_sdiff.mp (hf2_mem a (Finset.mem_sdiff.mpr ⟨haC, hai⟩))).2
              exact absurd (hab.symm ▸ h1) h2
            · simp only [f0, if_neg har, if_neg hai, if_neg hbr, if_neg hbi] at hab
              exact hf2_inj (Finset.mem_sdiff.mpr ⟨haC, hai⟩) (Finset.mem_sdiff.mpr ⟨hbC, hbi⟩) hab
    · intro c hc
      have hcr : c ≠ r := fun h => hr_nmem_C (h ▸ hc)
      simp only [f0, if_pos rfl, if_neg hcr]
      rw [← SimpleGraph.mem_neighborFinset]
      by_cases hci : c ∈ C_int
      · rw [if_pos hci]; exact (Finset.mem_inter.mp (hf1_mem c hci)).1
      · rw [if_neg hci]; exact (Finset.mem_sdiff.mp (hf2_mem c (Finset.mem_sdiff.mpr ⟨hc, hci⟩))).1
    · intro c hc
      have hcr : c ≠ r := fun h => hr_nmem_C (h ▸ (Finset.filter_subset _ _ hc))
      simp only [f0, if_neg hcr, if_pos hc]
      exact (Finset.mem_inter.mp (hf1_mem c hc)).2
  -- Greedy induction over subsets s ⊆ D
  have hgreed : ∀ s : Finset (Fin (k + 1)), s ⊆ D →
      ∃ f : Fin (k + 1) → Fin n,
        Set.InjOn f (↑(insert r C ∪ s) : Set (Fin (k + 1))) ∧
        (∀ c ∈ C, G.Adj (f r) (f c)) ∧
        (∀ c ∈ C_int, f c ∈ L) ∧
        (∀ v ∈ s, G.Adj (f (parent v)) (f v)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨f0, hf0_base⟩
    | insert v s hvs ih =>
      have hvD : v ∈ D := hs (Finset.mem_insert_self v s)
      have hsD : s ⊆ D := (Finset.subset_insert v s).trans hs
      obtain ⟨f, hfinj, hfC, hfL, hfs⟩ := ih hsD
      have hv_nmem : v ∉ insert r C ∪ s := by
        simp only [Finset.mem_union, not_or]
        exact ⟨(Finset.mem_sdiff.mp hvD).2, hvs⟩
      let U : Finset (Fin n) := (insert r C ∪ s).image f
      have hcard_lt : (insert r C ∪ s).card < k + 1 := by
        have hss : insert r C ∪ s ⊂ Finset.univ := by
          rw [Finset.ssubset_univ_iff]
          intro hEq
          exact hv_nmem (hEq ▸ Finset.mem_univ v)
        have hlt := Finset.card_lt_card hss
        simpa [Finset.card_univ, Fintype.card_fin] using hlt
      have hU_le : U.card ≤ k := (Finset.card_image_le).trans (by omega)
      let y : Fin n := f (parent v)
      have hparC : parent v ∈ C := hpar_mem v hvD
      have hpar_int : parent v ∈ C_int := Finset.mem_filter.mpr ⟨hparC, v, hvD, rfl⟩
      have hyL : y ∈ L := hfL (parent v) hpar_int
      have hydeg : k ≤ G.degree y := (Finset.mem_filter.mp hyL).2
      have hyU : y ∈ U :=
        Finset.mem_image_of_mem f (Finset.mem_union_left s (Finset.mem_insert_of_mem hparC))
      have hy_nmem_N : y ∉ G.neighborFinset y := by simp [SimpleGraph.mem_neighborFinset]
      have hinter_le : (G.neighborFinset y ∩ U).card ≤ k - 1 := by
        have hsub : G.neighborFinset y ∩ U ⊆ U.erase y := by
          intro z hz
          have ⟨hzN, hzU⟩ := Finset.mem_inter.mp hz
          refine Finset.mem_erase.mpr ⟨?_, hzU⟩
          intro hzy; subst hzy; exact hy_nmem_N hzN
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hyU] at h1
        omega
      have hsdiff_pos : 0 < (G.neighborFinset y \ U).card := by
        have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset y) U
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hsum
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
      have ⟨hzN, hzU⟩ := Finset.mem_sdiff.mp hz
      have hyz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).1 hzN
      let f' : Fin (k + 1) → Fin n := Function.update f v z
      have hv_ne_r : v ≠ r := fun h => (Finset.mem_sdiff.mp hvD).2 (Finset.mem_insert.mpr (Or.inl h))
      have hv_nmem_C : v ∉ C := fun h => (Finset.mem_sdiff.mp hvD).2 (Finset.mem_insert.mpr (Or.inr h))
      refine ⟨f', ?_, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        have hset : insert r C ∪ insert v s = insert v (insert r C ∪ s) := by
          ext u; simp [or_left_comm]
        rw [Finset.mem_coe, hset] at ha hb
        by_cases hav : a = v
        · by_cases hbv : b = v
          · rw [hav, hbv]
          · have hbs : b ∈ insert r C ∪ s := (Finset.mem_insert.mp hb).resolve_left hbv
            simp only [f', hav, Function.update_self, Function.update_of_ne hbv] at hab
            exact absurd (hab ▸ Finset.mem_image_of_mem f hbs) hzU
        · by_cases hbv : b = v
          · have has : a ∈ insert r C ∪ s := (Finset.mem_insert.mp ha).resolve_left hav
            simp only [f', hbv, Function.update_self, Function.update_of_ne hav] at hab
            exact absurd (hab.symm ▸ Finset.mem_image_of_mem f has) hzU
          · have has : a ∈ insert r C ∪ s := (Finset.mem_insert.mp ha).resolve_left hav
            have hbs : b ∈ insert r C ∪ s := (Finset.mem_insert.mp hb).resolve_left hbv
            simp only [f', Function.update_of_ne hav, Function.update_of_ne hbv] at hab
            exact hfinj (Finset.mem_coe.mpr has) (Finset.mem_coe.mpr hbs) hab
      · intro c hc
        have hcv : c ≠ v := fun h => hv_nmem_C (h ▸ hc)
        simp only [f', Function.update_of_ne hv_ne_r.symm, Function.update_of_ne hcv]
        exact hfC c hc
      · intro c hc
        have hcv : c ≠ v := fun h => hv_nmem_C (h ▸ (Finset.filter_subset _ _ hc))
        simp only [f', Function.update_of_ne hcv]
        exact hfL c hc
      · intro w hw
        by_cases hwv : w = v
        · subst hwv
          have hpv_ne : parent w ≠ w := fun h => hv_nmem_C (h ▸ hparC)
          simp only [f', Function.update_self, Function.update_of_ne hpv_ne]
          exact hyz
        · have hws : w ∈ s := (Finset.mem_insert.mp hw).resolve_left hwv
          have hpw_ne : parent w ≠ v := fun h => hv_nmem_C (h ▸ hpar_mem w (hsD hws))
          simp only [f', Function.update_of_ne hwv, Function.update_of_ne hpw_ne]
          exact hfs w hws
  obtain ⟨f, hfinj, hfC, _, hfD⟩ := hgreed D Subset.rfl
  have hfinj_all : Function.Injective f := by
    intro a b hab
    exact hfinj (by rw [Finset.mem_coe, hCD_union]; exact Finset.mem_univ a)
      (by rw [Finset.mem_coe, hCD_union]; exact Finset.mem_univ b) hab
  refine ⟨⟨⟨f, ?_⟩, hfinj_all⟩⟩
  intro a b hab
  have ha_mem : a ∈ insert r C ∪ D := by rw [hCD_union]; exact Finset.mem_univ a
  have hb_mem : b ∈ insert r C ∪ D := by rw [hCD_union]; exact Finset.mem_univ b
  rcases Finset.mem_union.mp ha_mem with ha1 | haD
  · rcases Finset.mem_insert.mp ha1 with rfl | haC
    · have hbC : b ∈ C := (SimpleGraph.mem_neighborFinset T a b).2 hab
      exact hfC b hbC
    · rcases Finset.mem_union.mp hb_mem with hb1 | hbD
      · rcases Finset.mem_insert.mp hb1 with rfl | hbC
        · exact (hfC a haC).symm
        · exact absurd hab (hno_C a haC b hbC)
      · have hpa : a = parent b := hpar_uniq b hbD a haC hab
        rw [hpa]
        exact hfD b hbD
  · rcases Finset.mem_union.mp hb_mem with hb1 | hbD
    · rcases Finset.mem_insert.mp hb1 with rfl | hbC
      · have haC : a ∈ C := (SimpleGraph.mem_neighborFinset T b a).2 hab.symm
        exact absurd haC (fun h => (Finset.mem_sdiff.mp haD).2 (Finset.mem_insert.mpr (Or.inr h)))
      · have hpb : b = parent a := hpar_uniq a haD b hbC hab.symm
        rw [hpb]
        exact (hfD a haD).symm
    · exact absurd hab (hno_D a haD b hbD)

end Embedding

end LKS_Diam4

-- Step aist-loebl-komlos-sos-conjecture.R3.H2
-- Piguet-Stein (2008): Loebl-Komlos-Sos conjecture for trees of diameter 5.

namespace LKS_Diam5

open SimpleGraph Finset

section TreeDecomp

variable {V : Type*} {T : SimpleGraph V}

private lemma isPath_length_eq_dist [DecidableEq V] (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hqp : q.bypass.IsPath := q.bypass_isPath
  have heq : p = q.bypass := (hT.existsUnique_path u v).unique hp hqp
  have hle1 : p.length ≤ T.dist u v := by
    rw [heq, ← hq]
    exact q.length_bypass_le_length
  have hle2 : T.dist u v ≤ p.length := SimpleGraph.dist_le p
  omega

private lemma support_head? {u v : V} (p : T.Walk u v) : p.support.head? = some u := by
  cases p <;> rfl

private lemma walk_cons_snd_eq {u a b v : V} {ha : T.Adj u a} {hb : T.Adj u b}
    {p : T.Walk a v} {q : T.Walk b v}
    (h : (Walk.cons ha p : T.Walk u v) = Walk.cons hb q) : a = b := by
  have hs := congrArg Walk.support h
  simp only [Walk.support_cons, List.cons.injEq] at hs
  have h1 := congrArg List.head? hs.2
  rw [support_head?, support_head?] at h1
  exact Option.some.inj h1

private lemma not_mem_support_of_first_ne [DecidableEq V] (hT : T.IsTree)
    {u a b w x : V}
    {ha : T.Adj u a} {p' : T.Walk a b} (hp : (Walk.cons ha p').IsPath)
    {hx : T.Adj u x} {q' : T.Walk x w} (hq : (Walk.cons hx q').IsPath)
    (hxa : x ≠ a) (hbu : b ≠ u) : b ∉ (Walk.cons hx q').support := by
  intro hb
  have htu_path : ((Walk.cons hx q').takeUntil b hb).IsPath := hq.takeUntil hb
  have heq : (Walk.cons hx q').takeUntil b hb = Walk.cons ha p' :=
    (hT.existsUnique_path u b).unique htu_path hp
  have hb' : b ∈ q'.support := by
    simp only [Walk.support_cons, List.mem_cons] at hb
    exact hb.resolve_left hbu
  have hcons : (Walk.cons hx q').takeUntil b hb = Walk.cons hx (q'.takeUntil b hb') := by
    simp [Walk.takeUntil, hbu.symm]
  rw [hcons] at heq
  exact hxa (walk_cons_snd_eq heq)

private lemma exists_central_edge_diam5 {k : ℕ} (T : SimpleGraph (Fin (k + 1)))
    (hT : T.IsTree) (hdiam : T.diam = 5) :
    5 ≤ k ∧ ∃ r1 r2 : Fin (k + 1), T.Adj r1 r2 ∧
      ∀ w : Fin (k + 1), T.dist r1 w ≤ 2 ∨ T.dist r2 w ≤ 2 := by
  have : Nonempty (Fin (k + 1)) := ⟨⟨0, Nat.succ_pos k⟩⟩
  have hediam : T.ediam ≠ ⊤ := (T.connected_iff_ediam_ne_top).1 hT.connected
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := T)
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u v
  have hplen : p.length = 5 := ((isPath_length_eq_dist hT p hp).trans huv).trans hdiam
  have hk5 : 5 ≤ k := by
    have hnd : p.support.Nodup := hp.support_nodup
    have hcard : p.support.toFinset.card = p.support.length := List.toFinset_card_of_nodup hnd
    have hlen : p.support.length = 6 := by rw [Walk.length_support, hplen]
    have hle : p.support.toFinset.card ≤ Fintype.card (Fin (k + 1)) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hle
    omega
  refine ⟨hk5, ?_⟩
  match p with
  | .cons (v := v1) h01 (.cons (v := v2) h12 (.cons (v := v3) h23
      (.cons (v := v4) h34 (.cons h45 .nil)))) =>
    have hp_nd : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23
        (Walk.cons h34 (Walk.cons h45 Walk.nil))))).support.Nodup := hp.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hp_nd
    obtain ⟨⟨hu1, hu2, hu3, hu4, huv_ne⟩, ⟨h12_ne, h13_ne, h14_ne, h1v_ne⟩,
      ⟨h23_ne, h24_ne, h2v_ne⟩, ⟨h34_ne, h3v_ne⟩, h4v_ne, _⟩ := hp_nd
    refine ⟨v2, v3, h23, fun w => ?_⟩
    obtain ⟨q, hq, _⟩ := hT.existsUnique_path v2 w
    have hqlen : q.length = T.dist v2 w := isPath_length_eq_dist hT q hq
    match q with
    | .nil =>
      left
      simp [SimpleGraph.dist_self]
    | .cons (v := x) hx q' =>
      by_cases hxv3 : x = v3
      · right
        subst hxv3
        have hq'path : q'.IsPath := hq.of_cons
        have hq'len : q'.length = T.dist x w := isPath_length_eq_dist hT q' hq'path
        have hxv1 : x ≠ v1 := Ne.symm h13_ne
        have hp_v1 : (Walk.cons h12.symm Walk.nil).IsPath := by
          rw [Walk.cons_isPath_iff]
          exact ⟨Walk.IsPath.nil, by simp [Ne.symm h12_ne]⟩
        have hv1_nmem : v1 ∉ (Walk.cons hx q').support :=
          not_mem_support_of_first_ne hT hp_v1 hq hxv1 h12_ne
        have hp_u : (Walk.cons h12.symm (Walk.cons h01.symm Walk.nil)).IsPath := by
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          exact ⟨⟨Walk.IsPath.nil, by simp [Ne.symm hu1]⟩,
            by simp [Ne.symm h12_ne, Ne.symm hu2]⟩
        have hu_nmem : u ∉ (Walk.cons hx q').support :=
          not_mem_support_of_first_ne hT hp_u hq hxv1 hu2
        have hpath1 : (Walk.cons h12 (Walk.cons hx q')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hq, hv1_nmem⟩
        have hu_nmem1 : u ∉ (Walk.cons h12 (Walk.cons hx q')).support := by
          rw [Walk.support_cons, List.mem_cons, not_or]
          exact ⟨hu1, hu_nmem⟩
        have hpath2 : (Walk.cons h01 (Walk.cons h12 (Walk.cons hx q'))).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hpath1, hu_nmem1⟩
        have hdist := isPath_length_eq_dist hT _ hpath2
        have hle := SimpleGraph.dist_le_diam hediam (u := u) (v := w)
        simp only [Walk.length_cons] at hdist
        omega
      · left
        have hp_v3 : (Walk.cons h23 Walk.nil).IsPath := by
          rw [Walk.cons_isPath_iff]
          exact ⟨Walk.IsPath.nil, by simp [h23_ne]⟩
        have hv3_nmem : v3 ∉ (Walk.cons hx q').support :=
          not_mem_support_of_first_ne hT hp_v3 hq hxv3 (Ne.symm h23_ne)
        have hp_v4 : (Walk.cons h23 (Walk.cons h34 Walk.nil)).IsPath := by
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          exact ⟨⟨Walk.IsPath.nil, by simp [h34_ne]⟩, by simp [h23_ne, h24_ne]⟩
        have hv4_nmem : v4 ∉ (Walk.cons hx q').support :=
          not_mem_support_of_first_ne hT hp_v4 hq hxv3 (Ne.symm h24_ne)
        have hp_v : (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 Walk.nil))).IsPath := by
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          exact ⟨⟨⟨Walk.IsPath.nil, by simp [h4v_ne]⟩, by simp [h34_ne, h3v_ne]⟩,
            by simp [h23_ne, h24_ne, h2v_ne]⟩
        have hv_nmem : v ∉ (Walk.cons hx q').support :=
          not_mem_support_of_first_ne hT hp_v hq hxv3 (Ne.symm h2v_ne)
        have hpath1 : (Walk.cons h23.symm (Walk.cons hx q')).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hq, hv3_nmem⟩
        have hv4_nmem1 : v4 ∉ (Walk.cons h23.symm (Walk.cons hx q')).support := by
          rw [Walk.support_cons, List.mem_cons, not_or]
          exact ⟨Ne.symm h34_ne, hv4_nmem⟩
        have hpath2 : (Walk.cons h34.symm (Walk.cons h23.symm (Walk.cons hx q'))).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hpath1, hv4_nmem1⟩
        have hv_nmem2 : v ∉ (Walk.cons h34.symm (Walk.cons h23.symm (Walk.cons hx q'))).support := by
          rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨Ne.symm h4v_ne, Ne.symm h3v_ne, hv_nmem⟩
        have hpath3 :
            (Walk.cons h45.symm (Walk.cons h34.symm (Walk.cons h23.symm (Walk.cons hx q')))).IsPath :=
          (Walk.cons_isPath_iff _ _).2 ⟨hpath2, hv_nmem2⟩
        have hdist := isPath_length_eq_dist hT _ hpath3
        have hle := SimpleGraph.dist_le_diam hediam (u := v) (v := w)
        simp only [Walk.length_cons] at hdist hqlen
        omega
  | .nil => simp at hplen
  | .cons _ .nil => simp at hplen
  | .cons _ (.cons _ .nil) => simp at hplen
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hplen
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))) => simp at hplen
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => simp at hplen

private lemma length_takeUntil_le [DecidableEq V] {u w v : V} (p : T.Walk u w)
    (hv : v ∈ p.support) : (p.takeUntil v hv).length ≤ p.length := by
  induction p with
  | @nil u' =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    subst hv
    simp [Walk.takeUntil]
  | @cons u' _ _ h p' ih =>
    by_cases huv : u' = v
    · subst huv; simp [Walk.takeUntil]
    · simp only [Walk.takeUntil, huv, dite_false, Walk.length_cons]
      exact Nat.succ_le_succ (ih _)

private lemma length_takeUntil_lt [DecidableEq V] {u w v : V} (p : T.Walk u w)
    (hv : v ∈ p.support) (hvw : v ≠ w) : (p.takeUntil v hv).length < p.length := by
  induction p with
  | @nil u' =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact absurd hv hvw
  | @cons u' _ _ h p' ih =>
    by_cases huv : u' = v
    · subst huv; simp [Walk.takeUntil]
    · simp only [Walk.takeUntil, huv, dite_false, Walk.length_cons]
      exact Nat.succ_lt_succ (ih _ hvw)

private lemma tree_adj_dist_cases [DecidableEq V] (hT : T.IsTree) (r u v : V)
    (huv : T.Adj u v) :
    T.dist r v = T.dist r u + 1 ∨ T.dist r u = T.dist r v + 1 := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r u
  have hplen : p.length = T.dist r u := isPath_length_eq_dist hT p hp
  by_cases hvp : v ∈ p.support
  · right
    have hq : (p.takeUntil v hvp).IsPath := hp.takeUntil hvp
    have hqlen : (p.takeUntil v hvp).length = T.dist r v := isPath_length_eq_dist hT _ hq
    have hdu : T.dist r u ≤ T.dist r v + 1 := by
      have h1 : T.dist r u ≤ ((p.takeUntil v hvp).concat huv.symm).length :=
        SimpleGraph.dist_le _
      rw [Walk.length_concat, hqlen] at h1
      exact h1
    have hdv_lt : T.dist r v < T.dist r u := by
      have hlt := length_takeUntil_lt p hvp (T.ne_of_adj huv).symm
      omega
    omega
  · left
    have hpc : (p.concat huv).IsPath := hp.concat hvp huv
    have hpclen : (p.concat huv).length = T.dist r v := isPath_length_eq_dist hT _ hpc
    rw [Walk.length_concat] at hpclen
    omega

private lemma tree_unique_parent_of_dist [DecidableEq V] (hT : T.IsTree) (r x : V)
    {u1 u2 : V} (h1 : T.Adj u1 x) (h2 : T.Adj u2 x)
    (hd1 : T.dist r u1 + 1 = T.dist r x) (hd2 : T.dist r u2 + 1 = T.dist r x) :
    u1 = u2 := by
  obtain ⟨p1, hp1, _⟩ := hT.existsUnique_path r u1
  obtain ⟨p2, hp2, _⟩ := hT.existsUnique_path r u2
  have h1len : p1.length = T.dist r u1 := isPath_length_eq_dist hT p1 hp1
  have h2len : p2.length = T.dist r u2 := isPath_length_eq_dist hT p2 hp2
  have hx1 : x ∉ p1.support := by
    intro hx
    have hqlen : (p1.takeUntil x hx).length = T.dist r x :=
      isPath_length_eq_dist hT _ (hp1.takeUntil hx)
    have hle := length_takeUntil_le p1 hx
    omega
  have hx2 : x ∉ p2.support := by
    intro hx
    have hqlen : (p2.takeUntil x hx).length = T.dist r x :=
      isPath_length_eq_dist hT _ (hp2.takeUntil hx)
    have hle := length_takeUntil_le p2 hx
    omega
  have heq : p1.concat h1 = p2.concat h2 :=
    (hT.existsUnique_path r x).unique (hp1.concat hx1 h1) (hp2.concat hx2 h2)
  have hrev := congrArg Walk.reverse heq
  rw [Walk.reverse_concat, Walk.reverse_concat] at hrev
  exact walk_cons_snd_eq hrev

structure Diam5Decomp {k : ℕ} (T : SimpleGraph (Fin (k + 1))) where
  r1 : Fin (k + 1)
  r2 : Fin (k + 1)
  adj_r : T.Adj r1 r2
  V1 : Finset (Fin (k + 1))
  V2 : Finset (Fin (k + 1))
  W1 : Finset (Fin (k + 1))
  W2 : Finset (Fin (k + 1))
  V1' : Finset (Fin (k + 1))
  V2' : Finset (Fin (k + 1))
  par1 : Fin (k + 1) → Fin (k + 1)
  par2 : Fin (k + 1) → Fin (k + 1)
  hV1'_sub : V1' ⊆ V1
  hV2'_sub : V2' ⊆ V2
  hr_ne : r1 ≠ r2
  hr1_V1 : r1 ∉ V1
  hr1_V2 : r1 ∉ V2
  hr1_W1 : r1 ∉ W1
  hr1_W2 : r1 ∉ W2
  hr2_V1 : r2 ∉ V1
  hr2_V2 : r2 ∉ V2
  hr2_W1 : r2 ∉ W1
  hr2_W2 : r2 ∉ W2
  hd_V1V2 : Disjoint V1 V2
  hd_V1W1 : Disjoint V1 W1
  hd_V1W2 : Disjoint V1 W2
  hd_V2W1 : Disjoint V2 W1
  hd_V2W2 : Disjoint V2 W2
  hd_W1W2 : Disjoint W1 W2
  hcover : ∀ x : Fin (k + 1), x = r1 ∨ x = r2 ∨ x ∈ V1 ∨ x ∈ V2 ∨ x ∈ W1 ∨ x ∈ W2
  hadj_iff : ∀ u v : Fin (k + 1), T.Adj u v ↔
    (u = r1 ∧ v = r2) ∨ (u = r2 ∧ v = r1) ∨
    (u = r1 ∧ v ∈ V1) ∨ (v = r1 ∧ u ∈ V1) ∨
    (u = r2 ∧ v ∈ V2) ∨ (v = r2 ∧ u ∈ V2) ∨
    (v ∈ W1 ∧ u = par1 v) ∨ (u ∈ W1 ∧ v = par1 u) ∨
    (v ∈ W2 ∧ u = par2 v) ∨ (u ∈ W2 ∧ v = par2 u)
  hpar1_mem : ∀ w ∈ W1, par1 w ∈ V1'
  hpar2_mem : ∀ w ∈ W2, par2 w ∈ V2'
  hV1'_has_child : ∀ v ∈ V1', ∃ w ∈ W1, par1 w = v
  hV2'_has_child : ∀ v ∈ V2', ∃ w ∈ W2, par2 w = v

private def Diam5Decomp.swap {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) : Diam5Decomp T where
  r1 := D.r2
  r2 := D.r1
  adj_r := D.adj_r.symm
  V1 := D.V2
  V2 := D.V1
  W1 := D.W2
  W2 := D.W1
  V1' := D.V2'
  V2' := D.V1'
  par1 := D.par2
  par2 := D.par1
  hV1'_sub := D.hV2'_sub
  hV2'_sub := D.hV1'_sub
  hr_ne := D.hr_ne.symm
  hr1_V1 := D.hr2_V2
  hr1_V2 := D.hr2_V1
  hr1_W1 := D.hr2_W2
  hr1_W2 := D.hr2_W1
  hr2_V1 := D.hr1_V2
  hr2_V2 := D.hr1_V1
  hr2_W1 := D.hr1_W2
  hr2_W2 := D.hr1_W1
  hd_V1V2 := D.hd_V1V2.symm
  hd_V1W1 := D.hd_V2W2
  hd_V1W2 := D.hd_V2W1
  hd_V2W1 := D.hd_V1W2
  hd_V2W2 := D.hd_V1W1
  hd_W1W2 := D.hd_W1W2.symm
  hcover := fun x => by
    rcases D.hcover x with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  hadj_iff := fun u v => by
    rw [D.hadj_iff u v]
    constructor
    · rintro (h | h | h | h | h | h | h | h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · rintro (h | h | h | h | h | h | h | h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  hpar1_mem := D.hpar2_mem
  hpar2_mem := D.hpar1_mem
  hV1'_has_child := D.hV2'_has_child
  hV2'_has_child := D.hV1'_has_child

private lemma Diam5Decomp.card_sum {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) :
    D.V1.card + D.V2.card + D.W1.card + D.W2.card + 2 = k + 1 := by
  have h1 : Disjoint ({D.r1, D.r2} : Finset _) D.V1 := by
    rw [Finset.disjoint_left]
    intro x hx hV
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact D.hr1_V1 hV
    · rw [Finset.mem_singleton.mp hx2] at hV; exact D.hr2_V1 hV
  have h2 : Disjoint ({D.r1, D.r2} ∪ D.V1) D.V2 := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, D.hd_V1V2⟩
    rw [Finset.disjoint_left]
    intro x hx hV
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact D.hr1_V2 hV
    · rw [Finset.mem_singleton.mp hx2] at hV; exact D.hr2_V2 hV
  have h3 : Disjoint ({D.r1, D.r2} ∪ D.V1 ∪ D.V2) D.W1 := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨?_, D.hd_V1W1⟩, D.hd_V2W1⟩
    rw [Finset.disjoint_left]
    intro x hx hW
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact D.hr1_W1 hW
    · rw [Finset.mem_singleton.mp hx2] at hW; exact D.hr2_W1 hW
  have h4 : Disjoint ({D.r1, D.r2} ∪ D.V1 ∪ D.V2 ∪ D.W1) D.W2 := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨⟨?_, D.hd_V1W2⟩, D.hd_V2W2⟩, D.hd_W1W2⟩
    rw [Finset.disjoint_left]
    intro x hx hW
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact D.hr1_W2 hW
    · rw [Finset.mem_singleton.mp hx2] at hW; exact D.hr2_W2 hW
  have huniv : {D.r1, D.r2} ∪ D.V1 ∪ D.V2 ∪ D.W1 ∪ D.W2 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    rcases D.hcover x with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hc := congrArg Finset.card huniv
  rw [Finset.card_union_of_disjoint h4, Finset.card_union_of_disjoint h3,
    Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
    Finset.card_pair D.hr_ne, Finset.card_univ, Fintype.card_fin] at hc
  omega

private lemma Diam5Decomp.card_le_children1 {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) (A : Finset (Fin (k + 1))) (hA : A ⊆ D.V1') :
    A.card ≤ (D.W1.filter fun w => D.par1 w ∈ A).card := by
  classical
  let g : Fin (k + 1) → Fin (k + 1) := fun v =>
    if hv : v ∈ D.V1' then (D.hV1'_has_child v hv).choose else D.r1
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro v hv
    have hv' : v ∈ D.V1' := hA hv
    change g v ∈ D.W1.filter fun w => D.par1 w ∈ A
    simp only [g, dif_pos hv', Finset.mem_filter]
    exact ⟨(D.hV1'_has_child v hv').choose_spec.1,
      (D.hV1'_has_child v hv').choose_spec.2.symm ▸ hv⟩
  · intro v1 hv1 v2 hv2 heq
    have hv1' : v1 ∈ D.V1' := hA hv1
    have hv2' : v2 ∈ D.V1' := hA hv2
    have h1 : D.par1 (g v1) = v1 := by
      simp only [g, dif_pos hv1']; exact (D.hV1'_has_child v1 hv1').choose_spec.2
    have h2 : D.par1 (g v2) = v2 := by
      simp only [g, dif_pos hv2']; exact (D.hV1'_has_child v2 hv2').choose_spec.2
    rw [← h1, ← h2, heq]

private lemma Diam5Decomp.V1'_card_le_W1 {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) : D.V1'.card ≤ D.W1.card := by
  have h := D.card_le_children1 D.V1' Subset.rfl
  exact h.trans (Finset.card_le_card (Finset.filter_subset _ _))

private lemma Diam5Decomp.V2'_card_le_W2 {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) : D.V2'.card ≤ D.W2.card :=
  D.swap.V1'_card_le_W1

private lemma build_diam5Decomp {k : ℕ} (T : SimpleGraph (Fin (k + 1)))
    (hT : T.IsTree) (hdiam : T.diam = 5) :
    5 ≤ k ∧ ∃ D : Diam5Decomp T, 2 * (D.V2.card + D.W1.card) < k := by
  classical
  obtain ⟨hk5, r1, r2, hadj_r, hdist_r⟩ := exists_central_edge_diam5 T hT hdiam
  have hr_ne : r1 ≠ r2 := T.ne_of_adj hadj_r
  have hdist_r1r2 : T.dist r1 r2 = 1 := by
    have h1 := SimpleGraph.dist_le (Walk.cons hadj_r Walk.nil)
    have hpos : 0 < T.dist r1 r2 := by
      by_contra h0
      have : T.dist r1 r2 = 0 := by omega
      exact hr_ne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp this).resolve_right
        (not_not.mpr (hT.connected r1 r2)))
    simp at h1
    omega
  have hdist_le3 : ∀ x : Fin (k + 1), T.dist r1 x ≤ 3 := by
    intro x
    rcases hdist_r x with h1 | h2
    · omega
    · obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r2 x
      have hle := SimpleGraph.dist_le (Walk.cons hadj_r q)
      simp only [Walk.length_cons, hq] at hle
      omega
  have hdist_r2_of_dist_r1_3 : ∀ x, T.dist r1 x = 3 → T.dist r2 x = 2 := by
    intro x hx3
    have hle2 : T.dist r2 x ≤ 2 := (hdist_r x).resolve_left (by omega)
    obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r2 x
    have hle := SimpleGraph.dist_le (Walk.cons hadj_r q)
    simp only [Walk.length_cons, hq] at hle
    omega
  -- Define the four layers cleanly via distance from r1 and r2
  let V1 : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.Adj r1 x ∧ x ≠ r2
  let V2 : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.Adj r2 x ∧ x ≠ r1
  let W1 : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist r1 x = 2 ∧ x ∉ V2
  let W2 : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist r1 x = 3
  -- Depth characterizations
  have hV1_dist : ∀ x ∈ V1, T.dist r1 x = 1 := by
    intro x hx
    have ⟨hadj, _⟩ := (Finset.mem_filter.mp hx).2
    have hne : r1 ≠ x := T.ne_of_adj hadj
    rcases tree_adj_dist_cases hT r1 r1 x hadj with h | h
    · simpa [SimpleGraph.dist_self] using h
    · simp [SimpleGraph.dist_self] at h
  have hV2_dist : ∀ x ∈ V2, T.dist r1 x = 2 := by
    intro x hx
    have ⟨hadj, hne1⟩ := (Finset.mem_filter.mp hx).2
    rcases tree_adj_dist_cases hT r1 r2 x hadj with h | h
    · omega
    · have h0 : T.dist r1 x = 0 := by omega
      have hxeq : r1 = x :=
        (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr (hT.connected r1 x))
      exact absurd hxeq.symm hne1
  have hdist1_iff : ∀ x, T.dist r1 x = 1 ↔ x = r2 ∨ x ∈ V1 := by
    intro x
    constructor
    · intro hd
      obtain ⟨p, hp, _⟩ := hT.existsUnique_path r1 x
      have hplen : p.length = 1 := (isPath_length_eq_dist hT p hp).trans hd
      match p with
      | .cons h1 .nil =>
        by_cases hx2 : x = r2
        · exact Or.inl hx2
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hx2⟩)
      | .nil => simp at hplen
      | .cons _ (.cons _ _) => simp at hplen
    · rintro (rfl | hx)
      · exact hdist_r1r2
      · exact hV1_dist x hx
  -- Every vertex in W1 has a neighbor in V1
  have hex_par1 : ∀ w ∈ W1, ∃ v ∈ V1, T.Adj v w := by
    intro w hw
    have ⟨hd2, hnotV2⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path r1 w
    have hplen : p.length = 2 := (isPath_length_eq_dist hT p hp).trans hd2
    match p with
    | .cons (v := v) h1 (.cons h2 .nil) =>
      have hv1 : v ≠ r1 := (T.ne_of_adj h1).symm
      have hw1 : w ≠ r1 := by
        intro h; rw [h, SimpleGraph.dist_self] at hd2; omega
      by_cases hvr2 : v = r2
      · subst hvr2
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hw1⟩) hnotV2
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hvr2⟩, h2⟩
    | .nil => simp at hplen
    | .cons _ .nil => simp at hplen
    | .cons _ (.cons _ (.cons _ _)) => simp at hplen
  -- Every vertex in W2 has a neighbor in V2
  have hex_par2 : ∀ w ∈ W2, ∃ v ∈ V2, T.Adj v w := by
    intro w hw
    have hd3 : T.dist r1 w = 3 := (Finset.mem_filter.mp hw).2
    have hd2 : T.dist r2 w = 2 := hdist_r2_of_dist_r1_3 w hd3
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path r2 w
    have hplen : p.length = 2 := (isPath_length_eq_dist hT p hp).trans hd2
    match p with
    | .cons (v := v) h1 (.cons h2 .nil) =>
      have hvr1 : v ≠ r1 := by
        intro h
        subst h
        have hle := SimpleGraph.dist_le (Walk.cons h2 Walk.nil)
        simp at hle
        omega
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hvr1⟩, h2⟩
    | .nil => simp at hplen
    | .cons _ .nil => simp at hplen
    | .cons _ (.cons _ (.cons _ _)) => simp at hplen
  let par1 : Fin (k + 1) → Fin (k + 1) := fun w =>
    if hw : w ∈ W1 then (hex_par1 w hw).choose else r1
  let par2 : Fin (k + 1) → Fin (k + 1) := fun w =>
    if hw : w ∈ W2 then (hex_par2 w hw).choose else r2
  have hpar1_V1 : ∀ w ∈ W1, par1 w ∈ V1 := fun w hw => by
    simp only [par1, dif_pos hw]; exact (hex_par1 w hw).choose_spec.1
  have hpar1_adj : ∀ w ∈ W1, T.Adj (par1 w) w := fun w hw => by
    simp only [par1, dif_pos hw]; exact (hex_par1 w hw).choose_spec.2
  have hpar2_V2 : ∀ w ∈ W2, par2 w ∈ V2 := fun w hw => by
    simp only [par2, dif_pos hw]; exact (hex_par2 w hw).choose_spec.1
  have hpar2_adj : ∀ w ∈ W2, T.Adj (par2 w) w := fun w hw => by
    simp only [par2, dif_pos hw]; exact (hex_par2 w hw).choose_spec.2
  let V1' : Finset (Fin (k + 1)) := V1.filter fun v => ∃ w ∈ W1, par1 w = v
  let V2' : Finset (Fin (k + 1)) := V2.filter fun v => ∃ w ∈ W2, par2 w = v
  -- Uniqueness of depth-decreasing neighbor
  have hadj_up : ∀ u v : Fin (k + 1), T.Adj u v → T.dist r1 u + 1 = T.dist r1 v →
      (u = r1 ∧ v = r2) ∨ (u = r1 ∧ v ∈ V1) ∨ (u = r2 ∧ v ∈ V2) ∨
      (v ∈ W1 ∧ u = par1 v) ∨ (v ∈ W2 ∧ u = par2 v) := by
    intro u v huv hduv
    have hdv3 := hdist_le3 v
    have hdu : T.dist r1 u = 0 ∨ T.dist r1 u = 1 ∨ T.dist r1 u = 2 := by omega
    rcases hdu with hu0 | hu1 | hu2
    · have hur : u = r1 :=
        ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hu0).resolve_right
          (not_not.mpr (hT.connected r1 u))).symm
      subst u
      have hv1 : T.dist r1 v = 1 := by omega
      rcases (hdist1_iff v).mp hv1 with rfl | hvV1
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, hvV1⟩)
    · have hv2 : T.dist r1 v = 2 := by omega
      rcases (hdist1_iff u).mp hu1 with rfl | huV1
      · have hv_ne1 : v ≠ r1 := by intro h; rw [h, SimpleGraph.dist_self] at hv2; omega
        exact Or.inr (Or.inr (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hv_ne1⟩⟩))
      · have hv_notV2 : v ∉ V2 := by
          intro hvV2
          have hr2v : T.Adj r2 v := (Finset.mem_filter.mp hvV2).2.1
          have heq := tree_unique_parent_of_dist hT r1 v huv hr2v hduv (by omega)
          exact (Finset.mem_filter.mp huV1).2.2 heq
        have hvW1 : v ∈ W1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, hv_notV2⟩
        have heq := tree_unique_parent_of_dist hT r1 v huv (hpar1_adj v hvW1) hduv
          (by rw [hV1_dist _ (hpar1_V1 v hvW1)]; omega)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hvW1, heq⟩)))
    · have hv3 : T.dist r1 v = 3 := by omega
      have hvW2 : v ∈ W2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3⟩
      have heq := tree_unique_parent_of_dist hT r1 v huv (hpar2_adj v hvW2) hduv
        (by rw [hV2_dist _ (hpar2_V2 v hvW2)]; omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hvW2, heq⟩)))
  let D : Diam5Decomp T :=
    { r1 := r1
      r2 := r2
      adj_r := hadj_r
      V1 := V1
      V2 := V2
      W1 := W1
      W2 := W2
      V1' := V1'
      V2' := V2'
      par1 := par1
      par2 := par2
      hV1'_sub := Finset.filter_subset _ _
      hV2'_sub := Finset.filter_subset _ _
      hr_ne := hr_ne
      hr1_V1 := fun h => T.loopless.irrefl r1 (Finset.mem_filter.mp h).2.1
      hr1_V2 := fun h => (Finset.mem_filter.mp h).2.2 rfl
      hr1_W1 := fun h => by have := (Finset.mem_filter.mp h).2.1; simp [SimpleGraph.dist_self] at this
      hr1_W2 := fun h => by have := (Finset.mem_filter.mp h).2; simp [SimpleGraph.dist_self] at this
      hr2_V1 := fun h => (Finset.mem_filter.mp h).2.2 rfl
      hr2_V2 := fun h => T.loopless.irrefl r2 (Finset.mem_filter.mp h).2.1
      hr2_W1 := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
      hr2_W2 := fun h => by have := (Finset.mem_filter.mp h).2; omega
      hd_V1V2 := Finset.disjoint_left.mpr fun x h1 h2 => by
        have := hV1_dist x h1; have := hV2_dist x h2; omega
      hd_V1W1 := Finset.disjoint_left.mpr fun x h1 h2 => by
        have := hV1_dist x h1; have := (Finset.mem_filter.mp h2).2.1; omega
      hd_V1W2 := Finset.disjoint_left.mpr fun x h1 h2 => by
        have := hV1_dist x h1; have := (Finset.mem_filter.mp h2).2; omega
      hd_V2W1 := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2.2 h1
      hd_V2W2 := Finset.disjoint_left.mpr fun x h1 h2 => by
        have := hV2_dist x h1; have := (Finset.mem_filter.mp h2).2; omega
      hd_W1W2 := Finset.disjoint_left.mpr fun x h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
      hcover := fun x => by
        have hle := hdist_le3 x
        have hd : T.dist r1 x = 0 ∨ T.dist r1 x = 1 ∨ T.dist r1 x = 2 ∨ T.dist r1 x = 3 := by omega
        rcases hd with h0 | h1 | h2 | h3
        · left
          exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
            (not_not.mpr (hT.connected r1 x))).symm
        · rcases (hdist1_iff x).mp h1 with rfl | hx
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl hx))
        · by_cases hx2 : x ∈ V2
          · exact Or.inr (Or.inr (Or.inr (Or.inl hx2)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hx2⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)))))
      hadj_iff := fun u v => by
        constructor
        · intro huv
          rcases tree_adj_dist_cases hT r1 u v huv with h | h
          · rcases hadj_up u v huv h.symm with h1 | h2 | h3 | h4 | h5
            · exact Or.inl h1
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))))
          · rcases hadj_up v u huv.symm h.symm with h1 | h2 | h3 | h4 | h5
            · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))))))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩ |
            ⟨hv, rfl⟩ | ⟨hu, rfl⟩ | ⟨hv, rfl⟩ | ⟨hu, rfl⟩)
          · exact hadj_r
          · exact hadj_r.symm
          · exact (Finset.mem_filter.mp hv).2.1
          · exact (Finset.mem_filter.mp hu).2.1.symm
          · exact (Finset.mem_filter.mp hv).2.1
          · exact (Finset.mem_filter.mp hu).2.1.symm
          · exact hpar1_adj v hv
          · exact (hpar1_adj u hu).symm
          · exact hpar2_adj v hv
          · exact (hpar2_adj u hu).symm
      hpar1_mem := fun w hw => Finset.mem_filter.mpr ⟨hpar1_V1 w hw, w, hw, rfl⟩
      hpar2_mem := fun w hw => Finset.mem_filter.mpr ⟨hpar2_V2 w hw, w, hw, rfl⟩
      hV1'_has_child := fun v hv => (Finset.mem_filter.mp hv).2
      hV2'_has_child := fun v hv => (Finset.mem_filter.mp hv).2 }
  refine ⟨hk5, ?_⟩
  have hsum := D.card_sum
  by_cases hlt : 2 * (D.V2.card + D.W1.card) < k
  · exact ⟨D, hlt⟩
  · refine ⟨D.swap, ?_⟩
    change 2 * (D.V1.card + D.W2.card) < k
    omega

end TreeDecomp

section EmbeddingEngine

private lemma exists_inj_map_finset {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (A : Finset α) (B : Finset β) (hcard : A.card ≤ B.card) :
    ∃ f : α → β, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hcard
    have hBpos : 0 < B.card := by omega
    obtain ⟨b, hbB⟩ := Finset.card_pos.mp hBpos
    have hcard' : s.card ≤ (B.erase b).card := by
      rw [Finset.card_erase_of_mem hbB]
      omega
    obtain ⟨f, hfB, hfinj⟩ := ih (B.erase b) hcard'
    refine ⟨Function.update f a b, ?_, ?_⟩
    · intro x hx
      by_cases hxa : x = a
      · subst hxa; simp [hbB]
      · have hxs : x ∈ s := (Finset.mem_insert.mp hx).resolve_left hxa
        rw [Function.update_of_ne hxa]
        exact Finset.erase_subset b B (hfB x hxs)
    · intro x hx y hy hxy
      have hx' := Finset.mem_insert.mp hx
      have hy' := Finset.mem_insert.mp hy
      by_cases hxa : x = a
      · by_cases hya : y = a
        · rw [hxa, hya]
        · have hys : y ∈ s := hy'.resolve_left hya
          rw [hxa, Function.update_self, Function.update_of_ne hya] at hxy
          exact absurd hxy.symm (Finset.mem_erase.mp (hfB y hys)).1
      · by_cases hya : y = a
        · have hxs : x ∈ s := hx'.resolve_left hxa
          rw [hya, Function.update_self, Function.update_of_ne hxa] at hxy
          exact absurd hxy (Finset.mem_erase.mp (hfB x hxs)).1
        · have hxs : x ∈ s := hx'.resolve_left hxa
          have hys : y ∈ s := hy'.resolve_left hya
          rw [Function.update_of_ne hxa, Function.update_of_ne hya] at hxy
          exact hfinj hxs hys hxy

private lemma extend_into_target {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (U M : Finset α) (hdisj : Disjoint U M)
    (Target : Finset β) (f : α → β) (hfinj : Set.InjOn f (U : Set α))
    (p : α → α)
    (hdeg : ∀ x ∈ M, (U.image f ∩ (G.neighborFinset (f (p x)) ∩ Target)).card + M.card ≤
      (G.neighborFinset (f (p x)) ∩ Target).card) :
    ∃ g : α → β,
      (∀ u ∈ U, g u = f u) ∧
      (∀ x ∈ M, g x ∈ G.neighborFinset (f (p x)) ∩ Target) ∧
      Set.InjOn g ((U ∪ M : Finset α) : Set α) := by
  induction M using Finset.induction_on with
  | empty =>
    exact ⟨f, fun _ _ => rfl, by simp, by simpa using hfinj⟩
  | insert x s hx ih =>
    have hdisj_s : Disjoint U s := Disjoint.mono_right (Finset.subset_insert x s) hdisj
    have hdeg_s : ∀ z ∈ s, (U.image f ∩ (G.neighborFinset (f (p z)) ∩ Target)).card + s.card ≤
        (G.neighborFinset (f (p z)) ∩ Target).card := by
      intro z hz
      have h1 := hdeg z (Finset.mem_insert_of_mem hz)
      rw [Finset.card_insert_of_notMem hx] at h1
      omega
    obtain ⟨g, hgU, hgs, hginj⟩ := ih hdisj_s hdeg_s
    let S_av : Finset β := G.neighborFinset (f (p x)) ∩ Target
    have hUimg : U.image g = U.image f := Finset.image_congr hgU
    have hsub : (U ∪ s).image g ∩ S_av ⊆ (U.image f ∩ S_av) ∪ s.image g := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyimg, hyS⟩
      rw [Finset.image_union, hUimg] at hyimg
      rcases Finset.mem_union.mp hyimg with hyU | hys
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyU, hyS⟩)
      · exact Finset.mem_union_right _ hys
    have hcard_occ : ((U ∪ s).image g ∩ S_av).card < S_av.card := by
      have h1 : ((U ∪ s).image g ∩ S_av).card ≤ (U.image f ∩ S_av).card + s.card := by
        calc ((U ∪ s).image g ∩ S_av).card
            ≤ ((U.image f ∩ S_av) ∪ s.image g).card := Finset.card_le_card hsub
          _ ≤ (U.image f ∩ S_av).card + (s.image g).card := Finset.card_union_le _ _
          _ ≤ (U.image f ∩ S_av).card + s.card := by
              have := Finset.card_image_le (f := g) (s := s); omega
      have h2 := hdeg x (Finset.mem_insert_self x s)
      rw [Finset.card_insert_of_notMem hx] at h2
      dsimp only [S_av] at h1 ⊢
      omega
    have hdiff : (S_av \ (U ∪ s).image g).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff]
      omega
    obtain ⟨y, hy⟩ := hdiff
    have hyS : y ∈ S_av := (Finset.mem_sdiff.mp hy).1
    have hynot : y ∉ (U ∪ s).image g := (Finset.mem_sdiff.mp hy).2
    have hxU : x ∉ U := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self x s)
    refine ⟨Function.update g x y, ?_, ?_, ?_⟩
    · intro u hu
      have hux : u ≠ x := fun h => hxU (h ▸ hu)
      rw [Function.update_of_ne hux, hgU u hu]
    · intro z hz
      by_cases hzx : z = x
      · subst hzx; simpa only [Function.update_self] using hyS
      · have hzs : z ∈ s := (Finset.mem_insert.mp hz).resolve_left hzx
        rw [Function.update_of_ne hzx]
        exact hgs z hzs
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_insert] at ha hb
      by_cases hax : a = x
      · by_cases hbx : b = x
        · rw [hax, hbx]
        · have hbUs : b ∈ U ∪ s := by
            rw [Finset.mem_union]; rcases hb with h | h | h
            · exact Or.inl h
            · exact absurd h hbx
            · exact Or.inr h
          rw [hax, Function.update_self, Function.update_of_ne hbx] at hab
          exact absurd (Finset.mem_image_of_mem g hbUs) (hab ▸ hynot)
      · by_cases hbx : b = x
        · have haUs : a ∈ U ∪ s := by
            rw [Finset.mem_union]; rcases ha with h | h | h
            · exact Or.inl h
            · exact absurd h hax
            · exact Or.inr h
          rw [hbx, Function.update_self, Function.update_of_ne hax] at hab
          exact absurd (Finset.mem_image_of_mem g haUs) (hab.symm ▸ hynot)
        · have haUs : a ∈ U ∪ s := by
            rw [Finset.mem_union]; rcases ha with h | h | h
            · exact Or.inl h
            · exact absurd h hax
            · exact Or.inr h
          have hbUs : b ∈ U ∪ s := by
            rw [Finset.mem_union]; rcases hb with h | h | h
            · exact Or.inl h
            · exact absurd h hbx
            · exact Or.inr h
          rw [Function.update_of_ne hax, Function.update_of_ne hbx] at hab
          exact hginj haUs hbUs hab

/-- Universal leaf-extension lemma (eq. (1) in Piguet-Stein):
    Any partial embedding on `U` whose complement consists of leaves of `T`
    whose unique neighbors lie in `U` and map into vertices of degree >= k
    extends to a full `T.Copy G`. -/
private lemma extend_leaves_to_copy {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1)))
    (U : Finset (Fin (k + 1))) (f : Fin (k + 1) → Fin n)
    (hfinj : Set.InjOn f (U : Set (Fin (k + 1))))
    (hfadj : ∀ u ∈ U, ∀ v ∈ U, T.Adj u v → G.Adj (f u) (f v))
    (p : Fin (k + 1) → Fin (k + 1))
    (hpU : ∀ x, x ∉ U → p x ∈ U)
    (hpdeg : ∀ x, x ∉ U → k ≤ G.degree (f (p x)))
    (hleaf : ∀ x, x ∉ U → ∀ y, T.Adj x y → y = p x) :
    Nonempty (T.Copy G) := by
  classical
  let M : Finset (Fin (k + 1)) := Finset.univ \ U
  have hdisj : Disjoint U M := Finset.disjoint_sdiff
  have hunion : U ∪ M = Finset.univ := by ext x; simp [M]
  have hcard_sum : U.card + M.card = k + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ x ∈ M,
      (U.image f ∩ (G.neighborFinset (f (p x)) ∩ Finset.univ)).card + M.card ≤
      (G.neighborFinset (f (p x)) ∩ Finset.univ).card := by
    intro x hx
    have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
    have hpxU : p x ∈ U := hpU x hxU
    have hnotmem : f (p x) ∉ G.neighborFinset (f (p x)) := by
      simp [SimpleGraph.mem_neighborFinset]
    have hsub : U.image f ∩ G.neighborFinset (f (p x)) ⊆ (U.erase (p x)).image f := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyU, hyN⟩
      obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hyU
      have hne : u ≠ p x := fun h => hnotmem (h ▸ hyN)
      exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hne, huU⟩, rfl⟩
    have hle1 : (U.image f ∩ G.neighborFinset (f (p x))).card ≤ U.card - 1 := by
      calc (U.image f ∩ G.neighborFinset (f (p x))).card
          ≤ ((U.erase (p x)).image f).card := Finset.card_le_card hsub
        _ ≤ (U.erase (p x)).card := Finset.card_image_le
        _ = U.card - 1 := Finset.card_erase_of_mem hpxU
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨p x, hpxU⟩
    rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    have hdk := hpdeg x hxU
    omega
  obtain ⟨g, hgU, hgM, hginj⟩ := extend_into_target G U M hdisj Finset.univ f hfinj p hdeg
  have hginj_all : Function.Injective g := by
    intro a b hab
    exact hginj (by rw [Finset.mem_coe, hunion]; exact Finset.mem_univ a)
      (by rw [Finset.mem_coe, hunion]; exact Finset.mem_univ b) hab
  refine ⟨⟨⟨g, ?_⟩, hginj_all⟩⟩
  intro a b hab
  by_cases ha : a ∈ U
  · by_cases hb : b ∈ U
    · rw [hgU a ha, hgU b hb]
      exact hfadj a ha b hb hab
    · have hpa : a = p b := hleaf b hb a hab.symm
      have hbM : b ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
      have hgb := hgM b hbM
      rw [Finset.inter_univ, SimpleGraph.mem_neighborFinset] at hgb
      rw [hgU a ha, hpa]
      exact hgb
  · have hpb : b = p a := hleaf a ha b hab
    have haM : a ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
    have hga := hgM a haM
    rw [Finset.inter_univ, SimpleGraph.mem_neighborFinset] at hga
    rw [hpb, hgU (p a) (hpU a ha)]
    exact hga.symm

private def Diam5Decomp.leafParent {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) (x : Fin (k + 1)) : Fin (k + 1) :=
  if x ∈ D.W1 then D.par1 x
  else if x ∈ D.W2 then D.par2 x
  else if x ∈ D.V1 then D.r1
  else D.r2

private lemma Diam5Decomp.leafParent_W1 {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) {x : Fin (k + 1)} (hx : x ∈ D.W1) : D.leafParent x = D.par1 x := by
  simp [Diam5Decomp.leafParent, hx]

private lemma Diam5Decomp.leafParent_W2 {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) {x : Fin (k + 1)} (hx : x ∈ D.W2) : D.leafParent x = D.par2 x := by
  have h1 : x ∉ D.W1 := Finset.disjoint_right.mp D.hd_W1W2 hx
  simp [Diam5Decomp.leafParent, h1, hx]

private lemma Diam5Decomp.leafParent_V1 {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) {x : Fin (k + 1)} (hx : x ∈ D.V1) : D.leafParent x = D.r1 := by
  have h1 : x ∉ D.W1 := Finset.disjoint_left.mp D.hd_V1W1 hx
  have h2 : x ∉ D.W2 := Finset.disjoint_left.mp D.hd_V1W2 hx
  simp [Diam5Decomp.leafParent, h1, h2, hx]

private lemma Diam5Decomp.leafParent_V2 {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) {x : Fin (k + 1)} (hx : x ∈ D.V2) : D.leafParent x = D.r2 := by
  have h1 : x ∉ D.W1 := Finset.disjoint_left.mp D.hd_V2W1 hx
  have h2 : x ∉ D.W2 := Finset.disjoint_left.mp D.hd_V2W2 hx
  have h3 : x ∉ D.V1 := Finset.disjoint_right.mp D.hd_V1V2 hx
  simp [Diam5Decomp.leafParent, h1, h2, h3]

private lemma Diam5Decomp.adj_eq_leafParent {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) {x : Fin (k + 1)}
    (hx : x ∈ D.W1 ∨ x ∈ D.W2 ∨ (x ∈ D.V1 ∧ x ∉ D.V1') ∨ (x ∈ D.V2 ∧ x ∉ D.V2')) :
    ∀ y, T.Adj x y → y = D.leafParent x := by
  intro y hxy
  rw [D.hadj_iff] at hxy
  rcases hx with hxW1 | hxW2 | ⟨hxV1, hxV1'⟩ | ⟨hxV2, hxV2'⟩
  · have hlp : D.leafParent x = D.par1 x := by simp [Diam5Decomp.leafParent, hxW1]
    rw [hlp]
    rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hxV1⟩ | ⟨rfl, _⟩ | ⟨_, hxV2⟩ |
        ⟨hyW1, hpar⟩ | ⟨_, rfl⟩ | ⟨hyW2, hpar⟩ | ⟨hxW2, _⟩
    · exact absurd hxW1 D.hr1_W1
    · exact absurd hxW1 D.hr2_W1
    · exact absurd hxW1 D.hr1_W1
    · exact absurd hxW1 (Finset.disjoint_left.mp D.hd_V1W1 hxV1)
    · exact absurd hxW1 D.hr2_W1
    · exact absurd hxW1 (Finset.disjoint_left.mp D.hd_V2W1 hxV2)
    · exact absurd hxW1 (Finset.disjoint_left.mp D.hd_V1W1
        (D.hV1'_sub (hpar ▸ D.hpar1_mem y hyW1)))
    · rfl
    · exact absurd hxW1 (Finset.disjoint_left.mp D.hd_V2W1
        (D.hV2'_sub (hpar ▸ D.hpar2_mem y hyW2)))
    · exact absurd hxW2 (Finset.disjoint_left.mp D.hd_W1W2 hxW1)
  · have hxW1 : x ∉ D.W1 := Finset.disjoint_right.mp D.hd_W1W2 hxW2
    have hlp : D.leafParent x = D.par2 x := by simp [Diam5Decomp.leafParent, hxW1, hxW2]
    rw [hlp]
    rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hxV1⟩ | ⟨rfl, _⟩ | ⟨_, hxV2⟩ |
        ⟨hyW1, hpar⟩ | ⟨hxW1', _⟩ | ⟨hyW2, hpar⟩ | ⟨_, rfl⟩
    · exact absurd hxW2 D.hr1_W2
    · exact absurd hxW2 D.hr2_W2
    · exact absurd hxW2 D.hr1_W2
    · exact absurd hxW2 (Finset.disjoint_left.mp D.hd_V1W2 hxV1)
    · exact absurd hxW2 D.hr2_W2
    · exact absurd hxW2 (Finset.disjoint_left.mp D.hd_V2W2 hxV2)
    · exact absurd hxW2 (Finset.disjoint_left.mp D.hd_V1W2
        (D.hV1'_sub (hpar ▸ D.hpar1_mem y hyW1)))
    · exact absurd hxW1' hxW1
    · exact absurd hxW2 (Finset.disjoint_left.mp D.hd_V2W2
        (D.hV2'_sub (hpar ▸ D.hpar2_mem y hyW2)))
    · rfl
  · have hxW1 : x ∉ D.W1 := Finset.disjoint_left.mp D.hd_V1W1 hxV1
    have hxW2 : x ∉ D.W2 := Finset.disjoint_left.mp D.hd_V1W2 hxV1
    have hlp : D.leafParent x = D.r1 := by simp [Diam5Decomp.leafParent, hxW1, hxW2, hxV1]
    rw [hlp]
    rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hxV2⟩ |
        ⟨hyW1, hpar⟩ | ⟨hxW1', _⟩ | ⟨hyW2, hpar⟩ | ⟨hxW2', _⟩
    · exact absurd hxV1 D.hr1_V1
    · exact absurd hxV1 D.hr2_V1
    · exact absurd hxV1 D.hr1_V1
    · rfl
    · exact absurd hxV1 D.hr2_V1
    · exact absurd hxV2 (Finset.disjoint_left.mp D.hd_V1V2 hxV1)
    · exact absurd (hpar ▸ D.hpar1_mem y hyW1) hxV1'
    · exact absurd hxW1' hxW1
    · exact absurd (D.hV2'_sub (hpar ▸ D.hpar2_mem y hyW2)) (Finset.disjoint_left.mp D.hd_V1V2 hxV1)
    · exact absurd hxW2' hxW2
  · have hxW1 : x ∉ D.W1 := Finset.disjoint_left.mp D.hd_V2W1 hxV2
    have hxW2 : x ∉ D.W2 := Finset.disjoint_left.mp D.hd_V2W2 hxV2
    have hxV1 : x ∉ D.V1 := Finset.disjoint_right.mp D.hd_V1V2 hxV2
    have hlp : D.leafParent x = D.r2 := by simp [Diam5Decomp.leafParent, hxW1, hxW2, hxV1]
    rw [hlp]
    rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hxV1'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨hyW1, hpar⟩ | ⟨hxW1', _⟩ | ⟨hyW2, hpar⟩ | ⟨hxW2', _⟩
    · exact absurd hxV2 D.hr1_V2
    · exact absurd hxV2 D.hr2_V2
    · exact absurd hxV2 D.hr1_V2
    · exact absurd hxV1' hxV1
    · exact absurd hxV2 D.hr2_V2
    · rfl
    · exact absurd (D.hV1'_sub (hpar ▸ D.hpar1_mem y hyW1)) hxV1
    · exact absurd hxW1' hxW1
    · exact absurd (hpar ▸ D.hpar2_mem y hyW2) hxV2'
    · exact absurd hxW2' hxW2

end EmbeddingEngine

section EdgeCount

private def eCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) : ℕ :=
  ∑ x ∈ X, (G.neighborFinset x ∩ Y).card

private lemma eCount_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) : eCount G X Y = eCount G Y X := by
  calc eCount G X Y
      = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
    _ = ∑ y ∈ Y, ∑ x ∈ X, if G.Adj x y then 1 else 0 := Finset.sum_comm
    _ = eCount G Y X := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]

private lemma eCount_union_left {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X1 X2 Y : Finset (Fin n)} (h : Disjoint X1 X2) :
    eCount G (X1 ∪ X2) Y = eCount G X1 Y + eCount G X2 Y :=
  Finset.sum_union h

private lemma eCount_union_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y1 Y2 : Finset (Fin n)} (h : Disjoint Y1 Y2) :
    eCount G X (Y1 ∪ Y2) = eCount G X Y1 + eCount G X Y2 := by
  rw [eCount_comm, eCount_union_left G h, eCount_comm G Y1 X, eCount_comm G Y2 X]

private lemma eCount_eq_zero_of_no_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (h : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    eCount G X Y = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rcases Finset.mem_inter.mp hy with ⟨hyN, hyY⟩
  exact h x hx y hyY ((SimpleGraph.mem_neighborFinset G x y).1 hyN)

private lemma eCount_univ_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) : eCount G X Finset.univ = ∑ x ∈ X, G.degree x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]

private lemma eCount_mono_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y1 Y2 : Finset (Fin n)} (h : Y1 ⊆ Y2) :
    eCount G X Y1 ≤ eCount G X Y2 :=
  Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.inter_subset_inter_left h)

end EdgeCount

section MainProof

/-- Embedding helper for Claim 1 (B independent) and Claim 8 (deg_L(N~) < k/4):
    Given adjacent `u, v` with `f(r1) = u`, `f(r2) = v`, `S1 ⊆ V1` embedded into `N(u) ∩ L \ {v}`,
    `S2 ⊆ V2` embedded into `N(v) ∩ L \ ({u} ∪ f(S1))`,
    provided every leaf outside `{r1, r2} ∪ S1 ∪ S2` has its parent in `{r1, r2} ∪ S1 ∪ S2` mapped to L. -/
private lemma embed_two_stars {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1))) (D : Diam5Decomp T)
    (L : Finset (Fin n)) (hLdeg : ∀ z ∈ L, k ≤ G.degree z)
    (S1 S2 : Finset (Fin (k + 1)))
    (hS1_sub : S1 ⊆ D.V1) (hS2_sub : S2 ⊆ D.V2)
    (hV1'_S1 : D.V1' ⊆ S1) (hV2'_S2 : D.V2' ⊆ S2)
    (u v : Fin n) (huv : G.Adj u v)
    (hu_need : S1 ≠ D.V1 → u ∈ L) (hv_need : S2 ≠ D.V2 → v ∈ L)
    (h1 : S1.card ≤ ((G.neighborFinset u ∩ L).erase v).card)
    (h2 : S1.card + S2.card ≤ ((G.neighborFinset v ∩ L).erase u).card) :
    Nonempty (T.Copy G) := by
  classical
  have : Nonempty (Fin n) := ⟨u⟩
  obtain ⟨f1, hf1B, hf1inj⟩ := exists_inj_map_finset S1 ((G.neighborFinset u ∩ L).erase v) h1
  let B2 : Finset (Fin n) := ((G.neighborFinset v ∩ L).erase u) \ S1.image f1
  have hB2_card : S2.card ≤ B2.card := by
    have hle : (S1.image f1).card ≤ S1.card := Finset.card_image_le
    have hsd : ((G.neighborFinset v ∩ L).erase u).card - (S1.image f1).card ≤ B2.card := by
      dsimp only [B2]
      rw [Finset.card_sdiff]
      have : (S1.image f1 ∩ (G.neighborFinset v ∩ L).erase u).card ≤ (S1.image f1).card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    omega
  obtain ⟨f2, hf2B, hf2inj⟩ := exists_inj_map_finset S2 B2 hB2_card
  let U : Finset (Fin (k + 1)) := insert D.r1 (insert D.r2 (S1 ∪ S2))
  let f : Fin (k + 1) → Fin n := fun x =>
    if x = D.r1 then u
    else if x = D.r2 then v
    else if x ∈ S1 then f1 x
    else f2 x
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hr1_S1 : D.r1 ∉ S1 := fun h => D.hr1_V1 (hS1_sub h)
  have hr1_S2 : D.r1 ∉ S2 := fun h => D.hr1_V2 (hS2_sub h)
  have hr2_S1 : D.r2 ∉ S1 := fun h => D.hr2_V1 (hS1_sub h)
  have hr2_S2 : D.r2 ∉ S2 := fun h => D.hr2_V2 (hS2_sub h)
  have hd_S1S2 : Disjoint S1 S2 := Disjoint.mono hS1_sub hS2_sub D.hd_V1V2
  have hf_r1 : f D.r1 = u := by simp [f]
  have hf_r2 : f D.r2 = v := by simp [f, D.hr_ne.symm]
  have hf_S1 : ∀ x ∈ S1, f x = f1 x := fun x hx => by
    have h1 : x ≠ D.r1 := fun h => hr1_S1 (h ▸ hx)
    have h2 : x ≠ D.r2 := fun h => hr2_S1 (h ▸ hx)
    simp [f, h1, h2, hx]
  have hf_S2 : ∀ x ∈ S2, f x = f2 x := fun x hx => by
    have h1 : x ≠ D.r1 := fun h => hr1_S2 (h ▸ hx)
    have h2 : x ≠ D.r2 := fun h => hr2_S2 (h ▸ hx)
    have h3 : x ∉ S1 := Finset.disjoint_right.mp hd_S1S2 hx
    simp [f, h1, h2, h3]
  have hf1_ne_u : ∀ x ∈ S1, f1 x ≠ u := fun x hx h => by
    have hmem := (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B x hx)).2).1
    exact G.loopless.irrefl u (h ▸ (SimpleGraph.mem_neighborFinset G u _).1 hmem)
  have hf1_ne_v : ∀ x ∈ S1, f1 x ≠ v := fun x hx => (Finset.mem_erase.mp (hf1B x hx)).1
  have hf2_ne_u : ∀ x ∈ S2, f2 x ≠ u := fun x hx =>
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hf2B x hx)).1).1
  have hf2_ne_v : ∀ x ∈ S2, f2 x ≠ v := fun x hx h => by
    have hmem := (Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hf2B x hx)).1).2).1
    exact G.loopless.irrefl v (h ▸ (SimpleGraph.mem_neighborFinset G v _).1 hmem)
  have hf2_ne_f1 : ∀ x ∈ S1, ∀ y ∈ S2, f1 x ≠ f2 y := fun x hx y hy h =>
    (Finset.mem_sdiff.mp (hf2B y hy)).2 (h ▸ Finset.mem_image_of_mem f1 hx)
  have hfinj : Set.InjOn f (U : Set (Fin (k + 1))) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · rfl
    · rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · rw [hf_r1, hf_r2] at hab; exact absurd hab hne_uv
      · rcases Finset.mem_union.mp hb2 with hbS1 | hbS2
        · rw [hf_r1, hf_S1 b hbS1] at hab; exact absurd hab.symm (hf1_ne_u b hbS1)
        · rw [hf_r1, hf_S2 b hbS2] at hab; exact absurd hab.symm (hf2_ne_u b hbS2)
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · rw [hf_r1, hf_r2] at hab; exact absurd hab.symm hne_uv
      · rcases Finset.mem_union.mp ha2 with haS1 | haS2
        · rw [hf_r1, hf_S1 a haS1] at hab; exact absurd hab (hf1_ne_u a haS1)
        · rw [hf_r1, hf_S2 a haS2] at hab; exact absurd hab (hf2_ne_u a haS2)
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;>
      rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · rfl
      · rcases Finset.mem_union.mp hb2 with hbS1 | hbS2
        · rw [hf_r2, hf_S1 b hbS1] at hab; exact absurd hab.symm (hf1_ne_v b hbS1)
        · rw [hf_r2, hf_S2 b hbS2] at hab; exact absurd hab.symm (hf2_ne_v b hbS2)
      · rcases Finset.mem_union.mp ha2 with haS1 | haS2
        · rw [hf_r2, hf_S1 a haS1] at hab; exact absurd hab (hf1_ne_v a haS1)
        · rw [hf_r2, hf_S2 a haS2] at hab; exact absurd hab (hf2_ne_v a haS2)
      · rcases Finset.mem_union.mp ha2 with haS1 | haS2 <;>
        rcases Finset.mem_union.mp hb2 with hbS1 | hbS2
        · rw [hf_S1 a haS1, hf_S1 b hbS1] at hab; exact hf1inj haS1 hbS1 hab
        · rw [hf_S1 a haS1, hf_S2 b hbS2] at hab; exact absurd hab (hf2_ne_f1 a haS1 b hbS2)
        · rw [hf_S2 a haS2, hf_S1 b hbS1] at hab; exact absurd hab.symm (hf2_ne_f1 b hbS1 a haS2)
        · rw [hf_S2 a haS2, hf_S2 b hbS2] at hab; exact hf2inj haS2 hbS2 hab
  have hU_noW1 : ∀ x ∈ U, x ∉ D.W1 := fun x hx hxW1 => by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact D.hr1_W1 hxW1
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact D.hr2_W1 hxW1
      · rcases Finset.mem_union.mp hx2 with hxS1 | hxS2
        · exact Finset.disjoint_left.mp D.hd_V1W1 (hS1_sub hxS1) hxW1
        · exact Finset.disjoint_left.mp D.hd_V2W1 (hS2_sub hxS2) hxW1
  have hU_noW2 : ∀ x ∈ U, x ∉ D.W2 := fun x hx hxW2 => by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact D.hr1_W2 hxW2
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact D.hr2_W2 hxW2
      · rcases Finset.mem_union.mp hx2 with hxS1 | hxS2
        · exact Finset.disjoint_left.mp D.hd_V1W2 (hS1_sub hxS1) hxW2
        · exact Finset.disjoint_left.mp D.hd_V2W2 (hS2_sub hxS2) hxW2
  have hfadj : ∀ a ∈ U, ∀ b ∈ U, T.Adj a b → G.Adj (f a) (f b) := by
    intro a ha b hb hab
    rw [D.hadj_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hbV1⟩ | ⟨rfl, haV1⟩ |
        ⟨rfl, hbV2⟩ | ⟨rfl, haV2⟩ | ⟨hbW1, _⟩ | ⟨haW1, _⟩ | ⟨hbW2, _⟩ | ⟨haW2, _⟩
    · rw [hf_r1, hf_r2]; exact huv
    · rw [hf_r1, hf_r2]; exact huv.symm
    · have hbS1 : b ∈ S1 := by
        rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact absurd hbV1 D.hr1_V1
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact absurd hbV1 D.hr2_V1
          · rcases Finset.mem_union.mp hb2 with h | h
            · exact h
            · exact absurd (hS2_sub h) (Finset.disjoint_left.mp D.hd_V1V2 hbV1)
      rw [hf_r1, hf_S1 b hbS1]
      exact (SimpleGraph.mem_neighborFinset G u _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B b hbS1)).2).1
    · have haS1 : a ∈ S1 := by
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · exact absurd haV1 D.hr1_V1
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · exact absurd haV1 D.hr2_V1
          · rcases Finset.mem_union.mp ha2 with h | h
            · exact h
            · exact absurd (hS2_sub h) (Finset.disjoint_left.mp D.hd_V1V2 haV1)
      rw [hf_r1, hf_S1 a haS1]
      exact ((SimpleGraph.mem_neighborFinset G u _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B a haS1)).2).1).symm
    · have hbS2 : b ∈ S2 := by
        rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact absurd hbV2 D.hr1_V2
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact absurd hbV2 D.hr2_V2
          · rcases Finset.mem_union.mp hb2 with h | h
            · exact absurd (hS1_sub h) (Finset.disjoint_right.mp D.hd_V1V2 hbV2)
            · exact h
      rw [hf_r2, hf_S2 b hbS2]
      exact (SimpleGraph.mem_neighborFinset G v _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hf2B b hbS2)).1).2).1
    · have haS2 : a ∈ S2 := by
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · exact absurd haV2 D.hr1_V2
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · exact absurd haV2 D.hr2_V2
          · rcases Finset.mem_union.mp ha2 with h | h
            · exact absurd (hS1_sub h) (Finset.disjoint_right.mp D.hd_V1V2 haV2)
            · exact h
      rw [hf_r2, hf_S2 a haS2]
      exact ((SimpleGraph.mem_neighborFinset G v _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hf2B a haS2)).1).2).1).symm
    · exact absurd hbW1 (hU_noW1 b hb)
    · exact absurd haW1 (hU_noW1 a ha)
    · exact absurd hbW2 (hU_noW2 b hb)
    · exact absurd haW2 (hU_noW2 a ha)
  have hnotU : ∀ x, x ∉ U →
      x ∈ D.W1 ∨ x ∈ D.W2 ∨ (x ∈ D.V1 ∧ x ∉ D.V1') ∨ (x ∈ D.V2 ∧ x ∉ D.V2') := by
    intro x hx
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact absurd (Finset.mem_insert_self _ _) hx
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hx
    · right; right; left
      refine ⟨hxV1, fun hx' => hx (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hV1'_S1 hx'))))⟩
    · right; right; right
      refine ⟨hxV2, fun hx' => hx (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hV2'_S2 hx'))))⟩
    · exact Or.inl hxW1
    · exact Or.inr (Or.inl hxW2)
  refine extend_leaves_to_copy G T U f hfinj hfadj D.leafParent ?_ ?_ ?_
  · intro x hx
    rcases hnotU x hx with hxW1 | hxW2 | ⟨hxV1, _⟩ | ⟨hxV2, _⟩
    · rw [D.leafParent_W1 hxW1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (hV1'_S1 (D.hpar1_mem x hxW1))))
    · rw [D.leafParent_W2 hxW2]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (hV2'_S2 (D.hpar2_mem x hxW2))))
    · rw [D.leafParent_V1 hxV1]
      exact Finset.mem_insert_self _ _
    · rw [D.leafParent_V2 hxV2]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro x hx
    rcases hnotU x hx with hxW1 | hxW2 | ⟨hxV1, _⟩ | ⟨hxV2, _⟩
    · rw [D.leafParent_W1 hxW1]
      have hpS1 : D.par1 x ∈ S1 := hV1'_S1 (D.hpar1_mem x hxW1)
      rw [hf_S1 _ hpS1]
      exact hLdeg _ (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B _ hpS1)).2).2
    · rw [D.leafParent_W2 hxW2]
      have hpS2 : D.par2 x ∈ S2 := hV2'_S2 (D.hpar2_mem x hxW2)
      rw [hf_S2 _ hpS2]
      exact hLdeg _ (Finset.mem_inter.mp (Finset.mem_erase.mp
        (Finset.mem_sdiff.mp (hf2B _ hpS2)).1).2).2
    · rw [D.leafParent_V1 hxV1, hf_r1]
      have hne : S1 ≠ D.V1 := fun h =>
        hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (h ▸ hxV1))))
      exact hLdeg u (hu_need hne)
    · rw [D.leafParent_V2 hxV2, hf_r2]
      have hne : S2 ≠ D.V2 := fun h =>
        hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (h ▸ hxV2))))
      exact hLdeg v (hv_need hne)
  · intro x hx
    exact D.adj_eq_leafParent (hnotU x hx)

/-- Embedding helper for Claim 3 (e(X,C)=0) and Claim 5 (|V1'| >= k/4):
    Map `r1 ↦ u ∈ L`, `r2 ↦ v`, embed `V1'` into `(N(u) ∩ (C ∪ L)).erase v`,
    then embed `W1^C ∪ V2` into `L` using `extend_into_target`. -/
private lemma embed_via_CL {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1))) (D : Diam5Decomp T)
    (L C : Finset (Fin n)) (hLC_disj : Disjoint L C)
    (hLdeg : ∀ z ∈ L, k ≤ G.degree z)
    (hCdeg : ∀ z ∈ C, k ≤ 2 * (G.neighborFinset z ∩ L).card)
    (hRQ : 2 * (D.V2.card + D.W1.card) < k)
    (u v : Fin n) (huL : u ∈ L) (huv : G.Adj u v)
    (hv_degL : k ≤ 2 * (G.neighborFinset v ∩ L).card)
    (hv_avoid_C : ∀ z ∈ C, v ∉ G.neighborFinset z)
    (hu_cap : D.V1'.card ≤ ((G.neighborFinset u ∩ (C ∪ L)).erase v).card) :
    Nonempty (T.Copy G) := by
  classical
  have : Nonempty (Fin n) := ⟨u⟩
  obtain ⟨f1, hf1B, hf1inj⟩ := exists_inj_map_finset D.V1' ((G.neighborFinset u ∩ (C ∪ L)).erase v) hu_cap
  let U0 : Finset (Fin (k + 1)) := insert D.r1 (insert D.r2 D.V1')
  let f0 : Fin (k + 1) → Fin n := fun x =>
    if x = D.r1 then u
    else if x = D.r2 then v
    else f1 x
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hr1_V1' : D.r1 ∉ D.V1' := fun h => D.hr1_V1 (D.hV1'_sub h)
  have hr2_V1' : D.r2 ∉ D.V1' := fun h => D.hr2_V1 (D.hV1'_sub h)
  have hf0_r1 : f0 D.r1 = u := by simp [f0]
  have hf0_r2 : f0 D.r2 = v := by simp [f0, D.hr_ne.symm]
  have hf0_V1' : ∀ x ∈ D.V1', f0 x = f1 x := fun x hx => by
    have h1 : x ≠ D.r1 := fun h => hr1_V1' (h ▸ hx)
    have h2 : x ≠ D.r2 := fun h => hr2_V1' (h ▸ hx)
    simp [f0, h1, h2]
  have hf1_ne_u : ∀ x ∈ D.V1', f1 x ≠ u := fun x hx h => by
    have hmem := (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B x hx)).2).1
    exact G.loopless.irrefl u (h ▸ (SimpleGraph.mem_neighborFinset G u _).1 hmem)
  have hf1_ne_v : ∀ x ∈ D.V1', f1 x ≠ v := fun x hx => (Finset.mem_erase.mp (hf1B x hx)).1
  have hf0inj : Set.InjOn f0 (U0 : Set (Fin (k + 1))) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · rfl
    · rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · rw [hf0_r1, hf0_r2] at hab; exact absurd hab hne_uv
      · rw [hf0_r1, hf0_V1' b hb2] at hab; exact absurd hab.symm (hf1_ne_u b hb2)
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · rw [hf0_r1, hf0_r2] at hab; exact absurd hab.symm hne_uv
      · rw [hf0_r1, hf0_V1' a ha2] at hab; exact absurd hab (hf1_ne_u a ha2)
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;>
      rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · rfl
      · rw [hf0_r2, hf0_V1' b hb2] at hab; exact absurd hab.symm (hf1_ne_v b hb2)
      · rw [hf0_r2, hf0_V1' a ha2] at hab; exact absurd hab (hf1_ne_v a ha2)
      · rw [hf0_V1' a ha2, hf0_V1' b hb2] at hab; exact hf1inj ha2 hb2 hab
  let V1C : Finset (Fin (k + 1)) := D.V1'.filter fun x => f1 x ∈ C
  let V1L : Finset (Fin (k + 1)) := D.V1'.filter fun x => f1 x ∈ L
  have hV1'_part : ∀ x ∈ D.V1', f1 x ∈ C ∨ f1 x ∈ L := fun x hx =>
    Finset.mem_union.mp (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B x hx)).2).2
  let W1C : Finset (Fin (k + 1)) := D.W1.filter fun w => D.par1 w ∈ V1C
  let M1 : Finset (Fin (k + 1)) := W1C ∪ D.V2
  have hdisj_U0M1 : Disjoint U0 M1 := by
    rw [Finset.disjoint_left]
    intro x hxU hxM
    rcases Finset.mem_union.mp hxM with hxW1C | hxV2
    · have hxW1 : x ∈ D.W1 := (Finset.mem_filter.mp hxW1C).1
      rcases Finset.mem_insert.mp hxU with rfl | hx1
      · exact D.hr1_W1 hxW1
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact D.hr2_W1 hxW1
        · exact Finset.disjoint_left.mp D.hd_V1W1 (D.hV1'_sub hx2) hxW1
    · rcases Finset.mem_insert.mp hxU with rfl | hx1
      · exact D.hr1_V2 hxV2
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact D.hr2_V2 hxV2
        · exact Finset.disjoint_left.mp D.hd_V1V2 (D.hV1'_sub hx2) hxV2
  have hV1L_W1C : V1L.card + W1C.card ≤ D.W1.card := by
    let W1L := D.W1.filter fun w => D.par1 w ∈ V1L
    have h1 : V1L.card ≤ W1L.card := D.card_le_children1 V1L (Finset.filter_subset _ _)
    have hdisjW : Disjoint W1L W1C := by
      rw [Finset.disjoint_left]
      intro w hwL hwC
      have hLmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hwL).2).2
      have hCmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hwC).2).2
      exact Finset.disjoint_left.mp hLC_disj hLmem hCmem
    have hsubW : W1L ∪ W1C ⊆ D.W1 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcardW : W1L.card + W1C.card ≤ D.W1.card := by
      rw [← Finset.card_union_of_disjoint hdisjW]
      exact Finset.card_le_card hsubW
    omega
  have hM1_card : M1.card = W1C.card + D.V2.card := by
    refine Finset.card_union_of_disjoint ?_
    exact Disjoint.mono_left (Finset.filter_subset _ _) D.hd_V2W1.symm
  let p1 : Fin (k + 1) → Fin (k + 1) := fun x => if x ∈ W1C then D.par1 x else D.r2
  have hp1_pos : ∀ x ∈ W1C, p1 x = D.par1 x := fun x hx => by simp [p1, hx]
  have hp1_neg : ∀ x, x ∉ W1C → p1 x = D.r2 := fun x hx => by simp [p1, hx]
  have hdeg_M1 : ∀ x ∈ M1,
      (U0.image f0 ∩ (G.neighborFinset (f0 (p1 x)) ∩ L)).card + M1.card ≤
      (G.neighborFinset (f0 (p1 x)) ∩ L).card := by
    intro x hx
    have hnotv : v ∉ G.neighborFinset (f0 (p1 x)) := by
      by_cases hxW : x ∈ W1C
      · rw [hp1_pos x hxW]
        have hpV1C : D.par1 x ∈ V1C := (Finset.mem_filter.mp hxW).2
        have hpV1' : D.par1 x ∈ D.V1' := (Finset.mem_filter.mp hpV1C).1
        rw [hf0_V1' _ hpV1']
        exact hv_avoid_C _ (Finset.mem_filter.mp hpV1C).2
      · rw [hp1_neg x hxW, hf0_r2, SimpleGraph.mem_neighborFinset]
        exact G.loopless.irrefl v
    have hsub_occ : U0.image f0 ∩ (G.neighborFinset (f0 (p1 x)) ∩ L) ⊆ insert u (V1L.image f1) := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyU, hyNL⟩
      rcases Finset.mem_inter.mp hyNL with ⟨hyN, hyL⟩
      obtain ⟨z, hzU, rfl⟩ := Finset.mem_image.mp hyU
      rcases Finset.mem_insert.mp hzU with rfl | hz1
      · rw [hf0_r1]; exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · rw [hf0_r2] at hyN; exact absurd hyN hnotv
        · rw [hf0_V1' z hz2] at hyL ⊢
          exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem f1 (Finset.mem_filter.mpr ⟨hz2, hyL⟩))
    have hocc_le : (U0.image f0 ∩ (G.neighborFinset (f0 (p1 x)) ∩ L)).card ≤ 1 + V1L.card := by
      calc (U0.image f0 ∩ (G.neighborFinset (f0 (p1 x)) ∩ L)).card
          ≤ (insert u (V1L.image f1)).card := Finset.card_le_card hsub_occ
        _ ≤ 1 + (V1L.image f1).card := by
            have := Finset.card_insert_le u (V1L.image f1); omega
        _ ≤ 1 + V1L.card := by
            have := Finset.card_image_le (f := f1) (s := V1L); omega
    have hdL : k ≤ 2 * (G.neighborFinset (f0 (p1 x)) ∩ L).card := by
      by_cases hxW : x ∈ W1C
      · rw [hp1_pos x hxW]
        have hpV1C : D.par1 x ∈ V1C := (Finset.mem_filter.mp hxW).2
        rw [hf0_V1' _ (Finset.mem_filter.mp hpV1C).1]
        exact hCdeg _ (Finset.mem_filter.mp hpV1C).2
      · rw [hp1_neg x hxW, hf0_r2]
        exact hv_degL
    omega
  obtain ⟨g, hgU0, hgM1, hginj⟩ := extend_into_target G U0 M1 hdisj_U0M1 L f0 hf0inj p1 hdeg_M1
  let U : Finset (Fin (k + 1)) := U0 ∪ M1
  have hU_noW2 : ∀ x ∈ U, x ∉ D.W2 := fun x hx hxW2 => by
    rcases Finset.mem_union.mp hx with hxU0 | hxM1
    · rcases Finset.mem_insert.mp hxU0 with rfl | hx1
      · exact D.hr1_W2 hxW2
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact D.hr2_W2 hxW2
        · exact Finset.disjoint_left.mp D.hd_V1W2 (D.hV1'_sub hx2) hxW2
    · rcases Finset.mem_union.mp hxM1 with hxW1C | hxV2
      · exact Finset.disjoint_left.mp D.hd_W1W2 (Finset.mem_filter.mp hxW1C).1 hxW2
      · exact Finset.disjoint_left.mp D.hd_V2W2 hxV2 hxW2
  have hU_V1_sub : ∀ x ∈ U, x ∈ D.V1 → x ∈ D.V1' := fun x hx hxV1 => by
    rcases Finset.mem_union.mp hx with hxU0 | hxM1
    · rcases Finset.mem_insert.mp hxU0 with rfl | hx1
      · exact absurd hxV1 D.hr1_V1
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact absurd hxV1 D.hr2_V1
        · exact hx2
    · rcases Finset.mem_union.mp hxM1 with hxW1C | hxV2
      · exact absurd (Finset.mem_filter.mp hxW1C).1 (Finset.disjoint_left.mp D.hd_V1W1 hxV1)
      · exact absurd hxV2 (Finset.disjoint_left.mp D.hd_V1V2 hxV1)
  have hU_W1_sub : ∀ x ∈ U, x ∈ D.W1 → x ∈ W1C := fun x hx hxW1 => by
    rcases Finset.mem_union.mp hx with hxU0 | hxM1
    · rcases Finset.mem_insert.mp hxU0 with rfl | hx1
      · exact absurd hxW1 D.hr1_W1
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact absurd hxW1 D.hr2_W1
        · exact absurd hxW1 (Finset.disjoint_left.mp D.hd_V1W1 (D.hV1'_sub hx2))
    · rcases Finset.mem_union.mp hxM1 with hxW1C | hxV2
      · exact hxW1C
      · exact absurd hxW1 (Finset.disjoint_left.mp D.hd_V2W1 hxV2)
  have hgadj : ∀ a ∈ U, ∀ b ∈ U, T.Adj a b → G.Adj (g a) (g b) := by
    intro a ha b hb hab
    rw [D.hadj_iff] at hab
    have hr1U0 : D.r1 ∈ U0 := Finset.mem_insert_self _ _
    have hr2U0 : D.r2 ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hbV1⟩ | ⟨rfl, haV1⟩ |
        ⟨rfl, hbV2⟩ | ⟨rfl, haV2⟩ | ⟨hbW1, rfl⟩ | ⟨haW1, rfl⟩ | ⟨hbW2, _⟩ | ⟨haW2, _⟩
    · rw [hgU0 _ hr1U0, hgU0 _ hr2U0, hf0_r1, hf0_r2]; exact huv
    · rw [hgU0 _ hr1U0, hgU0 _ hr2U0, hf0_r1, hf0_r2]; exact huv.symm
    · have hb' := hU_V1_sub b hb hbV1
      have hbU0 : b ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb')
      rw [hgU0 _ hr1U0, hgU0 _ hbU0, hf0_r1, hf0_V1' b hb']
      exact (SimpleGraph.mem_neighborFinset G u _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B b hb')).2).1
    · have ha' := hU_V1_sub a ha haV1
      have haU0 : a ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha')
      rw [hgU0 _ hr1U0, hgU0 _ haU0, hf0_r1, hf0_V1' a ha']
      exact ((SimpleGraph.mem_neighborFinset G u _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B a ha')).2).1).symm
    · have hbM : b ∈ M1 := Finset.mem_union_right _ hbV2
      have hnb : b ∉ W1C := fun h => Finset.disjoint_left.mp D.hd_V2W1 hbV2 (Finset.mem_filter.mp h).1
      have hgb := hgM1 b hbM
      rw [hp1_neg b hnb] at hgb
      rw [hgU0 _ hr2U0]
      exact (SimpleGraph.mem_neighborFinset G _ _).1 (Finset.mem_inter.mp hgb).1
    · have haM : a ∈ M1 := Finset.mem_union_right _ haV2
      have hna : a ∉ W1C := fun h => Finset.disjoint_left.mp D.hd_V2W1 haV2 (Finset.mem_filter.mp h).1
      have hga := hgM1 a haM
      rw [hp1_neg a hna] at hga
      rw [hgU0 _ hr2U0]
      exact ((SimpleGraph.mem_neighborFinset G _ _).1 (Finset.mem_inter.mp hga).1).symm
    · have hbW1C := hU_W1_sub b hb hbW1
      have hbM : b ∈ M1 := Finset.mem_union_left _ hbW1C
      have hpU0 : D.par1 b ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (D.hpar1_mem b hbW1))
      have hgb := hgM1 b hbM
      rw [hp1_pos b hbW1C] at hgb
      rw [hgU0 _ hpU0]
      exact (SimpleGraph.mem_neighborFinset G _ _).1 (Finset.mem_inter.mp hgb).1
    · have haW1C := hU_W1_sub a ha haW1
      have haM : a ∈ M1 := Finset.mem_union_left _ haW1C
      have hpU0 : D.par1 a ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (D.hpar1_mem a haW1))
      have hga := hgM1 a haM
      rw [hp1_pos a haW1C] at hga
      rw [hgU0 _ hpU0]
      exact ((SimpleGraph.mem_neighborFinset G _ _).1 (Finset.mem_inter.mp hga).1).symm
    · exact absurd hbW2 (hU_noW2 b hb)
    · exact absurd haW2 (hU_noW2 a ha)
  have hnotU : ∀ x, x ∉ U →
      (x ∈ D.W1 ∧ x ∉ W1C) ∨ x ∈ D.W2 ∨ (x ∈ D.V1 ∧ x ∉ D.V1') := by
    intro x hx
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact absurd (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hx
    · exact absurd (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hx
    · right; right
      exact ⟨hxV1, fun h => hx (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))⟩
    · exact absurd (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2)) hx
    · left
      exact ⟨hxW1, fun h => hx (Finset.mem_union_right _ (Finset.mem_union_left _ h))⟩
    · exact Or.inr (Or.inl hxW2)
  refine extend_leaves_to_copy G T U g hginj hgadj D.leafParent ?_ ?_ ?_
  · intro x hx
    rcases hnotU x hx with ⟨hxW1, _⟩ | hxW2 | ⟨hxV1, _⟩
    · rw [D.leafParent_W1 hxW1]
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (D.hpar1_mem x hxW1)))
    · rw [D.leafParent_W2 hxW2]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (D.hV2'_sub (D.hpar2_mem x hxW2)))
    · rw [D.leafParent_V1 hxV1]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · intro x hx
    rcases hnotU x hx with ⟨hxW1, hxnotC⟩ | hxW2 | ⟨hxV1, _⟩
    · rw [D.leafParent_W1 hxW1]
      have hp' := D.hpar1_mem x hxW1
      have hpU0 : D.par1 x ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp')
      rw [hgU0 _ hpU0, hf0_V1' _ hp']
      have hnotC : f1 (D.par1 x) ∉ C := fun hc =>
        hxnotC (Finset.mem_filter.mpr ⟨hxW1, Finset.mem_filter.mpr ⟨hp', hc⟩⟩)
      exact hLdeg _ ((hV1'_part _ hp').resolve_left hnotC)
    · rw [D.leafParent_W2 hxW2]
      have hpM : D.par2 x ∈ M1 := Finset.mem_union_right _ (D.hV2'_sub (D.hpar2_mem x hxW2))
      exact hLdeg _ (Finset.mem_inter.mp (hgM1 _ hpM)).2
    · rw [D.leafParent_V1 hxV1, hgU0 _ (Finset.mem_insert_self _ _), hf0_r1]
      exact hLdeg u huL
  · intro x hx
    rcases hnotU x hx with ⟨hxW1, _⟩ | hxW2 | ⟨hxV1, hxV1'⟩
    · exact D.adj_eq_leafParent (Or.inl hxW1)
    · exact D.adj_eq_leafParent (Or.inr (Or.inl hxW2))
    · exact D.adj_eq_leafParent (Or.inr (Or.inr (Or.inl ⟨hxV1, hxV1'⟩)))

/-- Helper for Claim 2 (deg_B(v) < k/4):
    Given `v ∈ N` with `|V1'| + 1 ≤ d_B(v)` and `B` independent and `∀ b ∈ B, |V2'| + 1 ≤ d_L(b)`. -/
private lemma embed_via_indep_B {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1))) (D : Diam5Decomp T)
    (L B : Finset (Fin n)) (hBL : B ⊆ L)
    (hLdeg : ∀ z ∈ L, k ≤ G.degree z)
    (hBindep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (v : Fin n) (hvL : v ∈ L)
    (hvB : D.V1'.card + 1 ≤ (G.neighborFinset v ∩ B).card)
    (hBdeg : ∀ u ∈ B, D.V2'.card + 1 ≤ (G.neighborFinset u ∩ L).card) :
    Nonempty (T.Copy G) := by
  classical
  have : Nonempty (Fin n) := ⟨v⟩
  have hNB_pos : 0 < (G.neighborFinset v ∩ B).card := by omega
  obtain ⟨u, huNB⟩ := Finset.card_pos.mp hNB_pos
  have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).1 (Finset.mem_inter.mp huNB).1
  have huB : u ∈ B := (Finset.mem_inter.mp huNB).2
  have huL : u ∈ L := hBL huB
  have h1 : D.V1'.card ≤ ((G.neighborFinset v ∩ B).erase u).card := by
    rw [Finset.card_erase_of_mem huNB]; omega
  obtain ⟨f1, hf1B, hf1inj⟩ := exists_inj_map_finset D.V1' ((G.neighborFinset v ∩ B).erase u) h1
  have h2 : D.V2'.card ≤ ((G.neighborFinset u ∩ L).erase v).card := by
    have hvNuL : v ∈ G.neighborFinset u ∩ L :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).2 huv.symm, hvL⟩
    rw [Finset.card_erase_of_mem hvNuL]
    have := hBdeg u huB; omega
  obtain ⟨f2, hf2B, hf2inj⟩ := exists_inj_map_finset D.V2' ((G.neighborFinset u ∩ L).erase v) h2
  -- Key: f1(V1') ⊆ B and f2(V2') ⊆ N(u), so disjoint since u ∈ B and B is independent!
  have hf1_ne_f2 : ∀ x ∈ D.V1', ∀ y ∈ D.V2', f1 x ≠ f2 y := fun x hx y hy heq => by
    have hxB : f1 x ∈ B := (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B x hx)).2).2
    have hyNu : G.Adj u (f2 y) :=
      (SimpleGraph.mem_neighborFinset G u _).1 (Finset.mem_inter.mp (Finset.mem_erase.mp (hf2B y hy)).2).1
    exact hBindep u huB (f1 x) hxB (heq ▸ hyNu)
  let U : Finset (Fin (k + 1)) := insert D.r1 (insert D.r2 (D.V1' ∪ D.V2'))
  let f : Fin (k + 1) → Fin n := fun x =>
    if x = D.r1 then v
    else if x = D.r2 then u
    else if x ∈ D.V1' then f1 x
    else f2 x
  have hne_vu : v ≠ u := G.ne_of_adj huv
  have hr1_1 : D.r1 ∉ D.V1' := fun h => D.hr1_V1 (D.hV1'_sub h)
  have hr1_2 : D.r1 ∉ D.V2' := fun h => D.hr1_V2 (D.hV2'_sub h)
  have hr2_1 : D.r2 ∉ D.V1' := fun h => D.hr2_V1 (D.hV1'_sub h)
  have hr2_2 : D.r2 ∉ D.V2' := fun h => D.hr2_V2 (D.hV2'_sub h)
  have hd12 : Disjoint D.V1' D.V2' := Disjoint.mono D.hV1'_sub D.hV2'_sub D.hd_V1V2
  have hf_r1 : f D.r1 = v := by simp [f]
  have hf_r2 : f D.r2 = u := by simp [f, D.hr_ne.symm]
  have hf_1 : ∀ x ∈ D.V1', f x = f1 x := fun x hx => by
    have h1 : x ≠ D.r1 := fun h => hr1_1 (h ▸ hx)
    have h2 : x ≠ D.r2 := fun h => hr2_1 (h ▸ hx)
    simp [f, h1, h2, hx]
  have hf_2 : ∀ x ∈ D.V2', f x = f2 x := fun x hx => by
    have h1 : x ≠ D.r1 := fun h => hr1_2 (h ▸ hx)
    have h2 : x ≠ D.r2 := fun h => hr2_2 (h ▸ hx)
    have h3 : x ∉ D.V1' := Finset.disjoint_right.mp hd12 hx
    simp [f, h1, h2, h3]
  have hf1_ne_v : ∀ x ∈ D.V1', f1 x ≠ v := fun x hx h =>
    G.loopless.irrefl v (h ▸ (SimpleGraph.mem_neighborFinset G v _).1
      (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B x hx)).2).1)
  have hf1_ne_u : ∀ x ∈ D.V1', f1 x ≠ u := fun x hx => (Finset.mem_erase.mp (hf1B x hx)).1
  have hf2_ne_v : ∀ x ∈ D.V2', f2 x ≠ v := fun x hx => (Finset.mem_erase.mp (hf2B x hx)).1
  have hf2_ne_u : ∀ x ∈ D.V2', f2 x ≠ u := fun x hx h =>
    G.loopless.irrefl u (h ▸ (SimpleGraph.mem_neighborFinset G u _).1
      (Finset.mem_inter.mp (Finset.mem_erase.mp (hf2B x hx)).2).1)
  have hfinj : Set.InjOn f (U : Set (Fin (k + 1))) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · rfl
    · rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · rw [hf_r1, hf_r2] at hab; exact absurd hab hne_vu
      · rcases Finset.mem_union.mp hb2 with h | h
        · rw [hf_r1, hf_1 b h] at hab; exact absurd hab.symm (hf1_ne_v b h)
        · rw [hf_r1, hf_2 b h] at hab; exact absurd hab.symm (hf2_ne_v b h)
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · rw [hf_r1, hf_r2] at hab; exact absurd hab.symm hne_vu
      · rcases Finset.mem_union.mp ha2 with h | h
        · rw [hf_r1, hf_1 a h] at hab; exact absurd hab (hf1_ne_v a h)
        · rw [hf_r1, hf_2 a h] at hab; exact absurd hab (hf2_ne_v a h)
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;>
      rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · rfl
      · rcases Finset.mem_union.mp hb2 with h | h
        · rw [hf_r2, hf_1 b h] at hab; exact absurd hab.symm (hf1_ne_u b h)
        · rw [hf_r2, hf_2 b h] at hab; exact absurd hab.symm (hf2_ne_u b h)
      · rcases Finset.mem_union.mp ha2 with h | h
        · rw [hf_r2, hf_1 a h] at hab; exact absurd hab (hf1_ne_u a h)
        · rw [hf_r2, hf_2 a h] at hab; exact absurd hab (hf2_ne_u a h)
      · rcases Finset.mem_union.mp ha2 with ha' | ha' <;>
        rcases Finset.mem_union.mp hb2 with hb' | hb'
        · rw [hf_1 a ha', hf_1 b hb'] at hab; exact hf1inj ha' hb' hab
        · rw [hf_1 a ha', hf_2 b hb'] at hab; exact absurd hab (hf1_ne_f2 a ha' b hb')
        · rw [hf_2 a ha', hf_1 b hb'] at hab; exact absurd hab.symm (hf1_ne_f2 b hb' a ha')
        · rw [hf_2 a ha', hf_2 b hb'] at hab; exact hf2inj ha' hb' hab
  have hU_noW1 : ∀ x ∈ U, x ∉ D.W1 := fun x hx hxW1 => by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact D.hr1_W1 hxW1
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact D.hr2_W1 hxW1
      · rcases Finset.mem_union.mp hx2 with h | h
        · exact Finset.disjoint_left.mp D.hd_V1W1 (D.hV1'_sub h) hxW1
        · exact Finset.disjoint_left.mp D.hd_V2W1 (D.hV2'_sub h) hxW1
  have hU_noW2 : ∀ x ∈ U, x ∉ D.W2 := fun x hx hxW2 => by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact D.hr1_W2 hxW2
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact D.hr2_W2 hxW2
      · rcases Finset.mem_union.mp hx2 with h | h
        · exact Finset.disjoint_left.mp D.hd_V1W2 (D.hV1'_sub h) hxW2
        · exact Finset.disjoint_left.mp D.hd_V2W2 (D.hV2'_sub h) hxW2
  have hfadj : ∀ a ∈ U, ∀ b ∈ U, T.Adj a b → G.Adj (f a) (f b) := by
    intro a ha b hb hab
    rw [D.hadj_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hbV1⟩ | ⟨rfl, haV1⟩ |
        ⟨rfl, hbV2⟩ | ⟨rfl, haV2⟩ | ⟨hbW1, _⟩ | ⟨haW1, _⟩ | ⟨hbW2, _⟩ | ⟨haW2, _⟩
    · rw [hf_r1, hf_r2]; exact huv
    · rw [hf_r1, hf_r2]; exact huv.symm
    · have hb' : b ∈ D.V1' := by
        rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact absurd hbV1 D.hr1_V1
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact absurd hbV1 D.hr2_V1
          · rcases Finset.mem_union.mp hb2 with h | h
            · exact h
            · exact absurd (D.hV2'_sub h) (Finset.disjoint_left.mp D.hd_V1V2 hbV1)
      rw [hf_r1, hf_1 b hb']
      exact (SimpleGraph.mem_neighborFinset G v _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B b hb')).2).1
    · have ha' : a ∈ D.V1' := by
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · exact absurd haV1 D.hr1_V1
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · exact absurd haV1 D.hr2_V1
          · rcases Finset.mem_union.mp ha2 with h | h
            · exact h
            · exact absurd (D.hV2'_sub h) (Finset.disjoint_left.mp D.hd_V1V2 haV1)
      rw [hf_r1, hf_1 a ha']
      exact ((SimpleGraph.mem_neighborFinset G v _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B a ha')).2).1).symm
    · have hb' : b ∈ D.V2' := by
        rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact absurd hbV2 D.hr1_V2
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact absurd hbV2 D.hr2_V2
          · rcases Finset.mem_union.mp hb2 with h | h
            · exact absurd (D.hV1'_sub h) (Finset.disjoint_right.mp D.hd_V1V2 hbV2)
            · exact h
      rw [hf_r2, hf_2 b hb']
      exact (SimpleGraph.mem_neighborFinset G u _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (hf2B b hb')).2).1
    · have ha' : a ∈ D.V2' := by
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · exact absurd haV2 D.hr1_V2
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · exact absurd haV2 D.hr2_V2
          · rcases Finset.mem_union.mp ha2 with h | h
            · exact absurd (D.hV1'_sub h) (Finset.disjoint_right.mp D.hd_V1V2 haV2)
            · exact h
      rw [hf_r2, hf_2 a ha']
      exact ((SimpleGraph.mem_neighborFinset G u _).1
        (Finset.mem_inter.mp (Finset.mem_erase.mp (hf2B a ha')).2).1).symm
    · exact absurd hbW1 (hU_noW1 b hb)
    · exact absurd haW1 (hU_noW1 a ha)
    · exact absurd hbW2 (hU_noW2 b hb)
    · exact absurd haW2 (hU_noW2 a ha)
  have hnotU : ∀ x, x ∉ U →
      x ∈ D.W1 ∨ x ∈ D.W2 ∨ (x ∈ D.V1 ∧ x ∉ D.V1') ∨ (x ∈ D.V2 ∧ x ∉ D.V2') := by
    intro x hx
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact absurd (Finset.mem_insert_self _ _) hx
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hx
    · exact Or.inr (Or.inr (Or.inl ⟨hxV1, fun h =>
        hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hxV2, fun h =>
        hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))⟩))
    · exact Or.inl hxW1
    · exact Or.inr (Or.inl hxW2)
  refine extend_leaves_to_copy G T U f hfinj hfadj D.leafParent ?_ ?_ ?_
  · intro x hx
    rcases hnotU x hx with hxW1 | hxW2 | ⟨hxV1, _⟩ | ⟨hxV2, _⟩
    · rw [D.leafParent_W1 hxW1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (D.hpar1_mem x hxW1)))
    · rw [D.leafParent_W2 hxW2]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (D.hpar2_mem x hxW2)))
    · rw [D.leafParent_V1 hxV1]
      exact Finset.mem_insert_self _ _
    · rw [D.leafParent_V2 hxV2]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro x hx
    rcases hnotU x hx with hxW1 | hxW2 | ⟨hxV1, _⟩ | ⟨hxV2, _⟩
    · rw [D.leafParent_W1 hxW1]
      have hp' := D.hpar1_mem x hxW1
      rw [hf_1 _ hp']
      exact hLdeg _ (hBL (Finset.mem_inter.mp (Finset.mem_erase.mp (hf1B _ hp')).2).2)
    · rw [D.leafParent_W2 hxW2]
      have hp' := D.hpar2_mem x hxW2
      rw [hf_2 _ hp']
      exact hLdeg _ (Finset.mem_inter.mp (Finset.mem_erase.mp (hf2B _ hp')).2).2
    · rw [D.leafParent_V1 hxV1, hf_r1]
      exact hLdeg v hvL
    · rw [D.leafParent_V2 hxV2, hf_r2]
      exact hLdeg u huL
  · intro x hx
    exact D.adj_eq_leafParent (hnotU x hx)

/-- Helper for Claim 6 (2*(|V1'| + |W2|) >= k):
    Map `r2 ↦ w ∈ N`, `r1 ↦ u ∈ N(w) ∩ B`, embed `V2` into `(N(w) ∩ (C ∪ L)).erase u`
    maximizing `V2^C ∩ (V2 \ V2')` (equivalently putting as much of `V2'` into `L` as possible),
    then embed `W2^C` and `V1'` into `L`. -/
private lemma embed_claim6 {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1))) (D : Diam5Decomp T)
    (L B C : Finset (Fin n)) (hBL : B ⊆ L) (hLC_disj : Disjoint L C)
    (hLdeg : ∀ z ∈ L, k ≤ G.degree z)
    (hBdeg : ∀ z ∈ B, k ≤ 2 * (G.neighborFinset z ∩ L).card)
    (hCdeg : ∀ z ∈ C, k ≤ 2 * (G.neighborFinset z ∩ L).card)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, ¬ G.Adj b c)
    (hP'Q : 2 * (D.V1'.card + D.V2.card) < k)
    (hV2_small : 4 * D.V2.card < k)
    (hP'W2 : 2 * (D.V1'.card + D.W2.card) < k)
    (w u : Fin n) (_hwL : w ∈ L) (huB : u ∈ B) (hwu : G.Adj w u)
    (hw_CL : k ≤ 4 * (G.neighborFinset w ∩ (C ∪ L)).card) :
    Nonempty (T.Copy G) := by
  classical
  have : Nonempty (Fin n) := ⟨w⟩
  have huL : u ∈ L := hBL huB
  have hne_wu : w ≠ u := G.ne_of_adj hwu
  let NwL : Finset (Fin n) := (G.neighborFinset w ∩ L).erase u
  let NwC : Finset (Fin n) := G.neighborFinset w ∩ C
  have hdisj_Nw : Disjoint NwL NwC :=
    Disjoint.mono (Finset.erase_subset u _ |>.trans Finset.inter_subset_right)
      Finset.inter_subset_right hLC_disj
  have hNw_union : NwL ∪ NwC = (G.neighborFinset w ∩ (C ∪ L)).erase u := by
    ext z
    simp only [NwL, NwC, Finset.mem_union, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro (⟨hzu, hzN, hzL⟩ | ⟨hzN, hzC⟩)
      · exact ⟨hzu, hzN, Or.inr hzL⟩
      · exact ⟨fun h => Finset.disjoint_left.mp hLC_disj huL (h ▸ hzC), hzN, Or.inl hzC⟩
    · rintro ⟨hzu, hzN, hzC | hzL⟩
      · exact Or.inr ⟨hzN, hzC⟩
      · exact Or.inl ⟨hzu, hzN, hzL⟩
  have hu_in_CL : u ∈ G.neighborFinset w ∩ (C ∪ L) :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w u).2 hwu, Finset.mem_union_right _ huL⟩
  have hNw_sum : D.V2.card ≤ NwL.card + NwC.card := by
    rw [← Finset.card_union_of_disjoint hdisj_Nw, hNw_union, Finset.card_erase_of_mem hu_in_CL]
    omega
  -- Construct injective `f2 : V2 → NwL ∪ NwC` with either `V2' ⊆ f2⁻¹(NwL)` or `f2⁻¹(NwL) ⊆ V2'`.
  have hex_f2 : ∃ f2 : Fin (k + 1) → Fin n,
      (∀ x ∈ D.V2, f2 x ∈ NwL ∪ NwC) ∧ Set.InjOn f2 (D.V2 : Set (Fin (k + 1))) ∧
      ((∀ x ∈ D.V2', f2 x ∈ NwL) ∨ (∀ x ∈ D.V2, f2 x ∈ NwL → x ∈ D.V2')) := by
    by_cases hcase : D.V2'.card ≤ NwL.card
    · -- Subcase 6a: embed all of V2' into NwL, and V2 \ V2' into the rest of NwL ∪ NwC
      obtain ⟨fa, hfaB, hfainj⟩ := exists_inj_map_finset D.V2' NwL hcase
      let Rem : Finset (Fin n) := (NwL ∪ NwC) \ D.V2'.image fa
      have hRem_card : (D.V2 \ D.V2').card ≤ Rem.card := by
        have h1 : (D.V2 \ D.V2').card = D.V2.card - D.V2'.card :=
          Finset.card_sdiff_of_subset D.hV2'_sub
        have h2 : (D.V2'.image fa).card ≤ D.V2'.card := Finset.card_image_le
        have h3 : (NwL ∪ NwC).card - (D.V2'.image fa).card ≤ Rem.card := by
          dsimp only [Rem]; rw [Finset.card_sdiff]
          have : (D.V2'.image fa ∩ (NwL ∪ NwC)).card ≤ (D.V2'.image fa).card :=
            Finset.card_le_card Finset.inter_subset_left
          omega
        rw [Finset.card_union_of_disjoint hdisj_Nw] at h3
        omega
      obtain ⟨fb, hfbB, hfbinj⟩ := exists_inj_map_finset (D.V2 \ D.V2') Rem hRem_card
      refine ⟨fun x => if x ∈ D.V2' then fa x else fb x, ?_, ?_, Or.inl ?_⟩
      · intro x hx
        dsimp only
        by_cases hx' : x ∈ D.V2'
        · rw [if_pos hx']; exact Finset.mem_union_left _ (hfaB x hx')
        · rw [if_neg hx']; exact (Finset.mem_sdiff.mp (hfbB x (Finset.mem_sdiff.mpr ⟨hx, hx'⟩))).1
      · intro a ha b hb hab
        rw [Finset.mem_coe] at ha hb
        dsimp only at hab
        by_cases ha' : a ∈ D.V2' <;> by_cases hb' : b ∈ D.V2'
        · rw [if_pos ha', if_pos hb'] at hab; exact hfainj ha' hb' hab
        · rw [if_pos ha', if_neg hb'] at hab
          exact absurd (hab ▸ Finset.mem_image_of_mem fa ha')
            (Finset.mem_sdiff.mp (hfbB b (Finset.mem_sdiff.mpr ⟨hb, hb'⟩))).2
        · rw [if_neg ha', if_pos hb'] at hab
          exact absurd (hab.symm ▸ Finset.mem_image_of_mem fa hb')
            (Finset.mem_sdiff.mp (hfbB a (Finset.mem_sdiff.mpr ⟨ha, ha'⟩))).2
        · rw [if_neg ha', if_neg hb'] at hab
          exact hfbinj (Finset.mem_sdiff.mpr ⟨ha, ha'⟩) (Finset.mem_sdiff.mpr ⟨hb, hb'⟩) hab
      · intro x hx'; dsimp only; rw [if_pos hx']; exact hfaB x hx'
    · -- Subcase 6b: NwL.card < D.V2'.card; pick a subset A ⊆ V2' of size NwL.card mapped to NwL,
      -- and map V2 \ A into NwC!
      have hlt : NwL.card < D.V2'.card := Nat.lt_of_not_ge hcase
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hlt)
      obtain ⟨fa, hfaB, hfainj⟩ := exists_inj_map_finset A NwL (le_of_eq hAcard)
      have hRest_card : (D.V2 \ A).card ≤ NwC.card := by
        have hAV2 : A ⊆ D.V2 := hAsub.trans D.hV2'_sub
        rw [Finset.card_sdiff_of_subset hAV2, hAcard]
        omega
      obtain ⟨fb, hfbB, hfbinj⟩ := exists_inj_map_finset (D.V2 \ A) NwC hRest_card
      refine ⟨fun x => if x ∈ A then fa x else fb x, ?_, ?_, Or.inr ?_⟩
      · intro x hx
        dsimp only
        by_cases hxA : x ∈ A
        · rw [if_pos hxA]; exact Finset.mem_union_left _ (hfaB x hxA)
        · rw [if_neg hxA]; exact Finset.mem_union_right _ (hfbB x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))
      · intro a ha b hb hab
        rw [Finset.mem_coe] at ha hb
        dsimp only at hab
        by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
        · rw [if_pos haA, if_pos hbA] at hab; exact hfainj haA hbA hab
        · rw [if_pos haA, if_neg hbA] at hab
          exact absurd (hab ▸ hfaB a haA)
            (Finset.disjoint_right.mp hdisj_Nw (hfbB b (Finset.mem_sdiff.mpr ⟨hb, hbA⟩)))
        · rw [if_neg haA, if_pos hbA] at hab
          exact absurd (hab.symm ▸ hfaB b hbA)
            (Finset.disjoint_right.mp hdisj_Nw (hfbB a (Finset.mem_sdiff.mpr ⟨ha, haA⟩)))
        · rw [if_neg haA, if_neg hbA] at hab
          exact hfbinj (Finset.mem_sdiff.mpr ⟨ha, haA⟩) (Finset.mem_sdiff.mpr ⟨hb, hbA⟩) hab
      · intro x hx hLmem
        dsimp only at hLmem
        by_cases hxA : x ∈ A
        · exact hAsub hxA
        · rw [if_neg hxA] at hLmem
          exact absurd hLmem
            (Finset.disjoint_right.mp hdisj_Nw (hfbB x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)))
  obtain ⟨f2, hf2B, hf2inj, hf2_dich⟩ := hex_f2
  -- Build U0 = {r1, r2} ∪ V2 with f0(r1) = u, f0(r2) = w, f0(V2) = f2(V2)
  let U0 : Finset (Fin (k + 1)) := insert D.r1 (insert D.r2 D.V2)
  let f0 : Fin (k + 1) → Fin n := fun x =>
    if x = D.r1 then u
    else if x = D.r2 then w
    else f2 x
  have hf0_r1 : f0 D.r1 = u := by simp [f0]
  have hf0_r2 : f0 D.r2 = w := by simp [f0, D.hr_ne.symm]
  have hf0_V2 : ∀ x ∈ D.V2, f0 x = f2 x := fun x hx => by
    have h1 : x ≠ D.r1 := fun h => D.hr1_V2 (h ▸ hx)
    have h2 : x ≠ D.r2 := fun h => D.hr2_V2 (h ▸ hx)
    simp [f0, h1, h2]
  have hf2_ne_w : ∀ x ∈ D.V2, f2 x ≠ w := fun x hx h => by
    have hmem := hf2B x hx
    rw [hNw_union] at hmem
    exact G.loopless.irrefl w (h ▸ (SimpleGraph.mem_neighborFinset G w _).1
      (Finset.mem_inter.mp (Finset.mem_erase.mp hmem).2).1)
  have hf2_ne_u : ∀ x ∈ D.V2, f2 x ≠ u := fun x hx => by
    have hmem := hf2B x hx
    rw [hNw_union] at hmem
    exact (Finset.mem_erase.mp hmem).1
  have hf0inj : Set.InjOn f0 (U0 : Set (Fin (k + 1))) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · rfl
    · rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · rw [hf0_r1, hf0_r2] at hab; exact absurd hab.symm hne_wu
      · rw [hf0_r1, hf0_V2 b hb2] at hab; exact absurd hab.symm (hf2_ne_u b hb2)
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · rw [hf0_r1, hf0_r2] at hab; exact absurd hab hne_wu
      · rw [hf0_r1, hf0_V2 a ha2] at hab; exact absurd hab (hf2_ne_u a ha2)
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;>
      rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · rfl
      · rw [hf0_r2, hf0_V2 b hb2] at hab; exact absurd hab.symm (hf2_ne_w b hb2)
      · rw [hf0_r2, hf0_V2 a ha2] at hab; exact absurd hab (hf2_ne_w a ha2)
      · rw [hf0_V2 a ha2, hf0_V2 b hb2] at hab; exact hf2inj ha2 hb2 hab
  let V2C : Finset (Fin (k + 1)) := D.V2.filter fun x => f2 x ∈ NwC
  let V2L : Finset (Fin (k + 1)) := D.V2.filter fun x => f2 x ∈ NwL
  let W2C : Finset (Fin (k + 1)) := D.W2.filter fun x => D.par2 x ∈ V2C
  -- Crucial cardinality bound: |V2L| + |W2C| + |V1'| + 1 ≤ k/2 (in 2x form!)
  have hkey_bound : 2 * (V2L.card + W2C.card + D.V1'.card) < k := by
    rcases hf2_dich with h6a | h6b
    · have hW2C_empty : W2C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hp' : D.par2 x ∈ D.V2' := D.hpar2_mem x (Finset.mem_filter.mp hx).1
        have hpC : f2 (D.par2 x) ∈ NwC := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
        exact Finset.disjoint_left.mp hdisj_Nw (h6a _ hp') hpC
      have hV2L_le : V2L.card ≤ D.V2.card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [hW2C_empty, Finset.card_empty]
      omega
    · have hV2L_sub_V2' : V2L ⊆ D.V2' := fun x hx =>
        h6b x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      let W2L := D.W2.filter fun x => D.par2 x ∈ V2L
      have h1 : V2L.card ≤ W2L.card := D.swap.card_le_children1 V2L hV2L_sub_V2'
      have hdisjW : Disjoint W2L W2C := by
        rw [Finset.disjoint_left]
        intro x hxL hxC
        have hLmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hxL).2).2
        have hCmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hxC).2).2
        exact Finset.disjoint_left.mp hdisj_Nw hLmem hCmem
      have hsubW : W2L ∪ W2C ⊆ D.W2 :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcardW : W2L.card + W2C.card ≤ D.W2.card := by
        rw [← Finset.card_union_of_disjoint hdisjW]
        exact Finset.card_le_card hsubW
      omega
  -- Now embed M1 = W2C ∪ V1' into L in ONE call to `extend_into_target`!
  let M1 : Finset (Fin (k + 1)) := W2C ∪ D.V1'
  have hdisj_U0M1 : Disjoint U0 M1 := by
    rw [Finset.disjoint_left]
    intro x hxU hxM
    rcases Finset.mem_union.mp hxM with hxW2C | hxV1'
    · have hxW2 := (Finset.mem_filter.mp hxW2C).1
      rcases Finset.mem_insert.mp hxU with rfl | hx1
      · exact D.hr1_W2 hxW2
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact D.hr2_W2 hxW2
        · exact Finset.disjoint_left.mp D.hd_V2W2 hx2 hxW2
    · have hxV1 := D.hV1'_sub hxV1'
      rcases Finset.mem_insert.mp hxU with rfl | hx1
      · exact D.hr1_V1 hxV1
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact D.hr2_V1 hxV1
        · exact Finset.disjoint_left.mp D.hd_V1V2 hxV1 hx2
  have hM1_card : M1.card = W2C.card + D.V1'.card := by
    refine Finset.card_union_of_disjoint ?_
    exact Disjoint.mono (Finset.filter_subset _ _) D.hV1'_sub D.hd_V1W2.symm
  let p1 : Fin (k + 1) → Fin (k + 1) := fun x => if x ∈ W2C then D.par2 x else D.r1
  have hp1_pos : ∀ x ∈ W2C, p1 x = D.par2 x := fun x hx => by simp [p1, hx]
  have hp1_neg : ∀ x, x ∉ W2C → p1 x = D.r1 := fun x hx => by simp [p1, hx]
  have hdeg_M1 : ∀ x ∈ M1,
      (U0.image f0 ∩ (G.neighborFinset (f0 (p1 x)) ∩ L)).card + M1.card ≤
      (G.neighborFinset (f0 (p1 x)) ∩ L).card := by
    intro x hx
    have hnotu : u ∉ G.neighborFinset (f0 (p1 x)) := by
      by_cases hxW : x ∈ W2C
      · rw [hp1_pos x hxW, SimpleGraph.mem_neighborFinset]
        have hpV2C := (Finset.mem_filter.mp hxW).2
        have hpV2 := (Finset.mem_filter.mp hpV2C).1
        have hpC : f2 (D.par2 x) ∈ C := (Finset.mem_inter.mp (Finset.mem_filter.mp hpV2C).2).2
        rw [hf0_V2 _ hpV2]
        exact fun hadj => hBC u huB _ hpC hadj.symm
      · rw [hp1_neg x hxW, hf0_r1, SimpleGraph.mem_neighborFinset]
        exact G.loopless.irrefl u
    have hsub_occ : U0.image f0 ∩ (G.neighborFinset (f0 (p1 x)) ∩ L) ⊆ insert w (V2L.image f2) := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyU, hyNL⟩
      rcases Finset.mem_inter.mp hyNL with ⟨hyN, hyL⟩
      obtain ⟨z, hzU, rfl⟩ := Finset.mem_image.mp hyU
      rcases Finset.mem_insert.mp hzU with rfl | hz1
      · rw [hf0_r1] at hyN; exact absurd hyN hnotu
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · rw [hf0_r2]; exact Finset.mem_insert_self _ _
        · rw [hf0_V2 z hz2] at hyL ⊢
          have hzNwL : f2 z ∈ NwL := by
            rcases Finset.mem_union.mp (hf2B z hz2) with h | h
            · exact h
            · exact absurd hyL (Finset.disjoint_right.mp hLC_disj (Finset.mem_inter.mp h).2)
          exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem f2 (Finset.mem_filter.mpr ⟨hz2, hzNwL⟩))
    have hocc_le : (U0.image f0 ∩ (G.neighborFinset (f0 (p1 x)) ∩ L)).card ≤ 1 + V2L.card := by
      calc (U0.image f0 ∩ (G.neighborFinset (f0 (p1 x)) ∩ L)).card
          ≤ (insert w (V2L.image f2)).card := Finset.card_le_card hsub_occ
        _ ≤ 1 + (V2L.image f2).card := by
            have := Finset.card_insert_le w (V2L.image f2); omega
        _ ≤ 1 + V2L.card := by
            have := Finset.card_image_le (f := f2) (s := V2L); omega
    have hdL : k ≤ 2 * (G.neighborFinset (f0 (p1 x)) ∩ L).card := by
      by_cases hxW : x ∈ W2C
      · rw [hp1_pos x hxW]
        have hpV2C := (Finset.mem_filter.mp hxW).2
        rw [hf0_V2 _ (Finset.mem_filter.mp hpV2C).1]
        exact hCdeg _ (Finset.mem_inter.mp (Finset.mem_filter.mp hpV2C).2).2
      · rw [hp1_neg x hxW, hf0_r1]
        exact hBdeg u huB
    omega
  obtain ⟨g, hgU0, hgM1, hginj⟩ := extend_into_target G U0 M1 hdisj_U0M1 L f0 hf0inj p1 hdeg_M1
  let U : Finset (Fin (k + 1)) := U0 ∪ M1
  have hU_noW1 : ∀ x ∈ U, x ∉ D.W1 := fun x hx hxW1 => by
    rcases Finset.mem_union.mp hx with hxU0 | hxM1
    · rcases Finset.mem_insert.mp hxU0 with rfl | hx1
      · exact D.hr1_W1 hxW1
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact D.hr2_W1 hxW1
        · exact Finset.disjoint_left.mp D.hd_V2W1 hx2 hxW1
    · rcases Finset.mem_union.mp hxM1 with hxW2C | hxV1'
      · exact Finset.disjoint_right.mp D.hd_W1W2 (Finset.mem_filter.mp hxW2C).1 hxW1
      · exact Finset.disjoint_left.mp D.hd_V1W1 (D.hV1'_sub hxV1') hxW1
  have hU_V1_sub : ∀ x ∈ U, x ∈ D.V1 → x ∈ D.V1' := fun x hx hxV1 => by
    rcases Finset.mem_union.mp hx with hxU0 | hxM1
    · rcases Finset.mem_insert.mp hxU0 with rfl | hx1
      · exact absurd hxV1 D.hr1_V1
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact absurd hxV1 D.hr2_V1
        · exact absurd hx2 (Finset.disjoint_left.mp D.hd_V1V2 hxV1)
    · rcases Finset.mem_union.mp hxM1 with hxW2C | hxV1'
      · exact absurd (Finset.mem_filter.mp hxW2C).1 (Finset.disjoint_left.mp D.hd_V1W2 hxV1)
      · exact hxV1'
  have hU_W2_sub : ∀ x ∈ U, x ∈ D.W2 → x ∈ W2C := fun x hx hxW2 => by
    rcases Finset.mem_union.mp hx with hxU0 | hxM1
    · rcases Finset.mem_insert.mp hxU0 with rfl | hx1
      · exact absurd hxW2 D.hr1_W2
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact absurd hxW2 D.hr2_W2
        · exact absurd hxW2 (Finset.disjoint_left.mp D.hd_V2W2 hx2)
    · rcases Finset.mem_union.mp hxM1 with hxW2C | hxV1'
      · exact hxW2C
      · exact absurd hxW2 (Finset.disjoint_left.mp D.hd_V1W2 (D.hV1'_sub hxV1'))
  have hgadj : ∀ a ∈ U, ∀ b ∈ U, T.Adj a b → G.Adj (g a) (g b) := by
    intro a ha b hb hab
    rw [D.hadj_iff] at hab
    have hr1U0 : D.r1 ∈ U0 := Finset.mem_insert_self _ _
    have hr2U0 : D.r2 ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hbV1⟩ | ⟨rfl, haV1⟩ |
        ⟨rfl, hbV2⟩ | ⟨rfl, haV2⟩ | ⟨hbW1, _⟩ | ⟨haW1, _⟩ | ⟨hbW2, rfl⟩ | ⟨haW2, rfl⟩
    · rw [hgU0 _ hr1U0, hgU0 _ hr2U0, hf0_r1, hf0_r2]; exact hwu.symm
    · rw [hgU0 _ hr1U0, hgU0 _ hr2U0, hf0_r1, hf0_r2]; exact hwu
    · have hb' := hU_V1_sub b hb hbV1
      have hbM : b ∈ M1 := Finset.mem_union_right _ hb'
      have hnb : b ∉ W2C := fun h => Finset.disjoint_left.mp D.hd_V1W2 hbV1 (Finset.mem_filter.mp h).1
      have hgb := hgM1 b hbM
      rw [hp1_neg b hnb] at hgb
      rw [hgU0 _ hr1U0]
      exact (SimpleGraph.mem_neighborFinset G _ _).1 (Finset.mem_inter.mp hgb).1
    · have ha' := hU_V1_sub a ha haV1
      have haM : a ∈ M1 := Finset.mem_union_right _ ha'
      have hna : a ∉ W2C := fun h => Finset.disjoint_left.mp D.hd_V1W2 haV1 (Finset.mem_filter.mp h).1
      have hga := hgM1 a haM
      rw [hp1_neg a hna] at hga
      rw [hgU0 _ hr1U0]
      exact ((SimpleGraph.mem_neighborFinset G _ _).1 (Finset.mem_inter.mp hga).1).symm
    · have hbU0 : b ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbV2)
      rw [hgU0 _ hr2U0, hgU0 _ hbU0, hf0_r2, hf0_V2 b hbV2]
      have hmem := hf2B b hbV2
      rw [hNw_union] at hmem
      exact (SimpleGraph.mem_neighborFinset G w _).1 (Finset.mem_inter.mp (Finset.mem_erase.mp hmem).2).1
    · have haU0 : a ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haV2)
      rw [hgU0 _ hr2U0, hgU0 _ haU0, hf0_r2, hf0_V2 a haV2]
      have hmem := hf2B a haV2
      rw [hNw_union] at hmem
      exact ((SimpleGraph.mem_neighborFinset G w _).1 (Finset.mem_inter.mp (Finset.mem_erase.mp hmem).2).1).symm
    · exact absurd hbW1 (hU_noW1 b hb)
    · exact absurd haW1 (hU_noW1 a ha)
    · have hbW2C := hU_W2_sub b hb hbW2
      have hbM : b ∈ M1 := Finset.mem_union_left _ hbW2C
      have hpU0 : D.par2 b ∈ U0 :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (D.hV2'_sub (D.hpar2_mem b hbW2)))
      have hgb := hgM1 b hbM
      rw [hp1_pos b hbW2C] at hgb
      rw [hgU0 _ hpU0]
      exact (SimpleGraph.mem_neighborFinset G _ _).1 (Finset.mem_inter.mp hgb).1
    · have haW2C := hU_W2_sub a ha haW2
      have haM : a ∈ M1 := Finset.mem_union_left _ haW2C
      have hpU0 : D.par2 a ∈ U0 :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (D.hV2'_sub (D.hpar2_mem a haW2)))
      have hga := hgM1 a haM
      rw [hp1_pos a haW2C] at hga
      rw [hgU0 _ hpU0]
      exact ((SimpleGraph.mem_neighborFinset G _ _).1 (Finset.mem_inter.mp hga).1).symm
  have hnotU : ∀ x, x ∉ U →
      x ∈ D.W1 ∨ (x ∈ D.W2 ∧ x ∉ W2C) ∨ (x ∈ D.V1 ∧ x ∉ D.V1') := by
    intro x hx
    rcases D.hcover x with rfl | rfl | hxV1 | hxV2 | hxW1 | hxW2
    · exact absurd (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hx
    · exact absurd (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hx
    · exact Or.inr (Or.inr ⟨hxV1, fun h => hx (Finset.mem_union_right _ (Finset.mem_union_right _ h))⟩)
    · exact absurd (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxV2))) hx
    · exact Or.inl hxW1
    · exact Or.inr (Or.inl ⟨hxW2, fun h => hx (Finset.mem_union_right _ (Finset.mem_union_left _ h))⟩)
  refine extend_leaves_to_copy G T U g hginj hgadj D.leafParent ?_ ?_ ?_
  · intro x hx
    rcases hnotU x hx with hxW1 | ⟨hxW2, _⟩ | ⟨hxV1, _⟩
    · rw [D.leafParent_W1 hxW1]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (D.hpar1_mem x hxW1))
    · rw [D.leafParent_W2 hxW2]
      exact Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (D.hV2'_sub (D.hpar2_mem x hxW2))))
    · rw [D.leafParent_V1 hxV1]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · intro x hx
    rcases hnotU x hx with hxW1 | ⟨hxW2, hxnotC⟩ | ⟨hxV1, _⟩
    · rw [D.leafParent_W1 hxW1]
      have hpM : D.par1 x ∈ M1 := Finset.mem_union_right _ (D.hpar1_mem x hxW1)
      exact hLdeg _ (Finset.mem_inter.mp (hgM1 _ hpM)).2
    · rw [D.leafParent_W2 hxW2]
      have hpV2 := D.hV2'_sub (D.hpar2_mem x hxW2)
      have hpU0 : D.par2 x ∈ U0 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpV2)
      rw [hgU0 _ hpU0, hf0_V2 _ hpV2]
      have hnotC : f2 (D.par2 x) ∉ NwC := fun hc =>
        hxnotC (Finset.mem_filter.mpr ⟨hxW2, Finset.mem_filter.mpr ⟨hpV2, hc⟩⟩)
      have hLmem : f2 (D.par2 x) ∈ NwL := (Finset.mem_union.mp (hf2B _ hpV2)).resolve_right hnotC
      exact hLdeg _ (Finset.mem_inter.mp (Finset.mem_erase.mp hLmem).2).2
    · rw [D.leafParent_V1 hxV1, hgU0 _ (Finset.mem_insert_self _ _), hf0_r1]
      exact hLdeg u huL
  · intro x hx
    rcases hnotU x hx with hxW1 | ⟨hxW2, _⟩ | ⟨hxV1, hxV1'⟩
    · exact D.adj_eq_leafParent (Or.inl hxW1)
    · exact D.adj_eq_leafParent (Or.inr (Or.inl hxW2))
    · exact D.adj_eq_leafParent (Or.inr (Or.inr (Or.inl ⟨hxV1, hxV1'⟩)))

/-- When every vertex of `G` has degree >= k, every diameter-5 tree embeds greedily. -/
private lemma embed_all_large {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ z : Fin n, k ≤ G.degree z)
    (T : SimpleGraph (Fin (k + 1))) (D : Diam5Decomp T) :
    Nonempty (T.Copy G) := by
  classical
  let u : Fin n := ⟨0, by omega⟩
  have hsum := D.card_sum
  have hpos : 0 < (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg u; omega
  obtain ⟨v, hvN⟩ := Finset.card_pos.mp hpos
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).1 hvN
  refine embed_two_stars G T D Finset.univ (fun z _ => hdeg z) D.V1 D.V2 Subset.rfl Subset.rfl
    D.hV1'_sub D.hV2'_sub u v huv (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) ?_ ?_
  · rw [Finset.inter_univ, Finset.card_erase_of_mem hvN, SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg u; omega
  · have huNv : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 huv.symm
    rw [Finset.inter_univ, Finset.card_erase_of_mem huNv, SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg v; omega

theorem lks_diam_five : ∀ (n k : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card → ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.diam = 5 → Nonempty (T.Copy G) := by
  classical
  intro n k hn G0 hdecG0 hL0 T hT hdiam
  obtain ⟨hk5, D, hRQ⟩ := build_diam5Decomp T hT hdiam
  have hsumT := D.card_sum
  have hP'Q : 2 * (D.V1'.card + D.V2.card) < k := by
    have := D.V1'_card_le_W1; omega
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G0.degree v
  let S : Finset (Fin n) := Finset.univ \ L
  have hL0' : n ≤ 2 * L.card := hL0
  have hLS_disj : Disjoint L S := Finset.disjoint_sdiff
  have hLS_union : L ∪ S = Finset.univ := by ext v; simp [S]
  have hS_le_L : S.card ≤ L.card := by
    have : L.card + S.card = n := by
      rw [← Finset.card_union_of_disjoint hLS_disj, hLS_union, Finset.card_univ, Fintype.card_fin]
    omega
  by_cases hSempty : S = ∅
  · have hdeg : ∀ z : Fin n, k ≤ G0.degree z := fun z => by
      have hz : z ∈ L := by
        have := Finset.mem_univ z
        rw [← hLS_union, hSempty, Finset.union_empty] at this
        exact this
      exact (Finset.mem_filter.mp hz).2
    exact embed_all_large hn G0 hdeg T D
  -- Delete all edges inside S so that S is independent, preserving all degrees in L!
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => G0.Adj u v ∧ (u ∈ L ∨ v ∈ L)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => G0.loopless.irrefl u h.1⟩ }
  have hG_le : ∀ {u v}, G.Adj u v → G0.Adj u v := fun h => h.1
  suffices hcopy : Nonempty (T.Copy G) by
    obtain ⟨c⟩ := hcopy
    exact ⟨⟨⟨c.toHom.toFun, fun hab => hG_le (c.toHom.map_rel' hab)⟩, c.injective⟩⟩
  have hG_deg_L : ∀ v ∈ L, G.degree v = G0.degree v := fun v hv => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp [G, SimpleGraph.mem_neighborFinset, hv]
  have hLdeg : ∀ v ∈ L, k ≤ G.degree v := fun v hv => by
    rw [hG_deg_L v hv]; exact (Finset.mem_filter.mp hv).2
  have hSdeg_lt : ∀ v ∈ S, G.degree v < k := fun v hv => by
    have hvL : v ∉ L := (Finset.mem_sdiff.mp hv).2
    have hlt0 : G0.degree v < k := by
      by_contra hge; push Not at hge
      exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    have hle : G.degree v ≤ G0.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw => by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1
    omega
  have hSindep : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := fun u hu v hv huv => by
    rcases huv.2 with h | h
    · exact (Finset.mem_sdiff.mp hu).2 h
    · exact (Finset.mem_sdiff.mp hv).2 h
  have hS_nbr_L : ∀ v ∈ S, G.neighborFinset v ∩ L = G.neighborFinset v := fun v hv => by
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
    intro hvw
    by_contra hwL
    exact hSindep v hv w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwL⟩) hvw
  -- Assume for contradiction no copy of T exists in G
  by_contra hno
  -- Partition V(G) into A, B, C, Dset
  let A : Finset (Fin n) := L.filter fun v => 2 * (G.neighborFinset v ∩ L).card < k
  let B : Finset (Fin n) := L.filter fun v => k ≤ 2 * (G.neighborFinset v ∩ L).card
  let C : Finset (Fin n) := S.filter fun v => k ≤ 2 * (G.neighborFinset v ∩ L).card
  let Dset : Finset (Fin n) := S.filter fun v => 2 * (G.neighborFinset v ∩ L).card < k
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v hA hB => by
    have := (Finset.mem_filter.mp hA).2; have := (Finset.mem_filter.mp hB).2; omega
  have hAB_union : A ∪ B = L := by
    ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hlt : 2 * (G.neighborFinset v ∩ L).card < k
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hCD_disj : Disjoint C Dset := Finset.disjoint_left.mpr fun v hC hD => by
    have := (Finset.mem_filter.mp hC).2; have := (Finset.mem_filter.mp hD).2; omega
  have hCD_union : C ∪ Dset = S := by
    ext v; simp only [C, Dset, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hge : k ≤ 2 * (G.neighborFinset v ∩ L).card
      · exact Or.inl ⟨h, hge⟩
      · exact Or.inr ⟨h, by omega⟩
  have hAL : A ⊆ L := Finset.filter_subset _ _
  have hBL : B ⊆ L := Finset.filter_subset _ _
  have hCS : C ⊆ S := Finset.filter_subset _ _
  have hDS : Dset ⊆ S := Finset.filter_subset _ _
  have hLC_disj : Disjoint L C := Disjoint.mono_right hCS hLS_disj
  have hLD_disj : Disjoint L Dset := Disjoint.mono_right hDS hLS_disj
  have hCL_D_disj : Disjoint (C ∪ L) Dset := by
    rw [Finset.disjoint_union_left]
    exact ⟨hCD_disj, hLD_disj⟩
  have hCL_D_union : (C ∪ L) ∪ Dset = Finset.univ := by
    rw [Finset.union_comm C L, Finset.union_assoc, hCD_union, hLS_union]
  have hL_card : A.card + B.card = L.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hS_card : C.card + Dset.card = S.card := by
    rw [← Finset.card_union_of_disjoint hCD_disj, hCD_union]
  -- Claim 1 (eq. 4): B is independent
  have hBindep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huL := hBL hu
    have hvL := hBL hv
    have huB := (Finset.mem_filter.mp hu).2
    have hvB := (Finset.mem_filter.mp hv).2
    have hvNu : v ∈ G.neighborFinset u ∩ L :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).2 huv, hvL⟩
    have huNv : u ∈ G.neighborFinset v ∩ L :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u).2 huv.symm, huL⟩
    apply hno
    refine embed_two_stars G T D L hLdeg D.V1' D.V2 D.hV1'_sub Subset.rfl Subset.rfl D.hV2'_sub
      u v huv (fun _ => huL) (fun _ => hvL) ?_ ?_
    · rw [Finset.card_erase_of_mem hvNu]; omega
    · rw [Finset.card_erase_of_mem huNv]; omega
  -- Claim 2 (eq. 5 & 6): N = N(B) ∩ L ⊆ A, deg_B(v) < k/4 for v ∈ N, and 2*|B| ≤ |N|
  let N : Finset (Fin n) := L.filter fun v => ∃ b ∈ B, G.Adj v b
  have hN_sub_A : N ⊆ A := by
    intro v hv
    have hvL := (Finset.mem_filter.mp hv).1
    obtain ⟨b, hbB, hvb⟩ := (Finset.mem_filter.mp hv).2
    have hvnotB : v ∉ B := fun hvB => hBindep v hvB b hbB hvb
    rw [← hAB_union] at hvL
    exact (Finset.mem_union.mp hvL).resolve_right hvnotB
  have hdegB_lt : ∀ v ∈ N, 4 * (G.neighborFinset v ∩ B).card < k := by
    intro v hv
    by_contra hge
    push Not at hge
    have hvL := (Finset.mem_filter.mp hv).1
    have hV12' : 2 * (D.V1'.card + D.V2'.card) < k := by
      have := Finset.card_le_card D.hV2'_sub; omega
    have hBdeg : ∀ u ∈ B, D.V2'.card + 1 ≤ (G.neighborFinset u ∩ L).card := fun u hu => by
      have := (Finset.mem_filter.mp hu).2; omega
    have hBdeg1 : ∀ u ∈ B, D.V1'.card + 1 ≤ (G.neighborFinset u ∩ L).card := fun u hu => by
      have := (Finset.mem_filter.mp hu).2; omega
    by_cases h1 : 4 * D.V1'.card < k
    · exact hno (embed_via_indep_B G T D L B hBL hLdeg hBindep v hvL (by omega) hBdeg)
    · have h2 : 4 * D.V2'.card < k := by omega
      exact hno (embed_via_indep_B G T D.swap L B hBL hLdeg hBindep v hvL
        (by change D.V2'.card + 1 ≤ _; omega) hBdeg1)
  have hN_ge_2B : 2 * B.card ≤ N.card := by
    have helow : 2 * k * B.card ≤ 4 * eCount G B N := by
      have h1 : B.card * k ≤ 2 * eCount G B N := by
        calc B.card * k = ∑ _b ∈ B, k := by simp
          _ ≤ ∑ b ∈ B, 2 * (G.neighborFinset b ∩ L).card :=
              Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
          _ = 2 * ∑ b ∈ B, (G.neighborFinset b ∩ L).card := by rw [Finset.mul_sum]
          _ = 2 * eCount G B N := by
              congr 1
              refine Finset.sum_congr rfl fun b hb => ?_
              congr 1; ext v
              simp only [N, Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨fun ⟨hbv, hvL⟩ => ⟨hbv, hvL, b, hb, hbv.symm⟩, fun ⟨hbv, hvL, _⟩ => ⟨hbv, hvL⟩⟩
      have hcomm : 2 * k * B.card = 2 * (B.card * k) := by ring
      omega
    have heup : 4 * eCount G B N ≤ k * N.card := by
      rw [eCount_comm]
      calc 4 * eCount G N B = ∑ v ∈ N, 4 * (G.neighborFinset v ∩ B).card := by
              rw [eCount, Finset.mul_sum]
        _ ≤ ∑ _v ∈ N, k := Finset.sum_le_sum fun v hv => Nat.le_of_lt (hdegB_lt v hv)
        _ = N.card * k := by simp
        _ = k * N.card := Nat.mul_comm _ _
    have hmul : k * (2 * B.card) ≤ k * N.card := by
      have : k * (2 * B.card) = 2 * k * B.card := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < k)
  -- Claim 3 (eq. 7, 8, 9): X = {v ∈ L : k ≤ 2*d_{C∪L}(v)} has e(X, C) = 0, so X = B and e(B, C) = 0
  let X : Finset (Fin n) := L.filter fun v => k ≤ 2 * (G.neighborFinset v ∩ (C ∪ L)).card
  have hXC : ∀ u ∈ X, ∀ v ∈ C, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huL := (Finset.mem_filter.mp hu).1
    have huCL := (Finset.mem_filter.mp hu).2
    have hvC := (Finset.mem_filter.mp hv).2
    have hvNuCL : v ∈ G.neighborFinset u ∩ (C ∪ L) :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).2 huv, Finset.mem_union_left _ hv⟩
    apply hno
    refine embed_via_CL G T D L C hLC_disj hLdeg (fun z hz => (Finset.mem_filter.mp hz).2)
      hRQ u v huL huv hvC ?_ ?_
    · intro z hz hvz
      exact hSindep z (hCS hz) v (hCS hv) ((SimpleGraph.mem_neighborFinset G z v).1 hvz)
    · rw [Finset.card_erase_of_mem hvNuCL]; omega
  have hBX : B ⊆ X := fun u hu => by
    refine Finset.mem_filter.mpr ⟨hBL hu, ?_⟩
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 : (G.neighborFinset u ∩ L).card ≤ (G.neighborFinset u ∩ (C ∪ L)).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_right)
    omega
  have hBC : ∀ b ∈ B, ∀ c ∈ C, ¬ G.Adj b c := fun b hb c hc => hXC b (hBX hb) c hc
  have hXB : X ⊆ B := fun u hu => by
    have huL := (Finset.mem_filter.mp hu).1
    have huCL := (Finset.mem_filter.mp hu).2
    have heq : G.neighborFinset u ∩ (C ∪ L) = G.neighborFinset u ∩ L := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_union, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨huz, h⟩ => h.elim (fun hzC => absurd huz (hXC u hu z hzC)) (fun hzL => ⟨huz, hzL⟩),
        fun ⟨huz, hzL⟩ => ⟨huz, Or.inr hzL⟩⟩
    rw [heq] at huCL
    exact Finset.mem_filter.mpr ⟨huL, huCL⟩
  have hA_CL : ∀ a ∈ A, 2 * (G.neighborFinset a ∩ (C ∪ L)).card < k := fun a ha => by
    by_contra hge; push Not at hge
    have haX : a ∈ X := Finset.mem_filter.mpr ⟨hAL ha, hge⟩
    exact Finset.disjoint_left.mp hAB_disj ha (hXB haX)
  -- Claim 4a (eq. 10): Dset is nonempty
  have hD_ne : Dset.Nonempty := by
    by_contra hDempty
    rw [Finset.not_nonempty_iff_eq_empty] at hDempty
    have hCS_eq : C = S := by rw [← hCD_union, hDempty, Finset.union_empty]
    have hCne : C.Nonempty := by rw [hCS_eq]; exact Finset.nonempty_iff_ne_empty.mpr hSempty
    obtain ⟨c, hc⟩ := hCne
    have hcdeg := (Finset.mem_filter.mp hc).2
    have hpos : 0 < (G.neighborFinset c ∩ L).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have hca : G.Adj c a := (SimpleGraph.mem_neighborFinset G c a).1 (Finset.mem_inter.mp ha).1
    have haL : a ∈ L := (Finset.mem_inter.mp ha).2
    have haA : a ∈ A := by
      rw [← hAB_union] at haL
      exact (Finset.mem_union.mp haL).resolve_right (fun haB => hBC a haB c hc hca.symm)
    have haCL := hA_CL a haA
    have haD : G.neighborFinset a ∩ Dset = ∅ := by rw [hDempty, Finset.inter_empty]
    have hsplit : (G.neighborFinset a ∩ (C ∪ L)).card + (G.neighborFinset a ∩ Dset).card = G.degree a := by
      rw [← Finset.card_union_of_disjoint
            (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCL_D_disj),
        ← Finset.inter_union_distrib_left, hCL_D_union, Finset.inter_univ,
        SimpleGraph.card_neighborFinset_eq_degree]
    rw [haD, Finset.card_empty] at hsplit
    have had := hLdeg a (hAL haA)
    omega
  -- Claim 4b (eq. 11): exists w ∈ N with k ≤ 4 * d_{C ∪ L}(w)
  have hex_w : ∃ w ∈ N, k ≤ 4 * (G.neighborFinset w ∩ (C ∪ L)).card := by
    by_contra hno_w
    push Not at hno_w
    have hAD_low : 2 * k * (A \ N).card + 3 * k * N.card ≤ 4 * eCount G A Dset := by
      have hpart : eCount G A Dset = eCount G (A \ N) Dset + eCount G N Dset := by
        rw [← eCount_union_left G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hN_sub_A]
      rw [hpart, Nat.mul_add]
      have h1 : 2 * k * (A \ N).card ≤ 4 * eCount G (A \ N) Dset := by
        calc 2 * k * (A \ N).card = ∑ _a ∈ A \ N, 2 * k := by simp [Nat.mul_comm]
          _ ≤ ∑ a ∈ A \ N, 4 * (G.neighborFinset a ∩ Dset).card := by
              refine Finset.sum_le_sum fun a ha => ?_
              have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
              have hsplit : (G.neighborFinset a ∩ (C ∪ L)).card + (G.neighborFinset a ∩ Dset).card =
                  G.degree a := by
                rw [← Finset.card_union_of_disjoint
                      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCL_D_disj),
                  ← Finset.inter_union_distrib_left, hCL_D_union, Finset.inter_univ,
                  SimpleGraph.card_neighborFinset_eq_degree]
              have hCL := hA_CL a haA
              have hd := hLdeg a (hAL haA)
              omega
          _ = 4 * eCount G (A \ N) Dset := by rw [eCount, Finset.mul_sum]
      have h2 : 3 * k * N.card ≤ 4 * eCount G N Dset := by
        calc 3 * k * N.card = ∑ _w ∈ N, 3 * k := by simp [Nat.mul_comm]
          _ ≤ ∑ w ∈ N, 4 * (G.neighborFinset w ∩ Dset).card := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hsplit : (G.neighborFinset w ∩ (C ∪ L)).card + (G.neighborFinset w ∩ Dset).card =
                  G.degree w := by
                rw [← Finset.card_union_of_disjoint
                      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCL_D_disj),
                  ← Finset.inter_union_distrib_left, hCL_D_union, Finset.inter_univ,
                  SimpleGraph.card_neighborFinset_eq_degree]
              have hCL := hno_w w hw
              have hd := hLdeg w ((Finset.mem_filter.mp hw).1)
              omega
          _ = 4 * eCount G N Dset := by rw [eCount, Finset.mul_sum]
      omega
    have hAD_up : 4 * eCount G A Dset < 2 * k * Dset.card := by
      rw [eCount_comm]
      calc 4 * eCount G Dset A = ∑ d ∈ Dset, 4 * (G.neighborFinset d ∩ A).card := by
              rw [eCount, Finset.mul_sum]
        _ < ∑ _d ∈ Dset, 2 * k := by
              refine Finset.sum_lt_sum_of_nonempty hD_ne fun d hd => ?_
              have h1 := (Finset.mem_filter.mp hd).2
              have h2 : (G.neighborFinset d ∩ A).card ≤ (G.neighborFinset d ∩ L).card :=
                Finset.card_le_card (Finset.inter_subset_inter_left hAL)
              omega
        _ = 2 * k * Dset.card := by simp [Nat.mul_comm]
    have hAN_card : (A \ N).card + N.card = A.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hN_sub_A]
    have hmul : k * (2 * A.card + N.card) < k * (2 * Dset.card) := by
      have h1 : 2 * k * (A \ N).card + 3 * k * N.card = k * (2 * A.card + N.card) := by
        have hle : N.card ≤ A.card := Finset.card_le_card hN_sub_A
        have hsub : (A \ N).card = A.card - N.card := by omega
        rw [hsub]
        zify [hle]
        ring
      have h2 : k * (2 * Dset.card) = 2 * k * Dset.card := by ring
      omega
    have hlt : 2 * A.card + N.card < 2 * Dset.card := Nat.lt_of_mul_lt_mul_left hmul
    omega
  obtain ⟨w, hwN, hwCL⟩ := hex_w
  have hwL : w ∈ L := (Finset.mem_filter.mp hwN).1
  obtain ⟨uB, huB, hwu⟩ := (Finset.mem_filter.mp hwN).2
  -- Claim 5 (eq. 12 & 13): k ≤ 4 * |V1'| and hence 4 * |V2| < k
  have hV1'_ge : k ≤ 4 * D.V1'.card := by
    by_contra hlt
    push Not at hlt
    have huCL : uB ∈ G.neighborFinset w ∩ (C ∪ L) :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w uB).2 hwu,
        Finset.mem_union_right _ (hBL huB)⟩
    apply hno
    refine embed_via_CL G T D L C hLC_disj hLdeg (fun z hz => (Finset.mem_filter.mp hz).2)
      hRQ w uB hwL hwu (Finset.mem_filter.mp huB).2 ?_ ?_
    · intro z hz huz
      exact hBC uB huB z hz ((SimpleGraph.mem_neighborFinset G z uB).1 huz).symm
    · rw [Finset.card_erase_of_mem huCL]; omega
  have hV2_lt : 4 * D.V2.card < k := by
    have := D.V1'_card_le_W1; omega
  -- Claim 6 (eq. 14): k ≤ 2 * (|V1'| + |W2|)
  have hP'W2_ge : k ≤ 2 * (D.V1'.card + D.W2.card) := by
    by_contra hlt
    push Not at hlt
    exact hno (embed_claim6 G T D L B C hBL hLC_disj hLdeg
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (fun z hz => (Finset.mem_filter.mp hz).2) hBC hP'Q hV2_lt hlt w uB hwL huB hwu hwCL)
  -- Claim 7 (eq. 15): 2 * (|V1| + |V2|) < k
  have hV12_lt : 2 * (D.V1.card + D.V2.card) < k := by
    have := D.V1'_card_le_W1; omega
  -- Claim 8 (eq. 16): N~ = N(B ∪ C) ∩ L ⊆ A, and ∀ v ∈ N~, 4 * d_L(v) < k
  let Nt : Finset (Fin n) := L.filter fun v => ∃ z ∈ B ∪ C, G.Adj v z
  have hNt_sub_A : Nt ⊆ A := by
    intro v hv
    have hvL := (Finset.mem_filter.mp hv).1
    obtain ⟨z, hzBC, hvz⟩ := (Finset.mem_filter.mp hv).2
    have hvnotB : v ∉ B := fun hvB => by
      rcases Finset.mem_union.mp hzBC with hzB | hzC
      · exact hBindep v hvB z hzB hvz
      · exact hBC v hvB z hzC hvz
    rw [← hAB_union] at hvL
    exact (Finset.mem_union.mp hvL).resolve_right hvnotB
  have hNt_degL : ∀ v ∈ Nt, 4 * (G.neighborFinset v ∩ L).card < k := by
    intro v hv
    by_contra hge
    push Not at hge
    have hvL := (Finset.mem_filter.mp hv).1
    obtain ⟨u, huBC, hvu⟩ := (Finset.mem_filter.mp hv).2
    have hu_degL : k ≤ 2 * (G.neighborFinset u ∩ L).card := by
      rcases Finset.mem_union.mp huBC with huB' | huC'
      · exact (Finset.mem_filter.mp huB').2
      · exact (Finset.mem_filter.mp huC').2
    have h1 : D.V2.card ≤ ((G.neighborFinset v ∩ L).erase u).card := by
      have : (G.neighborFinset v ∩ L).card - 1 ≤ ((G.neighborFinset v ∩ L).erase u).card := by
        by_cases hm : u ∈ G.neighborFinset v ∩ L
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      omega
    have h2 : D.V2.card + D.V1.card ≤ ((G.neighborFinset u ∩ L).erase v).card := by
      have hvNuL : v ∈ G.neighborFinset u ∩ L :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).2 hvu.symm, hvL⟩
      rw [Finset.card_erase_of_mem hvNuL]; omega
    exact hno (embed_two_stars G T D.swap L hLdeg D.V2 D.V1 Subset.rfl Subset.rfl
      D.hV2'_sub D.hV1'_sub v u hvu (fun h => absurd rfl h) (fun h => absurd rfl h) h1 h2)
  -- Claim 9: Final 4x double-counting contradiction!
  -- Step 9a: e(B, L) = e(B, Nt) and e(C, L) = e(C, Nt)
  have heBL_Nt : eCount G B L = eCount G B Nt := by
    refine Finset.sum_congr rfl fun b hb => ?_
    congr 1; ext v
    simp only [Nt, Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hbv, hvL⟩ => ⟨hbv, hvL, b, Finset.mem_union_left _ hb, hbv.symm⟩,
      fun ⟨hbv, hvL, _⟩ => ⟨hbv, hvL⟩⟩
  have heCL_Nt : eCount G C L = eCount G C Nt := by
    refine Finset.sum_congr rfl fun c hc => ?_
    congr 1; ext v
    simp only [Nt, Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hcv, hvL⟩ => ⟨hcv, hvL, c, Finset.mem_union_right _ hc, hcv.symm⟩,
      fun ⟨hcv, hvL, _⟩ => ⟨hcv, hvL⟩⟩
  -- Step 9b: lower bound on 4*e(Dset, L) and upper bound 2*k*|Dset|
  have hBC_disj : Disjoint B C := Disjoint.mono_left hBL hLC_disj
  have heDL_up : 4 * eCount G Dset L ≤ 2 * k * Dset.card := by
    calc 4 * eCount G Dset L = ∑ d ∈ Dset, 4 * (G.neighborFinset d ∩ L).card := by
            rw [eCount, Finset.mul_sum]
      _ ≤ ∑ _d ∈ Dset, 2 * k := Finset.sum_le_sum fun d hd => by
            have := (Finset.mem_filter.mp hd).2; omega
      _ = 2 * k * Dset.card := by simp [Nat.mul_comm]
  have heANt_D : 2 * k * (A \ Nt).card ≤ 4 * eCount G (A \ Nt) Dset := by
    calc 2 * k * (A \ Nt).card = ∑ _a ∈ A \ Nt, 2 * k := by simp [Nat.mul_comm]
      _ ≤ ∑ a ∈ A \ Nt, 4 * (G.neighborFinset a ∩ Dset).card := by
          refine Finset.sum_le_sum fun a ha => ?_
          have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
          have hsplit : (G.neighborFinset a ∩ (C ∪ L)).card + (G.neighborFinset a ∩ Dset).card =
              G.degree a := by
            rw [← Finset.card_union_of_disjoint
                  (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCL_D_disj),
              ← Finset.inter_union_distrib_left, hCL_D_union, Finset.inter_univ,
              SimpleGraph.card_neighborFinset_eq_degree]
          have hCL := hA_CL a haA
          have hd := hLdeg a (hAL haA)
          omega
      _ = 4 * eCount G (A \ Nt) Dset := by rw [eCount, Finset.mul_sum]
  have heNt_S : 3 * k * Nt.card ≤ 4 * eCount G Nt S := by
    calc 3 * k * Nt.card = ∑ _v ∈ Nt, 3 * k := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ Nt, 4 * (G.neighborFinset v ∩ S).card := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hsplit : (G.neighborFinset v ∩ L).card + (G.neighborFinset v ∩ S).card = G.degree v := by
            rw [← Finset.card_union_of_disjoint
                  (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hLS_disj),
              ← Finset.inter_union_distrib_left, hLS_union, Finset.inter_univ,
              SimpleGraph.card_neighborFinset_eq_degree]
          have hLlt := hNt_degL v hv
          have hd := hLdeg v (Finset.mem_filter.mp hv).1
          omega
      _ = 4 * eCount G Nt S := by rw [eCount, Finset.mul_sum]
  have heNt_split : eCount G Nt S = eCount G Nt C + eCount G Nt Dset := by
    rw [← hCD_union, eCount_union_right G hCD_disj]
  have heB_split : eCount G B Nt + eCount G B Dset = ∑ b ∈ B, G.degree b := by
    have h1 : eCount G B L + eCount G B C + eCount G B Dset = eCount G B Finset.univ := by
      rw [← eCount_union_right G hLC_disj, ← eCount_union_right G (by
            rw [Finset.disjoint_union_left]; exact ⟨hLD_disj, hCD_disj⟩)]
      congr 1
      calc (L ∪ C) ∪ Dset = L ∪ (C ∪ Dset) := Finset.union_assoc _ _ _
        _ = L ∪ S := by rw [hCD_union]
        _ = Finset.univ := hLS_union
    rw [eCount_eq_zero_of_no_adj G hBC, add_zero, heBL_Nt, eCount_univ_right] at h1
    exact h1
  have heB_low : k * B.card ≤ eCount G B Nt + eCount G B Dset := by
    rw [heB_split]
    calc k * B.card = ∑ _b ∈ B, k := by simp [Nat.mul_comm]
      _ ≤ ∑ b ∈ B, G.degree b := Finset.sum_le_sum fun b hb => hLdeg b (hBL hb)
  have heDL_decomp : eCount G Dset L = eCount G (A \ Nt) Dset + eCount G Nt Dset + eCount G B Dset := by
    have hL_eq : eCount G L Dset = eCount G (A ∪ B) Dset := congrArg (fun X => eCount G X Dset) hAB_union.symm
    rw [eCount_comm, hL_eq, eCount_union_left G hAB_disj]
    have hA_split : eCount G A Dset = eCount G (A \ Nt) Dset + eCount G Nt Dset := by
      rw [← eCount_union_left G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNt_sub_A]
    rw [hA_split]
  have heBCNt_split : eCount G (B ∪ C) Nt = eCount G B Nt + eCount G C Nt :=
    eCount_union_left G hBC_disj
  have heBCNt_up : 4 * eCount G (B ∪ C) Nt ≤ 2 * k * Nt.card := by
    rw [eCount_comm]
    calc 4 * eCount G Nt (B ∪ C) = ∑ v ∈ Nt, 4 * (G.neighborFinset v ∩ (B ∪ C)).card := by
            rw [eCount, Finset.mul_sum]
      _ ≤ ∑ _v ∈ Nt, 2 * k := Finset.sum_le_sum fun v hv => by
            have h1 := hA_CL v (hNt_sub_A hv)
            have hsub : B ∪ C ⊆ C ∪ L := Finset.union_subset
              (hBL.trans Finset.subset_union_right) Finset.subset_union_left
            have h2 : (G.neighborFinset v ∩ (B ∪ C)).card ≤ (G.neighborFinset v ∩ (C ∪ L)).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left hsub)
            omega
      _ = 2 * k * Nt.card := by simp [Nat.mul_comm]
  have hANt_card : (A \ Nt).card + Nt.card = A.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNt_sub_A]
  have hNt_ge : 2 * (B.card + C.card) ≤ Nt.card := by
    have hcommC : eCount G Nt C = eCount G C Nt := eCount_comm G Nt C
    have hsub1 : 2 * k * (A \ Nt).card + 3 * k * Nt.card = 2 * k * A.card + k * Nt.card := by
      have hle : Nt.card ≤ A.card := Finset.card_le_card hNt_sub_A
      have hsub : (A \ Nt).card = A.card - Nt.card := by omega
      rw [hsub]
      zify [hle]
      ring
    have h4B : 4 * k * B.card ≤ 4 * eCount G B Nt + 4 * eCount G B Dset := by
      have e4B : 4 * k * B.card = 4 * (k * B.card) := by ring
      omega
    have hstep1 : 2 * k * A.card + k * Nt.card + 4 * k * B.card ≤
        2 * k * Dset.card + 4 * eCount G (B ∪ C) Nt := by omega
    have hstep2 : 2 * k * (C.card + Dset.card) ≤ 2 * k * (A.card + B.card) :=
      Nat.mul_le_mul_left (2 * k) (by omega)
    have hstep3 : 2 * k * B.card + 2 * k * C.card + k * Nt.card ≤ 2 * k * Nt.card := by
      have e0 : 4 * k * B.card = 2 * k * B.card + 2 * k * B.card := by ring
      have e1 : 2 * k * (C.card + Dset.card) = 2 * k * C.card + 2 * k * Dset.card := Nat.mul_add _ _ _
      have e2 : 2 * k * (A.card + B.card) = 2 * k * A.card + 2 * k * B.card := Nat.mul_add _ _ _
      omega
    have hmul : k * (2 * (B.card + C.card)) ≤ k * Nt.card := by
      have e3 : k * (2 * (B.card + C.card)) = 2 * k * B.card + 2 * k * C.card := by ring
      have e4 : 2 * k * Nt.card = k * Nt.card + k * Nt.card := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < k)
  -- Step 9c: Final double count on 4 * e(A, S)
  have heAS_low : 2 * k * A.card + k * Nt.card ≤ 4 * eCount G A S := by
    have hA_split : eCount G A S = eCount G (A \ Nt) S + eCount G Nt S := by
      rw [← eCount_union_left G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNt_sub_A]
    have h1 : eCount G (A \ Nt) Dset ≤ eCount G (A \ Nt) S := eCount_mono_right G hDS
    have hsub1 : 2 * k * (A \ Nt).card + 3 * k * Nt.card = 2 * k * A.card + k * Nt.card := by
      have hle : Nt.card ≤ A.card := Finset.card_le_card hNt_sub_A
      have hsub : (A \ Nt).card = A.card - Nt.card := by omega
      rw [hsub]
      zify [hle]
      ring
    omega
  have heAS_up : 4 * eCount G A S < 2 * k * Dset.card + 4 * k * C.card := by
    rw [← hCD_union, eCount_union_right G hCD_disj, Nat.mul_add]
    have h1 : 4 * eCount G A Dset < 2 * k * Dset.card := by
      rw [eCount_comm]
      calc 4 * eCount G Dset A = ∑ d ∈ Dset, 4 * (G.neighborFinset d ∩ A).card := by
              rw [eCount, Finset.mul_sum]
        _ < ∑ _d ∈ Dset, 2 * k := by
              refine Finset.sum_lt_sum_of_nonempty hD_ne fun d hd => ?_
              have h1 := (Finset.mem_filter.mp hd).2
              have h2 : (G.neighborFinset d ∩ A).card ≤ (G.neighborFinset d ∩ L).card :=
                Finset.card_le_card (Finset.inter_subset_inter_left hAL)
              omega
        _ = 2 * k * Dset.card := by simp [Nat.mul_comm]
    have h2 : 4 * eCount G A C ≤ 4 * k * C.card := by
      rw [eCount_comm]
      calc 4 * eCount G C A = ∑ c ∈ C, 4 * (G.neighborFinset c ∩ A).card := by
              rw [eCount, Finset.mul_sum]
        _ ≤ ∑ _c ∈ C, 4 * k := Finset.sum_le_sum fun c hc => by
              have hle : (G.neighborFinset c ∩ A).card ≤ G.degree c := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_le_card Finset.inter_subset_left
              have hlt := hSdeg_lt c (hCS hc)
              omega
        _ = 4 * k * C.card := by simp [Nat.mul_comm]
    omega
  -- Combine: 2*k*(A+B+C) <= 2*k*A + k*Nt <= 4*e(A,S) < 2*k*(D+C) + 2*k*C = 2*k*S + 2*k*C => L < S!
  have hkNt : 2 * k * B.card + 2 * k * C.card ≤ k * Nt.card := by
    have h1 := Nat.mul_le_mul_left k hNt_ge
    have e1 : k * (2 * (B.card + C.card)) = 2 * k * B.card + 2 * k * C.card := by ring
    omega
  have hfinal : 2 * k * L.card < 2 * k * S.card := by
    have eL : 2 * k * L.card = 2 * k * A.card + 2 * k * B.card := by rw [← hL_card, Nat.mul_add]
    have eS : 2 * k * S.card = 2 * k * C.card + 2 * k * Dset.card := by rw [← hS_card, Nat.mul_add]
    have e4C : 4 * k * C.card = 2 * k * C.card + 2 * k * C.card := by ring
    omega
  have hL_lt_S : L.card < S.card := Nat.lt_of_mul_lt_mul_left hfinal
  omega

end MainProof

end LKS_Diam5

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R2.H1 := by
  intro n k hn G _ hS T hT hdiam
  by_cases h4 : T.diam ≤ 4
  · exact LKS_Diam4.lks_diam_le_four n k hn G hS T hT h4
  · exact LKS_Diam5.lks_diam_five n k hn G hS T hT (by omega)
