import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R3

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

private theorem lks_diam_le_four : OMA.R_aist_loebl_komlos_sos_conjecture_R3.H1 := by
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

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R3.H1 :=
  LKS_Diam4.lks_diam_le_four
