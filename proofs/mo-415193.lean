import OMAStatements.S_mo_415193
import Mathlib

namespace OMA.H415193

open SimpleGraph OMA.S_mo_415193

universe u
variable {V : Type u}

theorem exists_parent {T : SimpleGraph V} (hc : T.Connected) (c v : V) (L : ℕ)
    (h : T.dist c v = L + 1) : ∃ u, T.Adj u v ∧ T.dist c u = L := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v c
  rw [SimpleGraph.dist_comm] at h
  cases p with
  | nil => simp at h
  | cons hadj q =>
    rename_i w
    refine ⟨w, hadj.symm, ?_⟩
    have h1 : T.dist w c ≤ L := by
      have := dist_le q
      simp at hp
      omega
    have h2 : T.dist v c ≤ T.dist v w + T.dist w c := hc.dist_triangle
    have h3 : T.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj
    rw [SimpleGraph.dist_comm]
    omega

theorem parent_unique {T : SimpleGraph V} (hT : T.IsTree) (c : V) {u v w : V}
    (huv : T.Adj u v) (huw : T.Adj u w)
    (hv : T.dist c v + 1 = T.dist c u) (hw : T.dist c w + 1 = T.dist c u) : v = w := by
  obtain ⟨pv, hpv⟩ := hT.connected.exists_walk_length_eq_dist c v
  obtain ⟨pw, hpw⟩ := hT.connected.exists_walk_length_eq_dist c w
  have h1 : (pv.concat huv.symm).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat]; omega)
  have h2 : (pw.concat huw.symm).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat]; omega)
  have h3 := (hT.existsUnique_path c u).unique h1 h2
  have h4 := congrArg Walk.penultimate h3
  simpa using h4

theorem adj_step {T : SimpleGraph V} (hT : T.IsTree) (c : V) {v w : V} (hadj : T.Adj v w) :
    T.dist c v = T.dist c w + 1 ∨ T.dist c w = T.dist c v + 1 :=
  hT.dist_eq_dist_add_one_of_adj c hadj

theorem no_triangle {T : SimpleGraph V} (hT : T.IsTree) {a b c : V}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hac : T.Adj a c) : False := by
  have h1 : T.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
  have h2 : T.dist a c = 1 := dist_eq_one_iff_adj.mpr hac
  have := adj_step hT a hbc
  omega

theorem no_c4 {T : SimpleGraph V} (hT : T.IsTree) {a b c d : V}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) (hda : T.Adj d a) (hac : a ≠ c) :
    b = d := by
  have h1 : T.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
  have h2 : T.dist a d = 1 := dist_eq_one_iff_adj.mpr hda.symm
  have h3 := adj_step hT a hbc
  have h4 : T.dist a c ≠ 0 := by
    intro h
    exact hac ((hT.connected.dist_eq_zero_iff).mp h)
  exact parent_unique hT a hbc.symm hcd (by omega) (by omega)



theorem nsb_iff [Nonempty V] (G : SimpleGraph V) : NoSpanningBiclique G ↔ Gᶜ.Connected := by
  constructor
  · intro h
    refine ⟨fun u v => ?_⟩
    by_contra hr
    obtain ⟨a, ha, b, hb, hab⟩ := h {x | Gᶜ.Reachable u x} ⟨u, Reachable.refl u⟩ ⟨v, hr⟩
    apply hb
    have hne : a ≠ b := by
      rintro rfl
      exact hb ha
    have hadj : Gᶜ.Adj a b := by
      rw [compl_adj]
      exact ⟨hne, hab⟩
    exact Reachable.trans ha hadj.reachable
  · intro h S ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨p⟩ := h u v
    obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart S hu hv
    refine ⟨d.fst, hd1, d.snd, hd2, ?_⟩
    have := d.adj
    rw [compl_adj] at this
    exact this.2

theorem part1 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    (Gᶜ.IsTree ↔ NoSpanningBiclique G ∧
        ∀ H : SimpleGraph (Fin n), G ≤ H → NoSpanningBiclique H → G = H) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [isTree_iff_minimal_connected]
  constructor
  · intro h
    refine ⟨(nsb_iff G).mpr h.prop, fun H hGH hH => ?_⟩
    have h1 : Hᶜ.Connected := (nsb_iff H).mp hH
    have h2 : Hᶜ ≤ Gᶜ := compl_le_compl hGH
    have h3 : Gᶜ ≤ Hᶜ := h.le_of_le h1 h2
    exact le_antisymm hGH (compl_le_compl_iff_le.mp h3)
  · rintro ⟨h1, h2⟩
    refine ⟨(nsb_iff G).mp h1, fun K hK hle => ?_⟩
    have h3 : G ≤ Kᶜ := le_compl_comm.mp hle
    have h4 : NoSpanningBiclique Kᶜ := by
      rw [nsb_iff, compl_compl]
      exact hK
    have h5 := h2 Kᶜ h3 h4
    rw [h5, compl_compl]


theorem two_col {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ c : V → Bool, ∀ u v, T.Adj u v → c u ≠ c v := by
  obtain ⟨r⟩ := hT.connected.nonempty
  refine ⟨fun v => decide (T.dist r v % 2 = 0), fun u v huv => ?_⟩
  have := adj_step hT r huv
  simp only [ne_eq, decide_eq_decide]
  omega

theorem adj_of_not_compl {G : SimpleGraph V} {a b : V} (hne : a ≠ b) (h : ¬ Gᶜ.Adj a b) :
    G.Adj a b := by
  rw [compl_adj] at h
  by_contra h'
  exact h ⟨hne, h'⟩

theorem compl_of_not_adj {G : SimpleGraph V} {a b : V} (hne : a ≠ b) (h : ¬ G.Adj a b) :
    Gᶜ.Adj a b := by
  rw [compl_adj]
  exact ⟨hne, h⟩

theorem not_adj_of_compl {G : SimpleGraph V} {a b : V} (h : Gᶜ.Adj a b) : ¬ G.Adj a b := by
  rw [compl_adj] at h
  exact h.2

theorem exists_level {T : SimpleGraph V} (hc : T.Connected) (u v : V) :
    ∀ k, k ≤ T.dist u v → ∃ w, T.dist u w = T.dist u v - k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨v, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨w, hw⟩ := ih (by omega)
    obtain ⟨x, _, hx⟩ := exists_parent hc u w (T.dist u v - k - 1) (by omega)
    exact ⟨x, by omega⟩

theorem c4_embed (G : SimpleGraph V) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d) (nac : a ≠ c) (nbd : b ≠ d) :
    Nonempty (cycleGraph 4 ↪g G) := by
  have nab := hab.ne
  have nbc := hbc.ne
  have ncd := hcd.ne
  have nda := hda.ne
  have hinj : Function.Injective ![a, b, c, d] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨⟨⟨![a, b, c, d], hinj⟩, ?_⟩⟩
  intro i j
  have hba := hab.symm
  have hcb := hbc.symm
  have hdc := hcd.symm
  have had := hda.symm
  have hca : ¬ G.Adj c a := fun h => hac h.symm
  have hdb : ¬ G.Adj d b := fun h => hbd h.symm
  fin_cases i <;> fin_cases j <;> simp_all [cycleGraph_adj] <;> decide

theorem cyc_not_adj (m : ℕ) (u v : Fin m) (h1 : u.val + 2 ≤ v.val) (h2 : v.val + 2 ≤ u.val + m) :
    ¬ (cycleGraph m).Adj u v := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  have hu := u.isLt
  have hv := v.isLt
  have e1 : (m - v.val + u.val) % m = m - v.val + u.val := Nat.mod_eq_of_lt (by omega)
  have e2 : (m - u.val + v.val) % m = v.val - u.val := by
    rw [show m - u.val + v.val = (v.val - u.val) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2]
  omega

theorem two_k2_aux {T : SimpleGraph V} (hT : T.IsTree) (hd : ∀ x y, T.dist x y ≤ 3)
    {a b c d : V} (hab : T.Adj a b) (hcd : T.Adj c d) (hbc : ¬ T.Adj b c)
    (h1 : T.dist a d = T.dist a c + 1) (h2 : 2 ≤ T.dist a c) : False := by
  have h3 := hd a d
  have h4 := adj_step hT d hab
  have h5 := hd b d
  rw [SimpleGraph.dist_comm (u := d) (v := a), SimpleGraph.dist_comm (u := d) (v := b)] at h4
  obtain ⟨y, hyd, hy⟩ := exists_parent hT.connected b d 1 (by omega)
  have hby : T.Adj b y := dist_eq_one_iff_adj.mp hy
  have h6 := adj_step hT a hyd
  have h7 := hd a y
  have h8 : y = c := parent_unique hT a hyd.symm hcd.symm (by omega) (by omega)
  exact hbc (h8 ▸ hby)

theorem two_k2 {T : SimpleGraph V} (hT : T.IsTree) (hd : ∀ x y, T.dist x y ≤ 3)
    {a b c d : V} (hab : T.Adj a b) (hcd : T.Adj c d)
    (hac : ¬ T.Adj a c) (had : ¬ T.Adj a d) (hbc : ¬ T.Adj b c) (hbd : ¬ T.Adj b d)
    (nac : a ≠ c) (nad : a ≠ d) : False := by
  have h1 := hT.connected.one_lt_dist_of_ne_of_not_adj nac hac
  have h2 := hT.connected.one_lt_dist_of_ne_of_not_adj nad had
  rcases adj_step hT a hcd with h | h
  · exact two_k2_aux hT hd hab hcd.symm hbd h (by omega)
  · exact two_k2_aux hT hd hab hcd hbc h (by omega)

theorem chordal_iff [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    Chordal G ↔ Gᶜ.diam ≤ 3 := by
  have : Nonempty V := hT.connected.nonempty
  have hfin : Gᶜ.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  constructor
  · intro hch
    by_contra hdiam
    obtain ⟨u, v, huv⟩ := Gᶜ.exists_dist_eq_diam
    obtain ⟨w4, hw4⟩ := exists_level hT.connected u v (Gᶜ.dist u v - 4) (by omega)
    obtain ⟨w3, a34, hw3⟩ := exists_parent hT.connected u w4 3 (by omega)
    obtain ⟨w2, a23, hw2⟩ := exists_parent hT.connected u w3 2 (by omega)
    obtain ⟨w1, a12, hw1⟩ := exists_parent hT.connected u w2 1 (by omega)
    have a01 : Gᶜ.Adj u w1 := dist_eq_one_iff_adj.mp hw1
    have hw4' : Gᶜ.dist u w4 = 4 := by omega
    have n03 : ¬ Gᶜ.Adj u w3 := fun h => by
      have := dist_eq_one_iff_adj.mpr h; omega
    have n04 : ¬ Gᶜ.Adj u w4 := fun h => by
      have := dist_eq_one_iff_adj.mpr h; omega
    have n13 : ¬ Gᶜ.Adj w1 w3 := fun h => by
      have := adj_step hT u h; omega
    have n14 : ¬ Gᶜ.Adj w1 w4 := fun h => by
      have := adj_step hT u h; omega
    have e03 : u ≠ w3 := by rintro rfl; simp at hw3
    have e04 : u ≠ w4 := by rintro rfl; simp at hw4'
    have e13 : w1 ≠ w3 := by rintro rfl; omega
    have e14 : w1 ≠ w4 := by rintro rfl; omega
    -- cycle u - w3 - w1 - w4 - u in G
    obtain ⟨φ⟩ := c4_embed G (a := u) (b := w3) (c := w1) (d := w4)
      (adj_of_not_compl e03 n03) (adj_of_not_compl e13.symm (fun h => n13 h.symm))
      (adj_of_not_compl e14 n14) (adj_of_not_compl e04.symm (fun h => n04 h.symm))
      (not_adj_of_compl a01) (not_adj_of_compl a34) a01.ne a34.ne
    exact hch 0 ⟨φ⟩
  · intro hdiam k
    rintro ⟨φ⟩
    have hd : ∀ x y, Gᶜ.dist x y ≤ 3 := fun x y => le_trans (dist_le_diam hfin) hdiam
    have key : ∀ i j : Fin (k + 4), i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + (k + 4) →
        Gᶜ.Adj (φ i) (φ j) := by
      intro i j h1 h2
      have hne : i ≠ j := by
        rintro rfl; omega
      refine compl_of_not_adj (fun h => hne (φ.injective h)) ?_
      rw [φ.map_rel_iff]
      exact cyc_not_adj _ i j h1 h2
    have keyG : ∀ i j : Fin (k + 4), (cycleGraph (k + 4)).Adj i j → ¬ Gᶜ.Adj (φ i) (φ j) := by
      intro i j h h'
      exact not_adj_of_compl h' (φ.map_rel_iff.mpr h)
    cases k with
    | zero =>
      have a02 := key 0 2 (by decide) (by decide)
      have a13 := key 1 3 (by decide) (by decide)
      have n01 := keyG 0 1 (by decide)
      have n03 := keyG 0 3 (by decide)
      have n21 := keyG 2 1 (by decide)
      have n23 := keyG 2 3 (by decide)
      exact two_k2 hT hd a02 a13 n01 n03 n21 n23
        (fun h => by have := φ.injective h; revert this; decide)
        (fun h => by have := φ.injective h; revert this; decide)
    | succ k =>
      obtain ⟨c, hc⟩ := two_col hT
      have b02 := hc _ _ (key ⟨0, by omega⟩ ⟨2, by omega⟩ (by show 0 + 2 ≤ 2; omega)
        (by show 2 + 2 ≤ 0 + (k + 1 + 4); omega))
      have b24 := hc _ _ (key ⟨2, by omega⟩ ⟨4, by omega⟩ (by show 2 + 2 ≤ 4; omega)
        (by show 4 + 2 ≤ 2 + (k + 1 + 4); omega))
      have b14 := hc _ _ (key ⟨1, by omega⟩ ⟨4, by omega⟩ (by show 1 + 2 ≤ 4; omega)
        (by show 4 + 2 ≤ 1 + (k + 1 + 4); omega))
      have b13 := hc _ _ (key ⟨1, by omega⟩ ⟨3, by omega⟩ (by show 1 + 2 ≤ 3; omega)
        (by show 3 + 2 ≤ 1 + (k + 1 + 4); omega))
      have b03 := hc _ _ (key ⟨0, by omega⟩ ⟨3, by omega⟩ (by show 0 + 2 ≤ 3; omega)
        (by show 3 + 2 ≤ 0 + (k + 1 + 4); omega))
      revert b02 b24 b14 b13 b03
      generalize c (φ ⟨0, by omega⟩) = x0
      generalize c (φ ⟨1, by omega⟩) = x1
      generalize c (φ ⟨2, by omega⟩) = x2
      generalize c (φ ⟨3, by omega⟩) = x3
      generalize c (φ ⟨4, by omega⟩) = x4
      cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp

theorem star_iff (G : SimpleGraph V) (hT : Gᶜ.IsTree) (hV : ∃ a b : V, a ≠ b) :
    (¬ G.Connected ↔ ∃ v, (∀ w, ¬ G.Adj v w) ∧
        ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w) := by
  constructor
  · intro hnc
    have : Nonempty V := hT.connected.nonempty
    have hpre : ¬ G.Preconnected := fun h => hnc ⟨h⟩
    simp only [Preconnected, not_forall] at hpre
    obtain ⟨u, w, huw⟩ := hpre
    -- cross pairs are adjacent in the complement
    have cross : ∀ x y, G.Reachable u x → ¬ G.Reachable u y → Gᶜ.Adj x y := by
      intro x y hx hy
      refine compl_of_not_adj ?_ ?_
      · rintro rfl; exact hy hx
      · intro h; exact hy (hx.trans h.reachable)
    by_cases hS : ∀ x, G.Reachable u x → x = u
    · refine ⟨u, fun w' h => ?_, fun a b ha hb hab => ?_⟩
      · exact h.ne (hS w' h.reachable).symm
      · have ha' : ¬ G.Reachable u a := fun h => ha (hS a h)
        have hb' : ¬ G.Reachable u b := fun h => hb (hS b h)
        by_contra hG
        exact no_triangle hT (cross u a (Reachable.refl u) ha') (compl_of_not_adj hab hG)
          (cross u b (Reachable.refl u) hb')
    · push Not at hS
      obtain ⟨x, hx, hxu⟩ := hS
      have hC : ∀ y, ¬ G.Reachable u y → y = w := by
        intro y hy
        by_contra hyw
        have := no_c4 hT (cross u y (Reachable.refl u) hy) (cross x y hx hy).symm
          (cross x w hx huw) (cross u w (Reachable.refl u) huw).symm (Ne.symm hxu)
        exact hyw this
      refine ⟨w, fun w' h => ?_, fun a b ha hb hab => ?_⟩
      · by_cases hw' : G.Reachable u w'
        · exact huw (hw'.trans h.symm.reachable)
        · exact h.ne (hC w' hw').symm
      · have ha' : G.Reachable u a := by
          by_contra h; exact ha (hC a h)
        have hb' : G.Reachable u b := by
          by_contra h; exact hb (hC b h)
        by_contra hG
        exact no_triangle hT (cross a w ha' huw) (cross b w hb' huw).symm
          (compl_of_not_adj hab hG)
  · rintro ⟨v, hv, _⟩ hc
    obtain ⟨a, b, hab⟩ := hV
    have : ∃ w, w ≠ v := by
      by_cases h : a = v
      · exact ⟨b, fun hb => hab (h.trans hb.symm)⟩
      · exact ⟨a, h⟩
    obtain ⟨w, hw⟩ := this
    obtain ⟨p⟩ := hc.preconnected v w
    cases p with
    | nil => exact hw rfl
    | cons h _ => exact hv _ h


theorem deg_three [Finite V] {T : SimpleGraph V} {v a b c : V} (ha : T.Adj v a) (hb : T.Adj v b)
    (hc : T.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 < Nat.card (T.neighborSet v) := by
  rw [Nat.card_coe_set_eq, Set.two_lt_ncard_iff (Set.toFinite _)]
  exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩

theorem deg_two [Finite V] {T : SimpleGraph V} {v a b : V} (ha : T.Adj v a) (hb : T.Adj v b)
    (hab : a ≠ b) : Nat.card (T.neighborSet v) ≠ 1 := by
  have : 1 < Nat.card (T.neighborSet v) := by
    rw [Nat.card_coe_set_eq, Set.one_lt_ncard_iff (Set.toFinite _)]
    exact ⟨a, b, ha, hb, hab⟩
  omega

theorem exists_other {T : SimpleGraph V} {v a : V} (h : Nat.card (T.neighborSet v) ≠ 1)
    (ha : T.Adj v a) : ∃ b, T.Adj v b ∧ b ≠ a := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one]
  refine ⟨a, Set.ext fun x => ?_⟩
  simp only [mem_neighborSet, Set.mem_singleton_iff]
  exact ⟨fun hx => hcon x hx, fun hx => hx ▸ ha⟩

theorem exists_three [Finite V] {T : SimpleGraph V} {v : V} (h : 2 < Nat.card (T.neighborSet v)) :
    ∃ a b c, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [Nat.card_coe_set_eq, Set.two_lt_ncard_iff (Set.toFinite _)] at h
  exact h

theorem deg_of_path {T : SimpleGraph V} (h : PathShape T) (v : V) :
    Nat.card (T.neighborSet v) ≤ 2 := by
  obtain ⟨m, ⟨e⟩⟩ := h
  have hinj : Function.Injective
      (fun w : T.neighborSet v => decide ((e.symm w.1).val < (e.symm v).val)) := by
    intro w1 w2 h
    have h1 : (pathGraph m).Adj (e.symm v) (e.symm w1.1) := e.symm.map_rel_iff.mpr w1.2
    have h2 : (pathGraph m).Adj (e.symm v) (e.symm w2.1) := e.symm.map_rel_iff.mpr w2.2
    rw [pathGraph_adj] at h1 h2
    simp only [decide_eq_decide] at h
    apply Subtype.ext
    apply e.symm.injective
    apply Fin.ext
    omega
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

theorem path_of_deg [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hdeg : ∀ v, Nat.card (T.neighborSet v) ≤ 2) : PathShape T := by
  classical
  have hne : Nonempty V := hT.connected.nonempty
  have r0 : V := hne.some
  obtain ⟨r, hr⟩ := Finite.exists_max (fun v => T.dist r0 v)
  have hleaf : ∀ x y, T.Adj r x → T.Adj r y → x = y := by
    intro x y hx hy
    have h1 := adj_step hT r0 hx
    have h2 := adj_step hT r0 hy
    have h3 := hr x
    have h4 := hr y
    exact parent_unique hT r0 hx hy (by omega) (by omega)
  have hinj : ∀ L, ∀ u v, T.dist r u = L → T.dist r v = L → u = v := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro u v hu hv
      rcases L with _ | _ | L
      · rw [hT.connected.dist_eq_zero_iff] at hu hv
        rw [← hu, ← hv]
      · exact hleaf u v (dist_eq_one_iff_adj.mp hu) (dist_eq_one_iff_adj.mp hv)
      · obtain ⟨u', huu, hu'⟩ := exists_parent hT.connected r u (L + 1) hu
        obtain ⟨v', hvv, hv'⟩ := exists_parent hT.connected r v (L + 1) hv
        have hw : u' = v' := ih (L + 1) (by omega) u' v' hu' hv'
        subst hw
        obtain ⟨w, hww, hw'⟩ := exists_parent hT.connected r u' L hu'
        by_contra huv
        have := deg_three hww.symm huu hvv (by rintro rfl; omega) (by rintro rfl; omega) huv
        have := hdeg u'
        omega
  have hadj : ∀ u v, T.Adj u v ↔ T.dist r u + 1 = T.dist r v ∨ T.dist r v + 1 = T.dist r u := by
    intro u v
    constructor
    · intro h
      have := adj_step hT r h
      omega
    · rintro (h | h)
      · obtain ⟨x, hx, hx'⟩ := exists_parent hT.connected r v (T.dist r u) h.symm
        rw [← hinj _ x u hx' rfl]
        exact hx
      · obtain ⟨x, hx, hx'⟩ := exists_parent hT.connected r u (T.dist r v) h.symm
        rw [← hinj _ x v hx' rfl]
        exact hx.symm
  have hfin := Fintype.ofFinite V
  have hlt : ∀ v, T.dist r v < Fintype.card V := by
    intro v
    obtain ⟨p, hp, hp'⟩ := hT.connected.exists_path_of_dist r v
    rw [← hp']
    exact hp.length_lt
  let f : V → Fin (Fintype.card V) := fun v => ⟨T.dist r v, hlt v⟩
  have hf : Function.Injective f := by
    intro u v h
    have : T.dist r u = T.dist r v := congrArg Fin.val h
    exact hinj _ u v this rfl
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩
  let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective f hbij
  refine ⟨Fintype.card V, ⟨⟨e.symm, ?_⟩⟩⟩
  intro a b
  have ha : a.val = T.dist r (e.symm a) := by
    conv_lhs => rw [← e.apply_symm_apply a]
    rfl
  have hb : b.val = T.dist r (e.symm b) := by
    conv_lhs => rw [← e.apply_symm_apply b]
    rfl
  rw [pathGraph_adj, hadj, ha, hb]

theorem partd [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    PathShape Gᶜ ↔ ∀ v, codegree G v ≤ 2 :=
  ⟨fun h v => deg_of_path h v, fun h => path_of_deg hT h⟩


def HasSpider (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ f : Option (Fin 3 × Fin k) → V, Function.Injective f ∧
    ∀ x y, T.Adj (f x) (f y) ↔ (spider k).Adj x y

theorem spider_embed {T : SimpleGraph V} (hT : T.IsTree) (k : ℕ) (c : V) (g : Fin 3 → ℕ → V)
    (S1 : ∀ i, T.Adj c (g i 0))
    (S2 : ∀ i j, j + 1 < k → T.Adj (g i j) (g i (j + 1)))
    (S3 : ∀ i i', g i 0 = g i' 0 → i = i')
    (S4 : ∀ i, 1 < k → g i 1 ≠ c)
    (S5 : ∀ i j, j + 2 < k → g i (j + 2) ≠ g i j) :
    HasSpider k T := by
  have lev : ∀ i j, j < k → T.dist c (g i j) = j + 1 := by
    intro i j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases j with _ | _ | j
      · exact dist_eq_one_iff_adj.mpr (S1 i)
      · have h0 : T.dist c (g i 0) = 1 := ih 0 (by omega) (by omega)
        have a01 : T.Adj (g i 0) (g i 1) := S2 i 0 hj
        have h1 := adj_step hT c a01
        have h2 : T.dist c (g i 1) ≠ 0 := by
          rw [Ne, hT.connected.dist_eq_zero_iff]
          exact fun h => S4 i hj h.symm
        show T.dist c (g i 1) = 2
        omega
      · have h0 : T.dist c (g i j) = j + 1 := ih j (by omega) (by omega)
        have h1 : T.dist c (g i (j + 1)) = j + 2 := ih (j + 1) (by omega) (by omega)
        have a12 : T.Adj (g i (j + 1)) (g i (j + 2)) := S2 i (j + 1) hj
        have a01 : T.Adj (g i j) (g i (j + 1)) := S2 i j (by omega)
        have h2 := adj_step hT c a12
        show T.dist c (g i (j + 2)) = j + 3
        by_contra hne
        exact S5 i j hj (parent_unique hT c a12 a01.symm (by omega) (by omega))
  have inj : ∀ j, j < k → ∀ i i', g i j = g i' j → i = i' := by
    intro j
    induction j with
    | zero => intro _ i i' h; exact S3 i i' h
    | succ j ih =>
      intro hj i i' h
      apply ih (by omega)
      have a1 : T.Adj (g i (j + 1)) (g i j) := (S2 i j hj).symm
      have a2 : T.Adj (g i (j + 1)) (g i' j) := h ▸ (S2 i' j hj).symm
      have l1 := lev i j (by omega)
      have l2 := lev i' j (by omega)
      have l3 := lev i (j + 1) hj
      exact parent_unique hT c a1 a2 (by omega) (by omega)
  have key : ∀ i i' j j', j < k → j' < k → T.Adj (g i j) (g i' j') → j + 1 = j' → i = i' := by
    intro i i' j j' hj hj' hadj hjj
    subst hjj
    apply inj j hj
    have a2 : T.Adj (g i' (j + 1)) (g i' j) := (S2 i' j hj').symm
    have l1 := lev i j hj
    have l2 := lev i' j hj
    have l3 := lev i' (j + 1) hj'
    exact parent_unique hT c hadj.symm a2 (by omega) (by omega)
  have key2 : ∀ i i' j j', j < k → j' < k → T.Adj (g i j) (g i' j') →
      i = i' ∧ (j + 1 = j' ∨ j' + 1 = j) := by
    intro i i' j j' hj hj' hadj
    have l1 := lev i j hj
    have l2 := lev i' j' hj'
    have h := adj_step hT c hadj
    by_cases hjj : j + 1 = j'
    · exact ⟨key i i' j j' hj hj' hadj hjj, Or.inl hjj⟩
    · have hjj' : j' + 1 = j := by omega
      exact ⟨(key i' i j' j hj' hj hadj.symm hjj').symm, Or.inr hjj'⟩
  have key3 : ∀ i j, j < k → (T.Adj c (g i j) ↔ j = 0) := by
    intro i j hj
    constructor
    · intro h
      have := dist_eq_one_iff_adj.mpr h
      have := lev i j hj
      omega
    · rintro rfl
      exact S1 i
  refine ⟨fun x => x.elim c (fun p => g p.1 p.2.val), ?_, ?_⟩
  · intro x y hxy
    rcases x with _ | ⟨i, j⟩ <;> rcases y with _ | ⟨i', j'⟩
    · rfl
    · exfalso
      have h : c = g i' j'.val := hxy
      have := lev i' j'.val j'.isLt
      rw [← h] at this
      simp at this
    · exfalso
      have h : g i j.val = c := hxy
      have := lev i j.val j.isLt
      rw [h] at this
      simp at this
    · have h : g i j.val = g i' j'.val := hxy
      have l1 := lev i j.val j.isLt
      have l2 := lev i' j'.val j'.isLt
      rw [h] at l1
      have hj : j = j' := Fin.ext (by omega)
      subst hj
      have hi := inj j.val j.isLt i i' h
      subst hi
      rfl
  · intro x y
    rcases x with _ | ⟨i, j⟩ <;> rcases y with _ | ⟨i', j'⟩
    · show T.Adj c c ↔ False
      simp
    · show T.Adj c (g i' j'.val) ↔ j'.val = 0
      exact key3 i' j'.val j'.isLt
    · show T.Adj (g i j.val) c ↔ j.val = 0
      rw [adj_comm]
      exact key3 i j.val j.isLt
    · show T.Adj (g i j.val) (g i' j'.val) ↔ i = i' ∧ (j.val + 1 = j'.val ∨ j'.val + 1 = j.val)
      constructor
      · exact key2 i i' j.val j'.val j.isLt j'.isLt
      · rintro ⟨rfl, h | h⟩
        · rw [← h]
          exact S2 i j.val (by have := j'.isLt; omega)
        · rw [← h]
          exact (S2 i j'.val (by have := j.isLt; omega)).symm

theorem spider_iff (k : ℕ) (G : SimpleGraph V) :
    Nonempty ((spider k)ᶜ ↪g G) ↔ HasSpider k Gᶜ := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ, φ.injective, fun x y => ?_⟩
    rw [compl_adj, φ.map_rel_iff, compl_adj]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 ⟨fun h => h1 (congrArg φ h), h3⟩
    · intro h
      exact ⟨fun h' => h.ne (φ.injective h'), fun h' => h'.2 h⟩
  · rintro ⟨f, hf, hadj⟩
    refine ⟨⟨⟨f, hf⟩, ?_⟩⟩
    intro x y
    show G.Adj (f x) (f y) ↔ (spider k)ᶜ.Adj x y
    rw [compl_adj, ← hadj, compl_adj]
    constructor
    · intro h
      exact ⟨fun h' => h.ne (congrArg f h'), fun h' => h'.2 h⟩
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 ⟨fun h => h1 (hf h), h3⟩

theorem dco_adj (G : SimpleGraph V) (a b : {v : V // codegree G v ≠ 1}) :
    (deleteCodegreeOne G)ᶜ.Adj a b ↔ Gᶜ.Adj a.1 b.1 := by
  simp [deleteCodegreeOne, Subtype.ext_iff]

theorem pathShape_of_isEmpty {W : Type*} [IsEmpty W] (H : SimpleGraph W) : PathShape H :=
  ⟨0, ⟨⟨Equiv.equivOfIsEmpty (Fin 0) W, fun {a} => a.elim0⟩⟩⟩

theorem prune_tree [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree)
    [hne : Nonempty {v : V // codegree G v ≠ 1}] : (deleteCodegreeOne G)ᶜ.IsTree := by
  obtain ⟨r'⟩ := id hne
  have hreach : ∀ L, ∀ v' : {v : V // codegree G v ≠ 1}, Gᶜ.dist r'.1 v'.1 = L →
      (deleteCodegreeOne G)ᶜ.Reachable r' v' := by
    intro L
    induction L with
    | zero =>
      intro v' hv
      rw [hT.connected.dist_eq_zero_iff] at hv
      rw [Subtype.ext hv]
    | succ L ih =>
      intro v' hv
      obtain ⟨u, huv, hu⟩ := exists_parent hT.connected r'.1 v'.1 L hv
      have hu' : codegree G u ≠ 1 := by
        rcases L with _ | L
        · rw [hT.connected.dist_eq_zero_iff] at hu
          rw [← hu]
          exact r'.2
        · obtain ⟨w, hwu, hw⟩ := exists_parent hT.connected r'.1 u L hu
          exact deg_two hwu.symm huv (by rintro rfl; omega)
      exact (ih ⟨u, hu'⟩ hu).trans ((dco_adj G ⟨u, hu'⟩ v').mpr huv).reachable
  refine ⟨⟨fun a b => ?_⟩, ?_⟩
  · exact (hreach _ a rfl).symm.trans (hreach _ b rfl)
  · have h : (deleteCodegreeOne G)ᶜ = Gᶜ.induce {v | codegree G v ≠ 1} := by
      ext a b
      rw [dco_adj]
      rfl
    rw [h]
    exact hT.isAcyclic.induce _

theorem exists_three_fn [Finite V] {T : SimpleGraph V} {v : V}
    (h : 2 < Nat.card (T.neighborSet v)) :
    ∃ a : Fin 3 → V, Function.Injective a ∧ ∀ i, T.Adj v (a i) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_three h
  refine ⟨![a, b, c], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simpa

theorem cat_iff [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ HasSpider 2 Gᶜ := by
  constructor
  · rintro hP ⟨f, hf, hadj⟩
    have hca : ∀ i, Gᶜ.Adj (f none) (f (some (i, 0))) := fun i =>
      (hadj _ _).mpr (by show ((0 : Fin 2) : ℕ) = 0; rfl)
    have hab : ∀ i, Gᶜ.Adj (f (some (i, 0))) (f (some (i, 1))) := fun i =>
      (hadj _ _).mpr ⟨rfl, Or.inl rfl⟩
    have hc : codegree G (f none) ≠ 1 :=
      deg_two (hca 0) (hca 1) (hf.ne (by simp))
    have ha : ∀ i, codegree G (f (some (i, 0))) ≠ 1 := fun i =>
      deg_two (hca i).symm (hab i) (hf.ne (by simp))
    have hadj' : ∀ i, (deleteCodegreeOne G)ᶜ.Adj ⟨f none, hc⟩ ⟨f (some (i, 0)), ha i⟩ := fun i =>
      (dco_adj G _ _).mpr (hca i)
    have hne : ∀ i j : Fin 3, i ≠ j →
        (⟨f (some (i, 0)), ha i⟩ : {v : V // codegree G v ≠ 1}) ≠ ⟨f (some (j, 0)), ha j⟩ := by
      intro i j hij h
      have := hf (congrArg Subtype.val h)
      simp at this
      exact hij this
    have h3 := deg_three (hadj' 0) (hadj' 1) (hadj' 2) (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 1 2 (by decide))
    have := deg_of_path hP ⟨f none, hc⟩
    omega
  · intro hns
    by_cases hne : Nonempty {v : V // codegree G v ≠ 1}
    · refine path_of_deg (prune_tree G hT) fun c' => ?_
      by_contra hgt
      obtain ⟨a, ha, hadj⟩ := exists_three_fn (not_le.mp hgt)
      have hadj' : ∀ i, Gᶜ.Adj c'.1 (a i).1 := fun i => (dco_adj G _ _).mp (hadj i)
      choose b hb using fun i => exists_other (a i).2 (hadj' i).symm
      apply hns
      refine spider_embed hT 2 c'.1 (fun i j => if j = 0 then (a i).1 else b i) ?_ ?_ ?_ ?_ ?_
      · intro i
        simpa using hadj' i
      · intro i j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using (hb i).1
      · intro i i' h
        simp only [if_true] at h
        exact ha (Subtype.ext h)
      · intro i _
        simpa using (hb i).2
      · intro i j hj
        omega
    · rw [not_nonempty_iff] at hne
      exact pathShape_of_isEmpty _

def lift23 : Option (Fin 3 × Fin 2) → Option (Fin 3 × Fin 3)
  | none => none
  | some (i, j) => some (i, j.castSucc)

theorem lift23_inj : Function.Injective lift23 := by
  intro x y h
  rcases x with _ | ⟨i, j⟩ <;> rcases y with _ | ⟨i', j'⟩ <;> simp_all [lift23]

theorem lift23_adj (x y : Option (Fin 3 × Fin 2)) :
    (spider 3).Adj (lift23 x) (lift23 y) ↔ (spider 2).Adj x y := by
  rcases x with _ | ⟨i, j⟩ <;> rcases y with _ | ⟨i', j'⟩ <;> rfl

theorem lift23_two (x : Option (Fin 3 × Fin 2)) :
    ∃ y1 y2, y1 ≠ y2 ∧ (spider 3).Adj (lift23 x) y1 ∧ (spider 3).Adj (lift23 x) y2 := by
  rcases x with _ | ⟨i, j⟩
  · exact ⟨some (0, 0), some (1, 0), by simp, rfl, rfl⟩
  · fin_cases j
    · exact ⟨none, some (i, 1), by simp, rfl, ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨some (i, 0), some (i, 2), by simp, ⟨rfl, Or.inr rfl⟩, ⟨rfl, Or.inl rfl⟩⟩

theorem ext_iff' [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    HasSpider 2 (deleteCodegreeOne G)ᶜ ↔ HasSpider 3 Gᶜ := by
  constructor
  · rintro ⟨f, hf, hadj⟩
    have hca : ∀ i, Gᶜ.Adj (f none).1 (f (some (i, 0))).1 := fun i =>
      (dco_adj G _ _).mp ((hadj _ _).mpr (by show ((0 : Fin 2) : ℕ) = 0; rfl))
    have hab : ∀ i, Gᶜ.Adj (f (some (i, 0))).1 (f (some (i, 1))).1 := fun i =>
      (dco_adj G _ _).mp ((hadj _ _).mpr ⟨rfl, Or.inl rfl⟩)
    choose d hd using fun i => exists_other (f (some (i, 1))).2 (hab i).symm
    refine spider_embed hT 3 (f none).1
      (fun i j => if j = 0 then (f (some (i, 0))).1 else if j = 1 then (f (some (i, 1))).1
        else d i) ?_ ?_ ?_ ?_ ?_
    · intro i
      simpa using hca i
    · intro i j hj
      have hj0 : j = 0 ∨ j = 1 := by omega
      rcases hj0 with rfl | rfl
      · simpa using hab i
      · simpa using (hd i).1
    · intro i i' h
      simp only [if_true] at h
      have := hf (Subtype.ext h)
      simpa using this
    · intro i _ h
      simp only [one_ne_zero, if_false, if_true] at h
      have := hf (Subtype.ext h)
      simp at this
    · intro i j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using (hd i).2
  · rintro ⟨f, hf, hadj⟩
    have hdeg : ∀ x, codegree G (f (lift23 x)) ≠ 1 := by
      intro x
      obtain ⟨y1, y2, hne, h1, h2⟩ := lift23_two x
      exact deg_two ((hadj _ _).mpr h1) ((hadj _ _).mpr h2) (hf.ne hne)
    refine ⟨fun x => ⟨f (lift23 x), hdeg x⟩, ?_, ?_⟩
    · intro x y h
      exact lift23_inj (hf (congrArg Subtype.val h))
    · intro x y
      rw [dco_adj, hadj, lift23_adj]

theorem lob_iff [Finite V] (G : SimpleGraph V) (hT : Gᶜ.IsTree) :
    PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔ ¬ HasSpider 3 Gᶜ := by
  by_cases hne : Nonempty {v : V // codegree G v ≠ 1}
  · have hT' := prune_tree G hT
    rw [cat_iff (deleteCodegreeOne G) hT', ext_iff' G hT]
  · rw [not_nonempty_iff] at hne
    constructor
    · intro _ hs
      obtain ⟨f, _⟩ := (ext_iff' G hT).mpr hs
      exact hne.false (f none)
    · intro _
      exact pathShape_of_isEmpty _


theorem part2 (n : ℕ) (G : SimpleGraph (Fin n)) (hT : Gᶜ.IsTree) :
    (∃ c : Fin n → Bool, ∀ u v, u ≠ v → c u = c v → G.Adj u v) ∧
      (Chordal G ↔ Gᶜ.diam ≤ 3) ∧
      (2 ≤ n → (¬ G.Connected ↔ ∃ v, (∀ w, ¬ G.Adj v w) ∧
        ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w)) ∧
      (PathShape Gᶜ ↔ ∀ v, codegree G v ≤ 2) ∧
      (PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ Nonempty ((spider 2)ᶜ ↪g G)) ∧
      (PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔
        ¬ Nonempty ((spider 3)ᶜ ↪g G)) := by
  refine ⟨?_, chordal_iff G hT, ?_, partd G hT, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := two_col hT
    refine ⟨c, fun u v huv hcc => ?_⟩
    by_contra hG
    exact hc u v (compl_of_not_adj huv hG) hcc
  · intro hn
    exact star_iff G hT ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  · rw [spider_iff]
    exact cat_iff G hT
  · rw [spider_iff]
    exact lob_iff G hT

end OMA.H415193

theorem OMA.solution : type_of% @OMA.S_mo_415193.main := by
  exact ⟨OMA.H415193.part1, OMA.H415193.part2⟩
