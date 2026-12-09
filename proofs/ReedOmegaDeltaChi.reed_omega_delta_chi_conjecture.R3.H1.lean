import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R3

/-!
# Proof of ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R3.H1

Proves the near-Brooks case `Δ ≤ ω + 2` of Reed's conjecture for finite graphs:
* When `Δ ≤ ω`, standard greedy coloring gives `χ ≤ Δ + 1`, hence `2 χ ≤ ω + Δ + 2`.
* When `ω < Δ ≤ ω + 2`, we have `Δ ≥ 3` and `G.CliqueFree (Δ + 1)`, so Brooks' theorem
  (proved here via Lovasz's 1975 good-cherry and 2-connected reduction) gives `χ ≤ Δ`,
  hence `2 χ ≤ 2 Δ ≤ ω + Δ + 2`.
-/

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R3.H1
-- Credit: @aukaukauk

namespace OMA.P_ReedOmegaDeltaChi_R3_H1

open SimpleGraph
open scoped Classical

/- Instance-free degree helper using Nat.card to avoid Decidable/Fintype instance diamonds. -/

private noncomputable def deg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)

private lemma deg_eq_degree {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : deg G v = G.degree v := by
  rw [deg, Nat.card_eq_fintype_card, SimpleGraph.degree, SimpleGraph.neighborFinset,
    Set.toFinset_card]

private lemma deg_eq_card_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    deg G v = (G.neighborFinset v).card := by
  rw [deg_eq_degree, SimpleGraph.degree]

/- Elementary walk helpers -/

private lemma mem_support_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {z : V} (hz : z ∈ (p.append q).support) :
    z ∈ p.support ∨ z ∈ q.support := by
  induction p with
  | nil => exact Or.inr hz
  | cons _ _ ih =>
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at hz ⊢
    rcases hz with rfl | h
    · exact Or.inl (Or.inl rfl)
    · rcases ih q h with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

private lemma walk_exit {V : Type*} {G : SimpleGraph V} {u v : V}
    (S : Set V) (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x y : V, x ∈ S ∧ y ∉ S ∧ G.Adj x y ∧
      ∃ q : G.Walk u x, ∀ z ∈ q.support, z ∈ S := by
  induction p with
  | nil => exact absurd hu hv
  | @cons u w v hadj p' ih =>
    by_cases hw : w ∈ S
    · obtain ⟨x, y, hx, hy, hxy, q, hq⟩ := ih hw hv
      refine ⟨x, y, hx, hy, hxy, Walk.cons hadj q, ?_⟩
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hu
      · exact hq z hz
    · exact ⟨u, w, hu, hw, hadj, Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ hu⟩

private lemma walk_split {V : Type*} {G : SimpleGraph V} {u v c : V}
    (p : G.Walk u v) (hc : c ∈ p.support) :
    Nonempty (G.Walk u c) ∧ Nonempty (G.Walk c v) := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hc
    subst hc
    exact ⟨⟨Walk.nil⟩, ⟨Walk.nil⟩⟩
  | @cons u w v hadj p' ih =>
    simp only [Walk.support_cons, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact ⟨⟨Walk.nil⟩, ⟨Walk.cons hadj p'⟩⟩
    · obtain ⟨⟨p1⟩, ⟨p2⟩⟩ := ih hc'
      exact ⟨⟨Walk.cons hadj p1⟩, ⟨p2⟩⟩

private def walkToInduce {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ S),
      (G.induce S).Walk ⟨u, hp u (Walk.start_mem_support p)⟩
        ⟨v, hp v (Walk.end_mem_support p)⟩
  | _, _, Walk.nil, _ => Walk.nil
  | u, _, @Walk.cons _ _ _ w _ hadj p', hp =>
    have hp' : ∀ z ∈ p'.support, z ∈ S := fun z hz =>
      hp z (by simp only [Walk.support_cons, List.mem_cons]; exact Or.inr hz)
    have hadjS : (G.induce S).Adj ⟨u, hp u (by simp)⟩ ⟨w, hp' w (Walk.start_mem_support p')⟩ := hadj
    Walk.cons hadjS (walkToInduce S p' hp')

private def walkFromInduce {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : S}, (G.induce S).Walk u v → G.Walk u.1 v.1
  | _, _, Walk.nil => Walk.nil
  | _, _, Walk.cons hadj p' => Walk.cons (show G.Adj _ _ from hadj) (walkFromInduce p')

private lemma walkFromInduce_mem {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} (p : (G.induce S).Walk u v) :
    ∀ z ∈ (walkFromInduce p).support, z ∈ S := by
  induction p with
  | @nil a =>
    intro z hz
    simp only [walkFromInduce, Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ a.2
  | @cons a b c hadj p' ih =>
    intro z hz
    change z ∈ a.1 :: (walkFromInduce p').support at hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact a.2
    · exact ih z hz'

/-- If C has a unique boundary vertex z0 (every edge leaving C goes to z0),
then any walk between two vertices outside C can be rerouted to avoid C. -/
private lemma walk_avoid_comp {V : Type*} {G : SimpleGraph V}
    (C : Set V) (z0 : V)
    (hbd : ∀ u ∈ C, ∀ v, v ∉ C → G.Adj u v → v = z0)
    {u v : V} (hu : u ∉ C) (hv : v ∉ C) (p : G.Walk u v) :
    ∃ q : G.Walk u v, ∀ w ∈ q.support, w ∉ C := by
  by_cases hall : ∀ w ∈ p.support, w ∉ C
  · exact ⟨p, hall⟩
  · push Not at hall
    obtain ⟨c, hc_mem, hcC⟩ := hall
    obtain ⟨⟨p1⟩, ⟨p2⟩⟩ := walk_split p hc_mem
    obtain ⟨x1, y1, hx1, hy1, hadj1, q1, hq1⟩ := walk_exit (Cᶜ) p1 hu (by simpa using hcC)
    have hx1_eq : x1 = z0 := hbd y1 (by simpa using hy1) x1 hx1 hadj1.symm
    obtain ⟨x2, y2, hx2, hy2, hadj2, q2, hq2⟩ := walk_exit (Cᶜ) p2.reverse hv (by simpa using hcC)
    have hx2_eq : x2 = z0 := hbd y2 (by simpa using hy2) x2 hx2 hadj2.symm
    subst hx1_eq
    cases hx2_eq
    refine ⟨q1.append q2.reverse, ?_⟩
    intro w hw
    rcases mem_support_append q1 q2.reverse hw with h1 | h2
    · exact hq1 w h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact hq2 w h2

/-- Degree in an induced subgraph is at most degree in the ambient graph. -/
private lemma deg_induce_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (v : S) :
    deg (G.induce S) v ≤ deg G v.1 := by
  rw [deg_eq_card_neighborFinset, deg_eq_card_neighborFinset]
  have hsub : ((G.induce S).neighborFinset v).image Subtype.val ⊆ G.neighborFinset v.1 := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [(G.induce S).mem_neighborFinset] at hu
    exact (G.mem_neighborFinset v.1 u.1).mpr hu
  calc ((G.induce S).neighborFinset v).card
      = (((G.induce S).neighborFinset v).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset v.1).card := Finset.card_le_card hsub

/-- Removing a neighbor decreases degree by 1. -/
private lemma deg_induce_erase_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    deg (G.induce {w : V | w ≠ u}) ⟨v, G.ne_of_adj huv.symm⟩ + 1 = deg G v := by
  let N1 := (G.induce {w : V | w ≠ u}).neighborFinset ⟨v, G.ne_of_adj huv.symm⟩
  let N2 := G.neighborFinset v
  have h1 : deg (G.induce {w : V | w ≠ u}) ⟨v, G.ne_of_adj huv.symm⟩ = N1.card :=
    deg_eq_degree _ _
  have h2 : deg G v = N2.card := deg_eq_degree _ _
  have heq : N1.image Subtype.val = N2.erase u := by
    ext w
    simp only [N1, N2, Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hadj, rfl⟩
      exact ⟨ha, hadj⟩
    · rintro ⟨hwu, hadj⟩
      exact ⟨w, hwu, hadj, rfl⟩
  have hu_mem : u ∈ N2 := (G.mem_neighborFinset v u).mpr huv.symm
  have hcard := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_erase_of_mem hu_mem] at hcard
  have hpos : 0 < N2.card := Finset.card_pos.mpr ⟨u, hu_mem⟩
  omega

/-- Removing two distinct neighbors decreases degree by 2. -/
private lemma deg_induce_erase_two_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a b v : V}
    (hab : a ≠ b) (hav : G.Adj v a) (hbv : G.Adj v b) :
    deg (G.induce {w : V | w ≠ a ∧ w ≠ b}) ⟨v, ⟨G.ne_of_adj hav, G.ne_of_adj hbv⟩⟩ + 2 =
      deg G v := by
  let N1 := (G.induce {w : V | w ≠ a ∧ w ≠ b}).neighborFinset
      ⟨v, ⟨G.ne_of_adj hav, G.ne_of_adj hbv⟩⟩
  let N2 := G.neighborFinset v
  have h1 : deg (G.induce {w : V | w ≠ a ∧ w ≠ b}) ⟨v, ⟨G.ne_of_adj hav, G.ne_of_adj hbv⟩⟩ = N1.card :=
    deg_eq_degree _ _
  have h2 : deg G v = N2.card := deg_eq_degree _ _
  have heq : N1.image Subtype.val = (N2.erase a).erase b := by
    ext w
    simp only [N1, N2, Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase, Subtype.exists]
    constructor
    · rintro ⟨z, ⟨hza, hzb⟩, hadj, rfl⟩
      exact ⟨hzb, hza, hadj⟩
    · rintro ⟨hwb, hwa, hadj⟩
      exact ⟨w, ⟨hwa, hwb⟩, hadj, rfl⟩
  have hcard := congrArg Finset.card heq
  have ha_mem : a ∈ N2 := (G.mem_neighborFinset v a).mpr hav
  have hb_mem : b ∈ N2.erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset v b).mpr hbv⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem] at hcard
  have h2le : 2 ≤ N2.card := by
    have hsub : ({a, b} : Finset V) ⊆ N2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha_mem
      · exact (G.mem_neighborFinset v z).mpr hbv
    calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
      _ ≤ N2.card := Finset.card_le_card hsub
  omega

/-- Removing at least one neighbor decreases degree by at least 1. -/
private lemma deg_induce_erase_two_adj_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a b v : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hadj : G.Adj v a ∨ G.Adj v b) :
    deg (G.induce {w : V | w ≠ a ∧ w ≠ b}) ⟨v, ⟨hva, hvb⟩⟩ + 1 ≤ deg G v := by
  let N1 := (G.induce {w : V | w ≠ a ∧ w ≠ b}).neighborFinset ⟨v, ⟨hva, hvb⟩⟩
  let N2 := G.neighborFinset v
  have h1 : deg (G.induce {w : V | w ≠ a ∧ w ≠ b}) ⟨v, ⟨hva, hvb⟩⟩ = N1.card :=
    deg_eq_degree _ _
  have h2 : deg G v = N2.card := deg_eq_degree _ _
  rcases hadj with h | h
  · have hsub : N1.image Subtype.val ⊆ N2.erase a := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [(G.induce {w : V | w ≠ a ∧ w ≠ b}).mem_neighborFinset] at hz
      exact Finset.mem_erase.mpr ⟨z.2.1, (G.mem_neighborFinset v z.1).mpr hz⟩
    have ha_mem : a ∈ N2 := (G.mem_neighborFinset v a).mpr h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem ha_mem] at hle
    have hpos : 0 < N2.card := Finset.card_pos.mpr ⟨a, ha_mem⟩
    omega
  · have hsub : N1.image Subtype.val ⊆ N2.erase b := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [(G.induce {w : V | w ≠ a ∧ w ≠ b}).mem_neighborFinset] at hz
      exact Finset.mem_erase.mpr ⟨z.2.2, (G.mem_neighborFinset v z.1).mpr hz⟩
    have hb_mem : b ∈ N2 := (G.mem_neighborFinset v b).mpr h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem hb_mem] at hle
    have hpos : 0 < N2.card := Finset.card_pos.mpr ⟨b, hb_mem⟩
    omega

/-- CliqueFree is inherited by induced subgraphs. -/
private lemma cliqueFree_induce {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hfree : G.CliqueFree k) (S : Set V) : (G.induce S).CliqueFree k := by
  intro t ht
  have hcl : G.IsNClique k (t.image Subtype.val) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.coe_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ht.1 ha hb (fun h => hxy (congrArg Subtype.val h))
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact ht.2
  exact hfree (t.image Subtype.val) hcl

/- Greedy list coloring on connected graphs -/

private noncomputable def vdist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (r v : V) : ℕ :=
  Nat.find (show ∃ n : ℕ, ∃ p : G.Walk r v, p.length = n by
    obtain ⟨p⟩ := hconn r v
    exact ⟨p.length, p, rfl⟩)

private lemma vdist_le_length {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {r v : V} (p : G.Walk r v) : vdist hconn r v ≤ p.length :=
  Nat.find_min' _ ⟨p, rfl⟩

private lemma exists_walk_vdist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (r v : V) :
    ∃ p : G.Walk r v, p.length = vdist hconn r v :=
  Nat.find_spec (show ∃ n : ℕ, ∃ p : G.Walk r v, p.length = n by
    obtain ⟨p⟩ := hconn r v; exact ⟨p.length, p, rfl⟩)

private lemma vdist_self {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    vdist hconn r r = 0 :=
  Nat.eq_zero_of_le_zero (vdist_le_length hconn Walk.nil)

private lemma vdist_pos_of_ne {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {r v : V} (h : v ≠ r) : 0 < vdist hconn r v := by
  obtain ⟨p, hp⟩ := exists_walk_vdist hconn r v
  cases p with
  | nil => exact absurd rfl h
  | cons _ _ => rw [← hp]; simp

private lemma connected_erase_max_vdist {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (r u : V)
    (hu_ne : u ≠ r) (hmax : ∀ v : V, vdist hconn r v ≤ vdist hconn r u) :
    (G.induce {v : V | v ≠ u}).Connected := by
  have hr : r ∈ {v : V | v ≠ u} := hu_ne.symm
  have hreach_r : ∀ v : {v : V | v ≠ u}, (G.induce {v : V | v ≠ u}).Reachable ⟨r, hr⟩ v := by
    intro ⟨v, hv⟩
    obtain ⟨p, hp⟩ := exists_walk_vdist hconn r v
    have hnotu : ∀ z ∈ p.support, z ≠ u := by
      have hstrict : ∀ {a b : V} (q : G.Walk a b) (z : V), z ∈ q.support →
          z = b ∨ ∃ q1 : G.Walk a z, q1.length < q.length := by
        intro a b q
        induction q with
        | nil =>
          intro z hz
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact Or.inl hz
        | @cons a w b hadj q' ih =>
          intro z hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact Or.inr ⟨Walk.nil, by simp⟩
          · rcases ih z hz' with rfl | ⟨q1, hq1⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨Walk.cons hadj q1, by simp; omega⟩
      intro z hz hzu
      rcases hstrict p z hz with rfl | ⟨q1, hq1⟩
      · exact hv hzu
      · have hle1 : vdist hconn r z ≤ q1.length := vdist_le_length hconn q1
        have hzeq : vdist hconn r z = vdist hconn r u := congrArg (vdist hconn r) hzu
        have hle2 : vdist hconn r v ≤ vdist hconn r u := hmax v
        omega
    exact ⟨walkToInduce {v : V | v ≠ u} p hnotu⟩
  have : Nonempty {v : V | v ≠ u} := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  exact (hreach_r a).symm.trans (hreach_r b)

private lemma list_color_connected {k : ℕ} :
    ∀ (n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
      Nat.card V = n →
      G.Connected →
      ∀ (r : V) (L : V → Finset (Fin k)),
        (∀ v : V, v ≠ r → deg G v ≤ (L v).card) →
        deg G r < (L r).card →
        ∃ c : V → Fin k, (∀ v, c v ∈ L v) ∧ (∀ u v, G.Adj u v → c u ≠ c v) := by
  intro n
  induction n with
  | zero =>
    intro V _ G hcard hconn
    obtain ⟨v⟩ := hconn.nonempty
    rw [Nat.card_eq_fintype_card] at hcard
    have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ n ih =>
    intro V _ G hcard hconn r L hdeg hr
    rw [Nat.card_eq_fintype_card] at hcard
    by_cases h1 : n = 0
    · subst h1
      have hne : (L r).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨col, hcol⟩ := hne
      have huniq : ∀ v : V, v = r := by
        intro v
        by_contra hvr
        have h2 : 2 ≤ Fintype.card V := by
          have := Finset.card_le_univ ({v, r} : Finset V)
          rw [Finset.card_pair hvr] at this
          exact this
        omega
      refine ⟨fun _ => col, fun v => by rw [huniq v]; exact hcol, fun u v hadj => ?_⟩
      exact absurd (by rw [huniq u, huniq v] : u = v) (G.ne_of_adj hadj)
    · have hother : ∃ v : V, v ≠ r := by
        by_contra hall
        push Not at hall
        have : Fintype.card V ≤ 1 := by
          have : (Finset.univ : Finset V) ⊆ {r} := fun v _ => Finset.mem_singleton.mpr (hall v)
          calc Fintype.card V = Finset.univ.card := rfl
            _ ≤ ({r} : Finset V).card := Finset.card_le_card this
            _ = 1 := Finset.card_singleton r
        omega
      obtain ⟨u, _, hmax⟩ := Finset.exists_max_image Finset.univ (vdist hconn r)
        ⟨r, Finset.mem_univ r⟩
      have hu_ne : u ≠ r := by
        obtain ⟨v0, hv0⟩ := hother
        have hpos : 0 < vdist hconn r v0 := vdist_pos_of_ne hconn hv0
        have hle := hmax v0 (Finset.mem_univ v0)
        intro h
        subst h
        rw [vdist_self] at hle
        omega
      have hu_deg_pos : 0 < deg G u := by
        obtain ⟨p⟩ := hconn u r
        cases p with
        | nil => exact absurd rfl hu_ne
        | @cons _ w _ hadj _ =>
          rw [deg_eq_card_neighborFinset]
          exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
      have hLu_ne : (L u).Nonempty := Finset.card_pos.mp (by
        have := hdeg u hu_ne; omega)
      obtain ⟨col, hcol⟩ := hLu_ne
      let S : Set V := {v : V | v ≠ u}
      have hHconn : (G.induce S).Connected := connected_erase_max_vdist hconn r u hu_ne
        (fun v => hmax v (Finset.mem_univ v))
      have hHcard : Nat.card S = n := by
        rw [Nat.card_eq_fintype_card]
        have hsub : Fintype.card S = (Finset.univ.erase u).card := by
          rw [Fintype.card_subtype]
          congr 1; ext v; simp [S]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
        omega
      let L' : S → Finset (Fin k) := fun v => if G.Adj v.1 u then (L v.1).erase col else L v.1
      have hdeg' : ∀ v : S, v ≠ ⟨r, hu_ne.symm⟩ → deg (G.induce S) v ≤ (L' v).card := by
        intro v hv
        have hv_ne : v.1 ≠ r := fun h => hv (Subtype.ext h)
        have hdv := hdeg v.1 hv_ne
        dsimp only [L']
        split_ifs with hadj
        · have hdec := deg_induce_erase_adj G hadj.symm
          have her : (L v.1).card - 1 ≤ ((L v.1).erase col).card := Finset.pred_card_le_card_erase
          have hveq : deg (G.induce S) v = deg (G.induce {w : V | w ≠ u}) ⟨v.1, G.ne_of_adj hadj⟩ := rfl
          omega
        · exact (deg_induce_le G S v).trans hdv
      have hr' : deg (G.induce S) ⟨r, hu_ne.symm⟩ < (L' ⟨r, hu_ne.symm⟩).card := by
        dsimp only [L']
        split_ifs with hadj
        · have hdec := deg_induce_erase_adj G hadj.symm
          have her : (L r).card - 1 ≤ ((L r).erase col).card := Finset.pred_card_le_card_erase
          have hreq : deg (G.induce S) ⟨r, hu_ne.symm⟩ =
              deg (G.induce {w : V | w ≠ u}) ⟨r, G.ne_of_adj hadj⟩ := rfl
          omega
        · exact lt_of_le_of_lt (deg_induce_le G S ⟨r, hu_ne.symm⟩) hr
      obtain ⟨c', hc'_mem, hc'_adj⟩ := ih (G.induce S) hHcard hHconn ⟨r, hu_ne.symm⟩ L' hdeg' hr'
      let c : V → Fin k := fun v => if hv : v = u then col else c' ⟨v, hv⟩
      refine ⟨c, ?_, ?_⟩
      · intro v
        dsimp only [c]
        split_ifs with hv
        · subst hv; exact hcol
        · have hm := hc'_mem ⟨v, hv⟩
          dsimp only [L'] at hm
          split_ifs at hm
          · exact Finset.mem_of_mem_erase hm
          · exact hm
      · intro a b hab
        dsimp only [c]
        by_cases ha : a = u
        · subst ha
          have hb : b ≠ a := G.ne_of_adj hab.symm
          rw [dif_pos rfl, dif_neg hb]
          have hm := hc'_mem ⟨b, hb⟩
          dsimp only [L'] at hm
          rw [if_pos hab.symm] at hm
          exact (Finset.mem_erase.mp hm).1.symm
        · by_cases hb : b = u
          · subst hb
            rw [dif_neg ha, dif_pos rfl]
            have hm := hc'_mem ⟨a, ha⟩
            dsimp only [L'] at hm
            rw [if_pos hab] at hm
            exact (Finset.mem_erase.mp hm).1
          · rw [dif_neg ha, dif_neg hb]
            exact hc'_adj ⟨a, ha⟩ ⟨b, hb⟩ hab

/-- Greedy coloring: every finite graph with degrees ≤ Δ is (Δ + 1)-colorable. -/
private lemma greedy_colorable {Δ : ℕ} :
    ∀ (n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
      Nat.card V = n →
      (∀ v, deg G v ≤ Δ) →
      G.Colorable (Δ + 1) := by
  intro n
  induction n with
  | zero =>
    intro V _ G hcard _
    rw [Nat.card_eq_fintype_card] at hcard
    have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨SimpleGraph.Coloring.mk (fun v => hE.elim v) (fun {v} => hE.elim v)⟩
  | succ n ih =>
    intro V _ G hcard hdeg
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    let S : Set V := {v : V | v ≠ u}
    have hScard : Nat.card S = n := by
      rw [Nat.card_eq_fintype_card]
      have hsub : Fintype.card S = (Finset.univ.erase u).card := by
        rw [Fintype.card_subtype]; congr 1; ext v; simp [S]
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
      omega
    obtain ⟨c'⟩ := ih (G.induce S) hScard (fun v => (deg_induce_le G S v).trans (hdeg v.1))
    let usedC : Finset (Fin (Δ + 1)) :=
      (Finset.univ.filter (fun v : S => G.Adj u v.1)).image c'
    have hused : usedC.card ≤ Δ := by
      calc usedC.card
          ≤ (Finset.univ.filter (fun v : S => G.Adj u v.1)).card := Finset.card_image_le
        _ ≤ (G.neighborFinset u).card := by
            have hsub : (Finset.univ.filter (fun v : S => G.Adj u v.1)).image Subtype.val ⊆
                G.neighborFinset u := by
              intro w hw
              rw [Finset.mem_image] at hw
              obtain ⟨z, hz, rfl⟩ := hw
              rw [Finset.mem_filter] at hz
              exact (G.mem_neighborFinset u z.1).mpr hz.2
            rw [← Finset.card_image_of_injective _ Subtype.val_injective]
            exact Finset.card_le_card hsub
        _ = deg G u := (deg_eq_card_neighborFinset G u).symm
        _ ≤ Δ := hdeg u
    have hfree : (Finset.univ \ usedC).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (Δ + 1))) usedC
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      omega)
    obtain ⟨col, hcol⟩ := hfree
    have hcol_not : col ∉ usedC := (Finset.mem_sdiff.mp hcol).2
    refine ⟨SimpleGraph.Coloring.mk (fun v => if hv : v = u then col else c' ⟨v, hv⟩) ?_⟩
    intro a b hab
    by_cases ha : a = u
    · subst ha
      have hb : b ≠ a := G.ne_of_adj hab.symm
      rw [dif_pos rfl, dif_neg hb]
      intro heq
      apply hcol_not
      rw [Finset.mem_image]
      exact ⟨⟨b, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, heq.symm⟩
    · by_cases hb : b = u
      · subst hb
        rw [dif_neg ha, dif_pos rfl]
        intro heq
        apply hcol_not
        rw [Finset.mem_image]
        exact ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩, heq⟩
      · rw [dif_neg ha, dif_neg hb]
        exact c'.valid hab

/-- Good cherry coloring: a ≁ b, both adj to r, and G - {a, b} connected gives a Δ-coloring. -/
private lemma colorable_of_good_cherry {V : Type} [Fintype V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, deg G v ≤ Δ)
    {a b r : V} (hab_ne : a ≠ b) (hab_not : ¬ G.Adj a b)
    (har : G.Adj r a) (hbr : G.Adj r b)
    (hconn : (G.induce {v : V | v ≠ a ∧ v ≠ b}).Connected) :
    G.Colorable Δ := by
  let S : Set V := {v : V | v ≠ a ∧ v ≠ b}
  let c0 : Fin Δ := ⟨0, by omega⟩
  let r' : S := ⟨r, ⟨G.ne_of_adj har, G.ne_of_adj hbr⟩⟩
  let L : S → Finset (Fin Δ) := fun v =>
    if G.Adj v.1 a ∨ G.Adj v.1 b then Finset.univ.erase c0 else Finset.univ
  have hLdeg : ∀ v : S, v ≠ r' → deg (G.induce S) v ≤ (L v).card := by
    intro v _
    dsimp only [L]
    split_ifs with hadj
    · have h1 := deg_induce_erase_two_adj_one G v.2.1 v.2.2 hadj
      have h2 := hdeg v.1
      rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
      have hveq : deg (G.induce S) v = deg (G.induce {w : V | w ≠ a ∧ w ≠ b}) ⟨v.1, v.2⟩ := rfl
      omega
    · rw [Finset.card_univ, Fintype.card_fin]
      exact (deg_induce_le G S v).trans (hdeg v.1)
  have hLr : deg (G.induce S) r' < (L r').card := by
    dsimp only [L]
    rw [if_pos (Or.inl har)]
    have h2 := deg_induce_erase_two_adj G hab_ne har hbr
    have hd := hdeg r
    rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
    have hreq : deg (G.induce S) r' =
        deg (G.induce {w : V | w ≠ a ∧ w ≠ b}) ⟨r, ⟨G.ne_of_adj har, G.ne_of_adj hbr⟩⟩ := rfl
    omega
  obtain ⟨c', hc'_mem, hc'_adj⟩ := list_color_connected (Nat.card S) (G.induce S) rfl hconn r' L hLdeg hLr
  let c : V → Fin Δ := fun v => if hv : v ≠ a ∧ v ≠ b then c' ⟨v, hv⟩ else c0
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v huv
  dsimp only [c]
  by_cases hu : u ≠ a ∧ u ≠ b
  · by_cases hv : v ≠ a ∧ v ≠ b
    · rw [dif_pos hu, dif_pos hv]
      exact hc'_adj ⟨u, hu⟩ ⟨v, hv⟩ huv
    · rw [dif_pos hu, dif_neg hv]
      have hveq : v = a ∨ v = b := by tauto
      have hadj : G.Adj u a ∨ G.Adj u b := by
        rcases hveq with rfl | rfl
        · exact Or.inl huv
        · exact Or.inr huv
      have hm := hc'_mem ⟨u, hu⟩
      dsimp only [L] at hm
      rw [if_pos hadj] at hm
      exact (Finset.mem_erase.mp hm).1
  · by_cases hv : v ≠ a ∧ v ≠ b
    · rw [dif_neg hu, dif_pos hv]
      have hueq : u = a ∨ u = b := by tauto
      have hadj : G.Adj v a ∨ G.Adj v b := by
        rcases hueq with rfl | rfl
        · exact Or.inl huv.symm
        · exact Or.inr huv.symm
      have hm := hc'_mem ⟨v, hv⟩
      dsimp only [L] at hm
      rw [if_pos hadj] at hm
      exact (Finset.mem_erase.mp hm).1.symm
    · have hueq : u = a ∨ u = b := by tauto
      have hveq : v = a ∨ v = b := by tauto
      rcases hueq with rfl | rfl <;> rcases hveq with rfl | rfl
      · exact absurd rfl (G.ne_of_adj huv)
      · exact absurd huv hab_not
      · exact absurd huv.symm hab_not
      · exact absurd rfl (G.ne_of_adj huv)

/- Lovasz 1975: existence of a good cherry in a 2-connected Δ-regular non-complete graph -/

private def IsProperComp {W : Type*} [Fintype W] (H : SimpleGraph W) (z : W) (C : Finset W) : Prop :=
  C.Nonempty ∧ z ∉ C ∧ C.card + 1 < Fintype.card W ∧
  (∀ u ∈ C, ∀ v ∈ C, ∃ p : H.Walk u v, ∀ w ∈ p.support, w ≠ z) ∧
  (∀ u ∈ C, ∀ v : W, v ∉ C → H.Adj u v → v = z)

private lemma proper_comp_avoiding {W : Type*} [Fintype W]
    (H : SimpleGraph W) (z y : W) (hyz : y ≠ z)
    (hdis : ¬ (H.induce {w : W | w ≠ z}).Connected) :
    ∃ D : Finset W, IsProperComp H z D ∧ y ∉ D := by
  let S : Set W := {w : W | w ≠ z}
  let Hz := H.induce S
  have hne : Nonempty S := ⟨⟨y, hyz⟩⟩
  have hnotall : ¬ ∀ u v : S, Hz.Reachable u v := fun hall =>
    hdis (SimpleGraph.Connected.mk hall)
  push Not at hnotall
  obtain ⟨u0, v0, hnot⟩ := hnotall
  have hex : ∃ w : S, ¬ Hz.Reachable ⟨y, hyz⟩ w := by
    by_cases h1 : Hz.Reachable ⟨y, hyz⟩ u0
    · exact ⟨v0, fun h2 => hnot (h1.symm.trans h2)⟩
    · exact ⟨u0, h1⟩
  obtain ⟨w0, hw0⟩ := hex
  let D : Finset W := Finset.univ.filter fun w => ∃ hw : w ≠ z, Hz.Reachable w0 ⟨w, hw⟩
  have hw0_mem : w0.1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w0.2, Reachable.refl w0⟩
  have hz_not : z ∉ D := by
    intro h
    obtain ⟨hw, _⟩ := (Finset.mem_filter.mp h).2
    exact hw rfl
  have hy_not : y ∉ D := by
    intro h
    obtain ⟨_, hr⟩ := (Finset.mem_filter.mp h).2
    exact hw0 hr.symm
  have hcard : D.card + 1 < Fintype.card W := by
    have hsub : D ⊆ (Finset.univ.erase z).erase y := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨fun h => hy_not (h ▸ hw), Finset.mem_erase.mpr ⟨fun h => hz_not (h ▸ hw), Finset.mem_univ w⟩⟩
    have hle := Finset.card_le_card hsub
    have hy_er : y ∈ (Finset.univ : Finset W).erase z := Finset.mem_erase.mpr ⟨hyz, Finset.mem_univ y⟩
    rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hle
    have h2 : 2 ≤ Fintype.card W := by
      have := Finset.card_le_univ ({y, z} : Finset W)
      rw [Finset.card_pair hyz] at this
      exact this
    omega
  refine ⟨D, ⟨⟨w0.1, hw0_mem⟩, hz_not, hcard, ?_, ?_⟩, hy_not⟩
  · intro u hu v hv
    obtain ⟨hu_ne, hru⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hv_ne, hrv⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨p⟩ := hru.symm.trans hrv
    exact ⟨walkFromInduce p, fun w hw => walkFromInduce_mem p w hw⟩
  · intro u hu v hv hadj
    by_contra hvz
    obtain ⟨hu_ne, hru⟩ := (Finset.mem_filter.mp hu).2
    have hrv : Hz.Reachable w0 ⟨v, hvz⟩ := hru.trans (SimpleGraph.Adj.reachable hadj)
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvz, hrv⟩)

private lemma no_cut_in_minimal_comp {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hHconn : H.Connected) (z : W) (C : Finset W)
    (hC : IsProperComp H z C)
    (hmin : ∀ z' C', IsProperComp H z' C' → z' ∈ C → C' ⊆ C → C.card ≤ C'.card)
    (a : W) (ha : a ∈ C) :
    (H.induce {w : W | w ≠ a}).Connected := by
  by_contra hdis
  have hza : z ≠ a := fun h => hC.2.1 (h ▸ ha)
  obtain ⟨D, hD, hzD⟩ := proper_comp_avoiding H a z hza hdis
  have hDsub : ∀ w ∈ D, w ∈ C := by
    intro w hwD
    by_contra hwC
    obtain ⟨p0⟩ := hHconn w z
    obtain ⟨q, hq⟩ := walk_avoid_comp (C : Set W) z hC.2.2.2.2 hwC hC.2.1 p0
    have hq_nota : ∀ u ∈ q.support, u ≠ a := fun u hu h => hq u hu (h ▸ ha)
    have hreach : ∀ {u v : W} (q' : H.Walk u v), (∀ t ∈ q'.support, t ≠ a) → u ∈ D → v ∈ D := by
      intro u v q'
      induction q' with
      | nil => intro _ hu; exact hu
      | @cons u x v hadj q'' ih =>
        intro hna huD
        have hxD : x ∈ D := by
          by_contra hxnot
          have hxa : x = a := hD.2.2.2.2 u huD x hxnot hadj
          exact hna x (by simp) hxa
        exact ih (fun t ht => hna t (by simp [ht])) hxD
    exact hzD (hreach q hq_nota hwD)
  have hsub : D ⊆ C.erase a := fun w hw => Finset.mem_erase.mpr ⟨fun h => hD.2.1 (h ▸ hw), hDsub w hw⟩
  have hlt : D.card < C.card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha] at hle
    have hpos : 0 < C.card := Finset.card_pos.mpr hC.1
    omega
  have hge := hmin a D hD ha (fun w hw => hDsub w hw)
  omega

private lemma exists_good_cherry {V : Type} [Fintype V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ3 : 3 ≤ Δ)
    (hconn : G.Connected) (hreg : ∀ v, deg G v = Δ) (hfree : G.CliqueFree (Δ + 1))
    (h2conn : ∀ x : V, (G.induce {v : V | v ≠ x}).Connected) :
    ∃ a b r : V, a ≠ b ∧ ¬ G.Adj a b ∧ G.Adj r a ∧ G.Adj r b ∧
      (G.induce {v : V | v ≠ a ∧ v ≠ b}).Connected := by
  obtain ⟨x⟩ := hconn.nonempty
  have hcard_ge : Δ + 2 ≤ Fintype.card V := by
    have hle1 : Δ + 1 ≤ Fintype.card V := by
      have hsub : insert x (G.neighborFinset x) ⊆ Finset.univ := Finset.subset_univ _
      have hnot : x ∉ G.neighborFinset x := by simp [SimpleGraph.mem_neighborFinset]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, ← deg_eq_card_neighborFinset, hreg x, Finset.card_univ] at hc
      exact hc
    by_contra hlt
    have heq : Fintype.card V = Δ + 1 := by omega
    have hcl : G.IsNClique (Δ + 1) Finset.univ := by
      refine ⟨?_, by rw [Finset.card_univ, heq]⟩
      intro u _ v _ huv
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨G.ne_of_adj ((G.mem_neighborFinset u w).mp hw).symm, Finset.mem_univ w⟩
      have hcard_eq : (G.neighborFinset u).card = (Finset.univ.erase u).card := by
        rw [← deg_eq_card_neighborFinset, hreg u, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, heq]
        omega
      have heq_set : G.neighborFinset u = Finset.univ.erase u :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hv_mem : v ∈ G.neighborFinset u := by
        rw [heq_set]
        exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      exact (G.mem_neighborFinset u v).mp hv_mem
    exact hfree Finset.univ hcl
  let W := {v : V | v ≠ x}
  let H := G.induce W
  have hHconn : H.Connected := h2conn x
  have hWcard : Fintype.card W = Fintype.card V - 1 := by
    have hsub : Fintype.card W = (Finset.univ.erase x).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp [W]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  by_cases hH2 : ∀ z : W, (H.induce {w : W | w ≠ z}).Connected
  · -- Subcase 4a: H = G - {x} is still 2-connected
    have hnon : ∃ w0 : V, w0 ≠ x ∧ ¬ G.Adj x w0 := by
      have hlt : (insert x (G.neighborFinset x)).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
          ← deg_eq_card_neighborFinset, hreg x, Finset.card_univ]
        omega
      obtain ⟨w0, _, hw0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hw0
      exact ⟨w0, hw0.1, hw0.2⟩
    obtain ⟨w0, hw0x, hw0_not⟩ := hnon
    obtain ⟨p⟩ := hconn x w0
    let Sball : Set V := {v : V | v = x ∨ G.Adj x v}
    obtain ⟨r, y, hr, hy, hry, _, _⟩ := walk_exit Sball p (Or.inl rfl) (by simp [Sball, hw0x, hw0_not])
    have hyx : y ≠ x := fun h => hy (Or.inl h)
    have hxy_not : ¬ G.Adj x y := fun h => hy (Or.inr h)
    have hxr : G.Adj x r := by
      rcases hr with rfl | h
      · exact absurd hry hxy_not
      · exact h
    refine ⟨x, y, r, hyx.symm, hxy_not, hxr.symm, hry, ?_⟩
    let yW : W := ⟨y, hyx⟩
    have hHy : (H.induce {w : W | w ≠ yW}).Connected := hH2 yW
    have : Nonempty {v : V | v ≠ x ∧ v ≠ y} := ⟨⟨r, ⟨G.ne_of_adj hxr.symm, G.ne_of_adj hry⟩⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    let u' : {w : W | w ≠ yW} := ⟨⟨u.1, u.2.1⟩, fun h => u.2.2 (congrArg Subtype.val h)⟩
    let v' : {w : W | w ≠ yW} := ⟨⟨v.1, v.2.1⟩, fun h => v.2.2 (congrArg Subtype.val h)⟩
    obtain ⟨q⟩ := hHy u' v'
    have hlift : ∀ {a b : {w : W | w ≠ yW}}, (H.induce {w : W | w ≠ yW}).Walk a b →
        (G.induce {v : V | v ≠ x ∧ v ≠ y}).Walk
          ⟨a.1.1, ⟨a.1.2, fun h => a.2 (Subtype.ext h)⟩⟩
          ⟨b.1.1, ⟨b.1.2, fun h => b.2 (Subtype.ext h)⟩⟩ := by
      intro a b q'
      induction q' with
      | nil => exact Walk.nil
      | @cons a1 a2 a3 hadj _ ih =>
        have hadjG : (G.induce {v : V | v ≠ x ∧ v ≠ y}).Adj
            ⟨a1.1.1, ⟨a1.1.2, fun h => a1.2 (Subtype.ext h)⟩⟩
            ⟨a2.1.1, ⟨a2.1.2, fun h => a2.2 (Subtype.ext h)⟩⟩ := hadj
        exact Walk.cons hadjG ih
    exact ⟨hlift q⟩
  · -- Subcase 4b: H = G - {x} has a cut vertex
    push Not at hH2
    obtain ⟨z0, hz0_dis⟩ := hH2
    have hy0_ex : ∃ y0 : W, y0 ≠ z0 := by
      have hlt : ({z0} : Finset W).card < (Finset.univ : Finset W).card := by
        rw [Finset.card_singleton, Finset.card_univ]; omega
      obtain ⟨y0, _, hy0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨y0, Finset.notMem_singleton.mp hy0⟩
    obtain ⟨y0, hy0z0⟩ := hy0_ex
    obtain ⟨D0, hD0, _⟩ := proper_comp_avoiding H z0 y0 hy0z0 hz0_dis
    let allComps : Finset (W × Finset W) :=
      Finset.univ.filter fun p => IsProperComp H p.1 p.2
    have hall_ne : allComps.Nonempty := ⟨(z0, D0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0⟩⟩
    obtain ⟨⟨z1, C1⟩, h1_mem, h1_min⟩ := Finset.exists_min_image allComps (fun p => p.2.card) hall_ne
    have hC1 : IsProperComp H z1 C1 := (Finset.mem_filter.mp h1_mem).2
    have hdis1 : ¬ (H.induce {w : W | w ≠ z1}).Connected := by
      intro hconn1
      have hlt : (insert z1 C1).card < (Finset.univ : Finset W).card := by
        rw [Finset.card_insert_of_notMem hC1.2.1, Finset.card_univ]
        exact hC1.2.2.1
      obtain ⟨w1, _, hw1⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, not_or] at hw1
      obtain ⟨u1, hu1⟩ := hC1.1
      obtain ⟨q⟩ := hconn1 ⟨u1, fun h => hC1.2.1 (h ▸ hu1)⟩ ⟨w1, hw1.1⟩
      have hstay : ∀ {a b : {w : W | w ≠ z1}} (r : (H.induce {w : W | w ≠ z1}).Walk a b),
          a.1 ∈ C1 → b.1 ∈ C1 := by
        intro a b r
        induction r with
        | nil => intro ha; exact ha
        | @cons a b c hadj _ ih =>
          intro ha
          have hb : b.1 ∈ C1 := by
            by_contra hbnot
            exact b.2 (hC1.2.2.2.2 a.1 ha b.1 hbnot hadj)
          exact ih hb
      exact hw1.2 (hstay q hu1)
    obtain ⟨u1_ex, hu1_ex⟩ := hC1.1
    have hu1_nez1 : u1_ex ≠ z1 := fun h => hC1.2.1 (h ▸ hu1_ex)
    obtain ⟨D2_0, hD2_0, hu1_notD2⟩ := proper_comp_avoiding H z1 u1_ex hu1_nez1 hdis1
    have hdisj_0 : Disjoint C1 D2_0 := by
      rw [Finset.disjoint_left]
      intro w hwC1 hwD2
      obtain ⟨p, hp⟩ := hC1.2.2.2.1 w hwC1 u1_ex hu1_ex
      have hstay : ∀ {a b : W} (q : H.Walk a b), (∀ t ∈ q.support, t ≠ z1) → a ∈ D2_0 → b ∈ D2_0 := by
        intro a b q
        induction q with
        | nil => intro _ ha; exact ha
        | @cons a b c hadj _ ih =>
          intro hnz ha
          have hb : b ∈ D2_0 := by
            by_contra hbnot
            exact hnz b (by simp) (hD2_0.2.2.2.2 a ha b hbnot hadj)
          exact ih (fun t ht => hnz t (by simp [ht])) hb
      exact hu1_notD2 (hstay p hp hwD2)
    let otherComps : Finset (W × Finset W) :=
      Finset.univ.filter fun p => IsProperComp H p.1 p.2 ∧ p.1 ∉ C1 ∧ Disjoint C1 p.2
    have hother_ne : otherComps.Nonempty :=
      ⟨(z1, D2_0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD2_0, hC1.2.1, hdisj_0⟩⟩
    obtain ⟨⟨z2, C2⟩, h2_mem, h2_min⟩ := Finset.exists_min_image otherComps (fun p => p.2.card) hother_ne
    obtain ⟨hC2, hz2_notC1, hdisj12⟩ := (Finset.mem_filter.mp h2_mem).2
    have hz1_notC2 : z1 ∉ C2 := by
      intro hz1C2
      obtain ⟨p⟩ := hHconn u1_ex z1
      obtain ⟨a0, b0, ha0, hb0, hadj0, _, _⟩ := walk_exit (C1 : Set W) p hu1_ex hC1.2.1
      have hb0_eq : b0 = z1 := hC1.2.2.2.2 a0 ha0 b0 hb0 hadj0
      have hadj1 : H.Adj z1 a0 := (hb0_eq ▸ hadj0).symm
      have ha0_notC2 : a0 ∉ C2 := Finset.disjoint_left.mp hdisj12 ha0
      have ha0_eq_z2 : a0 = z2 := hC2.2.2.2.2 z1 hz1C2 a0 ha0_notC2 hadj1
      exact hz2_notC1 (ha0_eq_z2 ▸ ha0)
    have hx_adj_comp : ∀ (z : W) (C : Finset W), IsProperComp H z C → ∃ a : W, a ∈ C ∧ G.Adj x a.1 := by
      intro z C hC
      obtain ⟨u, hu⟩ := hC.1
      have hGz : (G.induce {v : V | v ≠ z.1}).Connected := h2conn z.1
      have hu_nez : u.1 ≠ z.1 := fun h => hC.2.1 (Subtype.ext h ▸ hu)
      have hx_nez : x ≠ z.1 := z.2.symm
      obtain ⟨q⟩ := hGz ⟨u.1, hu_nez⟩ ⟨x, hx_nez⟩
      let S_C : Set V := {v : V | ∃ hv : v ≠ x, ⟨v, hv⟩ ∈ C}
      have hstay : ∀ {u' v' : {v : V | v ≠ z.1}} (r : (G.induce {v : V | v ≠ z.1}).Walk u' v'),
          u'.1 ∈ S_C → v'.1 ∉ S_C → ∃ a : W, a ∈ C ∧ G.Adj x a.1 := by
        intro u' v' r
        induction r with
        | nil => intro h1 h2; exact absurd h1 h2
        | @cons u' w' v' hadj' _ ih =>
          intro hu' hv'
          by_cases hw' : w'.1 ∈ S_C
          · exact ih hw' hv'
          · obtain ⟨hu'x, hu'C⟩ := hu'
            by_cases hw'x : w'.1 = x
            · exact ⟨⟨u'.1, hu'x⟩, hu'C, hw'x ▸ hadj'.symm⟩
            · exfalso
              have hw'C : (⟨w'.1, hw'x⟩ : W) ∉ C := fun h => hw' ⟨hw'x, h⟩
              have heq := hC.2.2.2.2 ⟨u'.1, hu'x⟩ hu'C ⟨w'.1, hw'x⟩ hw'C hadj'
              exact w'.2 (congrArg Subtype.val heq)
      exact hstay q ⟨u.2, hu⟩ (fun ⟨h, _⟩ => h rfl)
    obtain ⟨a, haC1, hxa⟩ := hx_adj_comp z1 C1 hC1
    obtain ⟨b, hbC2, hxb⟩ := hx_adj_comp z2 C2 hC2
    have hab_W : a ≠ b := fun h => Finset.disjoint_left.mp hdisj12 haC1 (h ▸ hbC2)
    have hab_V : a.1 ≠ b.1 := fun h => hab_W (Subtype.ext h)
    have hab_not : ¬ G.Adj a.1 b.1 := by
      intro hadj
      have hb_notC1 : b ∉ C1 := Finset.disjoint_right.mp hdisj12 hbC2
      have hb_eq_z1 : b = z1 := hC1.2.2.2.2 a haC1 b hb_notC1 hadj
      exact hz1_notC2 (hb_eq_z1 ▸ hbC2)
    have hHa : (H.induce {w : W | w ≠ a}).Connected :=
      no_cut_in_minimal_comp H hHconn z1 C1 hC1
        (fun z' C' hC' _ _ => h1_min (z', C') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'⟩))
        a haC1
    have hHb : (H.induce {w : W | w ≠ b}).Connected :=
      no_cut_in_minimal_comp H hHconn z2 C2 hC2
        (fun z' C' hC' hz' hsub =>
          h2_min (z', C') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC',
            Finset.disjoint_right.mp hdisj12 hz',
            Finset.disjoint_of_subset_right hsub hdisj12⟩))
        b hbC2
    have hHab_reach : ∀ w : W, w ≠ a → w ≠ b →
        ∃ p : H.Walk w z2, ∀ t ∈ p.support, t ≠ a ∧ t ≠ b := by
      have hout : ∀ w : W, w ∉ C1 → w ∉ C2 →
          ∃ p : H.Walk w z2, ∀ t ∈ p.support, t ∉ C1 ∧ t ∉ C2 := by
        intro w hw1 hw2
        obtain ⟨p0⟩ := hHconn w z2
        obtain ⟨p1, hp1⟩ := walk_avoid_comp (C2 : Set W) z2 hC2.2.2.2.2 hw2 hC2.2.1 p0
        let T2 : Set W := (C2 : Set W)ᶜ
        let H2 := H.induce T2
        let C1' : Set T2 := {u | u.1 ∈ C1}
        let z1' : T2 := ⟨z1, hz1_notC2⟩
        have hbd1' : ∀ u ∈ C1', ∀ v : T2, v ∉ C1' → H2.Adj u v → v = z1' := by
          intro u hu v hv hadj
          exact Subtype.ext (hC1.2.2.2.2 u.1 hu v.1 hv hadj)
        have p1' : H2.Walk ⟨w, hw2⟩ ⟨z2, hC2.2.1⟩ := walkToInduce T2 p1 hp1
        obtain ⟨q', hq'⟩ := walk_avoid_comp C1' z1' hbd1' hw1 hz2_notC1 p1'
        refine ⟨walkFromInduce q', fun t ht => ?_⟩
        have hboth : ∀ {u' v' : T2} (r : H2.Walk u' v'),
            (∀ s ∈ r.support, s ∉ C1') → ∀ t ∈ (walkFromInduce r).support, t ∉ C1 ∧ t ∉ C2 := by
          intro u' v' r
          induction r with
          | @nil u0 =>
            intro hnr t ht
            simp only [walkFromInduce, Walk.support_nil, List.mem_singleton] at ht
            subst ht
            exact ⟨hnr u0 (by simp), u0.2⟩
          | @cons u' x' v' hadj r' ih =>
            intro hnr t ht
            change t ∈ u'.1 :: (walkFromInduce r').support at ht
            rw [List.mem_cons] at ht
            rcases ht with rfl | ht'
            · exact ⟨hnr u' (by simp), u'.2⟩
            · exact ih (fun s hs => hnr s (by simp [hs])) t ht'
        exact hboth q' hq' t ht
      intro w hwa hwb
      by_cases hw1 : w ∈ C1
      · obtain ⟨q⟩ := hHa ⟨w, hwa⟩ ⟨z1, fun h => hC1.2.1 (h ▸ haC1)⟩
        let S1 : Set {u : W | u ≠ a} := {u | u.1 ∈ C1}
        obtain ⟨u', v', hu', hv', hadj, q1, hq1⟩ := walk_exit S1 q hw1 hC1.2.1
        have hv'_eq : v'.1 = z1 := hC1.2.2.2.2 u'.1 hu' v'.1 hv' hadj
        have hadj_z1 : H.Adj u'.1 z1 := hv'_eq ▸ (show H.Adj u'.1 v'.1 from hadj)
        let hq1_walk : H.Walk w z1 :=
          (walkFromInduce q1).append (Walk.cons hadj_z1 Walk.nil)
        have hq1_mem : ∀ t ∈ hq1_walk.support, t ≠ a ∧ t ≠ b := by
          intro t ht
          rcases mem_support_append (walkFromInduce q1) (Walk.cons hadj_z1 Walk.nil) ht with h1 | h2
          · have hmem_sub : ∀ {s1 s2 : {u : W | u ≠ a}} (r : (H.induce {u : W | u ≠ a}).Walk s1 s2),
                (∀ s ∈ r.support, s ∈ S1) → ∀ t ∈ (walkFromInduce r).support, t ≠ a ∧ t ≠ b := by
              intro s1 s2 r
              induction r with
              | @nil s0 =>
                intro hr t ht'
                simp only [walkFromInduce, Walk.support_nil, List.mem_singleton] at ht'
                subst ht'
                exact ⟨s0.2, fun h => Finset.disjoint_left.mp hdisj12 (hr s0 (by simp)) (h ▸ hbC2)⟩
              | @cons s1 s2 s3 hadj' r' ih =>
                intro hr t ht'
                change t ∈ s1.1 :: (walkFromInduce r').support at ht'
                rw [List.mem_cons] at ht'
                rcases ht' with rfl | ht''
                · exact ⟨s1.2, fun h => Finset.disjoint_left.mp hdisj12 (hr s1 (by simp)) (h ▸ hbC2)⟩
                · exact ih (fun s hs => hr s (by simp [hs])) t ht''
            exact hmem_sub q1 hq1 t h1
          · have h2' : t = u'.1 ∨ t = z1 := by simpa using h2
            rcases h2' with ht1 | ht2
            · rw [ht1]
              exact ⟨u'.2, fun h => Finset.disjoint_left.mp hdisj12 hu' (h ▸ hbC2)⟩
            · rw [ht2]
              exact ⟨fun h => hC1.2.1 (h ▸ haC1), fun h => hz1_notC2 (h ▸ hbC2)⟩
        obtain ⟨q2, hq2⟩ := hout z1 hC1.2.1 hz1_notC2
        refine ⟨hq1_walk.append q2, fun t ht => ?_⟩
        rcases mem_support_append hq1_walk q2 ht with h1 | h2
        · exact hq1_mem t h1
        · obtain ⟨h21, h22⟩ := hq2 t h2
          exact ⟨fun h => h21 (h ▸ haC1), fun h => h22 (h ▸ hbC2)⟩
      · by_cases hw2 : w ∈ C2
        · obtain ⟨q⟩ := hHb ⟨w, hwb⟩ ⟨z2, fun h => hC2.2.1 (h ▸ hbC2)⟩
          let S2 : Set {u : W | u ≠ b} := {u | u.1 ∈ C2}
          obtain ⟨u', v', hu', hv', hadj, q1, hq1⟩ := walk_exit S2 q hw2 hC2.2.1
          have hv'_eq : v'.1 = z2 := hC2.2.2.2.2 u'.1 hu' v'.1 hv' hadj
          have hadj_z2 : H.Adj u'.1 z2 := hv'_eq ▸ (show H.Adj u'.1 v'.1 from hadj)
          refine ⟨(walkFromInduce q1).append (Walk.cons hadj_z2 Walk.nil), fun t ht => ?_⟩
          rcases mem_support_append (walkFromInduce q1) (Walk.cons hadj_z2 Walk.nil) ht with h1 | h2
          · have hmem_sub : ∀ {s1 s2 : {u : W | u ≠ b}} (r : (H.induce {u : W | u ≠ b}).Walk s1 s2),
                (∀ s ∈ r.support, s ∈ S2) → ∀ t ∈ (walkFromInduce r).support, t ≠ a ∧ t ≠ b := by
              intro s1 s2 r
              induction r with
              | @nil s0 =>
                intro hr t ht'
                simp only [walkFromInduce, Walk.support_nil, List.mem_singleton] at ht'
                subst ht'
                exact ⟨fun h => Finset.disjoint_right.mp hdisj12 (hr s0 (by simp)) (h ▸ haC1), s0.2⟩
              | @cons s1 s2 s3 hadj' r' ih =>
                intro hr t ht'
                change t ∈ s1.1 :: (walkFromInduce r').support at ht'
                rw [List.mem_cons] at ht'
                rcases ht' with rfl | ht''
                · exact ⟨fun h => Finset.disjoint_right.mp hdisj12 (hr s1 (by simp)) (h ▸ haC1), s1.2⟩
                · exact ih (fun s hs => hr s (by simp [hs])) t ht''
            exact hmem_sub q1 hq1 t h1
          · have h2' : t = u'.1 ∨ t = z2 := by simpa using h2
            rcases h2' with ht1 | ht2
            · rw [ht1]
              exact ⟨fun h => Finset.disjoint_right.mp hdisj12 hu' (h ▸ haC1), u'.2⟩
            · rw [ht2]
              exact ⟨fun h => hz2_notC1 (h ▸ haC1), fun h => hC2.2.1 (h ▸ hbC2)⟩
        · obtain ⟨q, hq⟩ := hout w hw1 hw2
          exact ⟨q, fun t ht => ⟨fun h => (hq t ht).1 (h ▸ haC1), fun h => (hq t ht).2 (h ▸ hbC2)⟩⟩
    have hw3_ex : ∃ w3 : V, G.Adj x w3 ∧ w3 ≠ a.1 ∧ w3 ≠ b.1 := by
      have hcard_ab : ({a.1, b.1} : Finset V).card < (G.neighborFinset x).card := by
        rw [Finset.card_pair hab_V, ← deg_eq_card_neighborFinset, hreg x]
        omega
      obtain ⟨w3, hw3_nb, hw3_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_ab
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw3_not
      exact ⟨w3, (G.mem_neighborFinset x w3).mp hw3_nb, hw3_not.1, hw3_not.2⟩
    obtain ⟨w3, hxw3, hw3a, hw3b⟩ := hw3_ex
    refine ⟨a.1, b.1, x, hab_V, hab_not, hxa, hxb, ?_⟩
    let S_ab : Set V := {v : V | v ≠ a.1 ∧ v ≠ b.1}
    have hz2_S : z2.1 ∈ S_ab := ⟨fun h => hz2_notC1 (Subtype.ext h ▸ haC1),
      fun h => hC2.2.1 (Subtype.ext h ▸ hbC2)⟩
    have hreach_z2 : ∀ v : S_ab, (G.induce S_ab).Reachable v ⟨z2.1, hz2_S⟩ := by
      have hW_reach : ∀ (w : W) (hwa : w ≠ a) (hwb : w ≠ b),
          (G.induce S_ab).Reachable ⟨w.1, ⟨fun h => hwa (Subtype.ext h), fun h => hwb (Subtype.ext h)⟩⟩
            ⟨z2.1, hz2_S⟩ := by
        intro w hwa hwb
        obtain ⟨p, hp⟩ := hHab_reach w hwa hwb
        have hlift : ∀ {u1 u2 : W} (q : H.Walk u1 u2) (hq : ∀ t ∈ q.support, t ≠ a ∧ t ≠ b),
            (G.induce S_ab).Walk
              ⟨u1.1, ⟨fun h => (hq u1 (Walk.start_mem_support q)).1 (Subtype.ext h),
                      fun h => (hq u1 (Walk.start_mem_support q)).2 (Subtype.ext h)⟩⟩
              ⟨u2.1, ⟨fun h => (hq u2 (Walk.end_mem_support q)).1 (Subtype.ext h),
                      fun h => (hq u2 (Walk.end_mem_support q)).2 (Subtype.ext h)⟩⟩ := by
          intro u1 u2 q
          induction q with
          | nil => intro _; exact Walk.nil
          | @cons u1 u2 u3 hadj q' ih =>
            intro hq
            have hq' : ∀ t ∈ q'.support, t ≠ a ∧ t ≠ b := fun t ht => hq t (by simp [ht])
            have hadjS : (G.induce S_ab).Adj
                ⟨u1.1, ⟨fun h => (hq u1 (by simp)).1 (Subtype.ext h),
                        fun h => (hq u1 (by simp)).2 (Subtype.ext h)⟩⟩
                ⟨u2.1, ⟨fun h => (hq' u2 (Walk.start_mem_support q')).1 (Subtype.ext h),
                        fun h => (hq' u2 (Walk.start_mem_support q')).2 (Subtype.ext h)⟩⟩ := hadj
            exact Walk.cons hadjS (ih hq')
        exact ⟨hlift p hp⟩
      intro ⟨v, hva, hvb⟩
      by_cases hvx : v = x
      · have hw3x : w3 ≠ x := G.ne_of_adj hxw3.symm
        have hw3_S : w3 ∈ S_ab := ⟨hw3a, hw3b⟩
        have hstep : (G.induce S_ab).Adj ⟨v, ⟨hva, hvb⟩⟩ ⟨w3, hw3_S⟩ := hvx.symm ▸ hxw3
        exact (SimpleGraph.Adj.reachable hstep).trans
          (hW_reach ⟨w3, hw3x⟩ (fun h => hw3a (congrArg Subtype.val h))
            (fun h => hw3b (congrArg Subtype.val h)))
      · exact hW_reach ⟨v, hvx⟩ (fun h => hva (congrArg Subtype.val h))
          (fun h => hvb (congrArg Subtype.val h))
    have : Nonempty S_ab := ⟨⟨z2.1, hz2_S⟩⟩
    exact SimpleGraph.Connected.mk fun u v => (hreach_z2 u).trans (hreach_z2 v).symm

/- Brooks' theorem for Δ ≥ 3 by strong induction on vertex count -/

private lemma brooks {Δ : ℕ} (hΔ3 : 3 ≤ Δ) :
    ∀ (n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
      Nat.card V = n →
      (∀ v, deg G v ≤ Δ) →
      G.CliqueFree (Δ + 1) →
      G.Colorable Δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hcard hdeg hfree
    rw [Nat.card_eq_fintype_card] at hcard
    by_cases hempty : IsEmpty V
    · exact ⟨SimpleGraph.Coloring.mk (fun v => hempty.elim v) (fun {v} => hempty.elim v)⟩
    · have hne : Nonempty V := not_isEmpty_iff.mp hempty
      by_cases hconn : G.Connected
      · by_cases hreg : ∀ v : V, deg G v = Δ
        · by_cases h2conn : ∀ x : V, (G.induce {v : V | v ≠ x}).Connected
          · obtain ⟨a, b, r, hab_ne, hab_not, har, hbr, hconn_ab⟩ :=
              exists_good_cherry G hΔ3 hconn hreg hfree h2conn
            exact colorable_of_good_cherry G (by omega) hdeg hab_ne hab_not har hbr hconn_ab
          · push Not at h2conn
            obtain ⟨x, hx_dis⟩ := h2conn
            have hVge2 : 2 ≤ Fintype.card V := by
              have hsub : insert x (G.neighborFinset x) ⊆ Finset.univ := Finset.subset_univ _
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
                ← deg_eq_card_neighborFinset, hreg x, Finset.card_univ] at hc
              omega
            have hy_ex : ∃ y : V, y ≠ x := by
              have hlt : ({x} : Finset V).card < (Finset.univ : Finset V).card := by
                rw [Finset.card_singleton, Finset.card_univ]; omega
              obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              exact ⟨y, Finset.notMem_singleton.mp hy⟩
            obtain ⟨y, hyx⟩ := hy_ex
            obtain ⟨D, hD, hy_notD⟩ := proper_comp_avoiding G x y hyx hx_dis
            let S1 : Set V := {v : V | v = x ∨ v ∈ D}
            let S2 : Set V := {v : V | v ∉ D}
            have hS1_lt : Nat.card S1 < n := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              have hy_notS1 : y ∉ (Finset.univ.filter (fun v : V => v ∈ S1)) := by
                simp [S1, hyx, hy_notD]
              have hsub : Finset.univ.filter (fun v : V => v ∈ S1) ⊆ Finset.univ.erase y :=
                fun v hv => Finset.mem_erase.mpr ⟨fun h => hy_notS1 (h ▸ hv), Finset.mem_univ v⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard] at hc
              have hpos : 0 < n := by omega
              omega
            have hS2_lt : Nat.card S2 < n := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              obtain ⟨d0, hd0⟩ := hD.1
              have hsub : Finset.univ.filter (fun v : V => v ∈ S2) ⊆ Finset.univ.erase d0 :=
                fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hv).2 (h ▸ hd0), Finset.mem_univ v⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_univ d0), Finset.card_univ, hcard] at hc
              have hpos : 0 < n := by omega
              omega
            obtain ⟨c1⟩ := ih (Nat.card S1) hS1_lt (G.induce S1) rfl
              (fun v => (deg_induce_le G S1 v).trans (hdeg v.1)) (cliqueFree_induce hfree S1)
            obtain ⟨c2⟩ := ih (Nat.card S2) hS2_lt (G.induce S2) rfl
              (fun v => (deg_induce_le G S2 v).trans (hdeg v.1)) (cliqueFree_induce hfree S2)
            let x1 : S1 := ⟨x, Or.inl rfl⟩
            let x2 : S2 := ⟨x, hD.2.1⟩
            let σ : Equiv.Perm (Fin Δ) := Equiv.swap (c1 x1) (c2 x2)
            let c : V → Fin Δ := fun v =>
              if hv : v ∈ D then c1 ⟨v, Or.inr hv⟩ else σ (c2 ⟨v, hv⟩)
            refine ⟨SimpleGraph.Coloring.mk c ?_⟩
            intro u v huv
            dsimp only [c]
            by_cases hu : u ∈ D
            · by_cases hv : v ∈ D
              · rw [dif_pos hu, dif_pos hv]
                exact c1.valid huv
              · rw [dif_pos hu, dif_neg hv]
                have hvx : v = x := hD.2.2.2.2 u hu v hv huv
                have h2eq : σ (c2 ⟨v, hv⟩) = c1 x1 := by
                  have : (⟨v, hv⟩ : S2) = x2 := Subtype.ext hvx
                  rw [this]
                  exact Equiv.swap_apply_right (c1 x1) (c2 x2)
                rw [h2eq]
                have hadj1 : (G.induce S1).Adj ⟨u, Or.inr hu⟩ x1 := by
                  change G.Adj u x
                  rwa [← hvx]
                exact c1.valid hadj1
            · by_cases hv : v ∈ D
              · rw [dif_neg hu, dif_pos hv]
                have hux : u = x := hD.2.2.2.2 v hv u hu huv.symm
                have h2eq : σ (c2 ⟨u, hu⟩) = c1 x1 := by
                  have : (⟨u, hu⟩ : S2) = x2 := Subtype.ext hux
                  rw [this]
                  exact Equiv.swap_apply_right (c1 x1) (c2 x2)
                rw [h2eq]
                have hadj1 : (G.induce S1).Adj x1 ⟨v, Or.inr hv⟩ := by
                  change G.Adj x v
                  rwa [← hux]
                exact c1.valid hadj1
              · rw [dif_neg hu, dif_neg hv]
                exact fun heq => c2.valid (show (G.induce S2).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) (σ.injective heq)
        · push Not at hreg
          obtain ⟨r, hr_ne⟩ := hreg
          have hr_lt : deg G r < Δ := Nat.lt_of_le_of_ne (hdeg r) hr_ne
          obtain ⟨c, _, hc_adj⟩ := list_color_connected n G (by rw [Nat.card_eq_fintype_card]; exact hcard)
            hconn r (fun _ => Finset.univ)
            (fun v _ => by rw [Finset.card_univ, Fintype.card_fin]; exact hdeg v)
            (by rw [Finset.card_univ, Fintype.card_fin]; exact hr_lt)
          exact ⟨SimpleGraph.Coloring.mk c (fun {u v} h => hc_adj u v h)⟩
      · have hnotall : ¬ ∀ u v : V, G.Reachable u v := fun hall =>
          hconn (SimpleGraph.Connected.mk hall)
        push Not at hnotall
        obtain ⟨u0, v0, hnot⟩ := hnotall
        let S1 : Set V := {w : V | G.Reachable u0 w}
        let S2 : Set V := {w : V | ¬ G.Reachable u0 w}
        have hS1_lt : Nat.card S1 < n := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hsub : Finset.univ.filter (fun w : V => w ∈ S1) ⊆ Finset.univ.erase v0 :=
            fun w hw => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ (Finset.mem_filter.mp hw).2), Finset.mem_univ w⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, hcard] at hc
          have hpos : 0 < n := (Fintype.card_pos_iff.mpr hne).trans_eq hcard
          omega
        have hS2_lt : Nat.card S2 < n := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hsub : Finset.univ.filter (fun w : V => w ∈ S2) ⊆ Finset.univ.erase u0 :=
            fun w hw => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hw).2 (by rw [h]), Finset.mem_univ w⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ, hcard] at hc
          have hpos : 0 < n := (Fintype.card_pos_iff.mpr hne).trans_eq hcard
          omega
        obtain ⟨c1⟩ := ih (Nat.card S1) hS1_lt (G.induce S1) rfl
          (fun v => (deg_induce_le G S1 v).trans (hdeg v.1)) (cliqueFree_induce hfree S1)
        obtain ⟨c2⟩ := ih (Nat.card S2) hS2_lt (G.induce S2) rfl
          (fun v => (deg_induce_le G S2 v).trans (hdeg v.1)) (cliqueFree_induce hfree S2)
        refine ⟨SimpleGraph.Coloring.mk (fun v => if hv : G.Reachable u0 v then c1 ⟨v, hv⟩ else c2 ⟨v, hv⟩) ?_⟩
        intro a b hab
        by_cases ha : G.Reachable u0 a
        · have hb : G.Reachable u0 b := ha.trans (SimpleGraph.Adj.reachable hab)
          rw [dif_pos ha, dif_pos hb]
          exact c1.valid hab
        · have hb : ¬ G.Reachable u0 b := fun hb => ha (hb.trans (SimpleGraph.Adj.reachable hab.symm))
          rw [dif_neg ha, dif_neg hb]
          exact c2.valid hab

end OMA.P_ReedOmegaDeltaChi_R3_H1

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R3.H1 := by
  intro V _ _ G _
  dsimp only
  intro hle
  set ω := G.cliqueNum
  set Δ := G.maxDegree
  have hdeg_cl : ∀ v, OMA.P_ReedOmegaDeltaChi_R3_H1.deg G v ≤ Δ := fun v => by
    rw [OMA.P_ReedOmegaDeltaChi_R3_H1.deg_eq_degree]
    exact G.degree_le_maxDegree v
  have hbound : ∀ k : ℕ, G.Colorable k → 2 * k ≤ ω + Δ + 2 →
      2 * G.chromaticNumber ≤ (ω : ℕ∞) + (Δ : ℕ∞) + 2 := by
    intro k hk hnat
    have hchi : G.chromaticNumber ≤ (k : ℕ∞) := hk.chromaticNumber_le
    calc 2 * G.chromaticNumber
        = G.chromaticNumber + G.chromaticNumber := two_mul _
      _ ≤ (k : ℕ∞) + (k : ℕ∞) := add_le_add hchi hchi
      _ = ((2 * k : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ ((ω + Δ + 2 : ℕ) : ℕ∞) := by exact_mod_cast hnat
      _ = (ω : ℕ∞) + (Δ : ℕ∞) + 2 := by push_cast; rfl
  by_cases hΔω : Δ ≤ ω
  · exact hbound (Δ + 1)
      (OMA.P_ReedOmegaDeltaChi_R3_H1.greedy_colorable (Nat.card V) G rfl hdeg_cl)
      (by omega)
  · have hΔpos : 0 < Δ := by omega
    have hneV : Nonempty V := by
      by_contra hempty
      have hE : IsEmpty V := not_nonempty_iff.mp hempty
      have : Subsingleton V := ⟨fun a _ => hE.elim a⟩
      have h0 : Δ = 0 := G.maxDegree_of_subsingleton
      omega
    obtain ⟨v0, hv0⟩ := G.exists_maximal_degree_vertex
    have hdeg_pos : 0 < (G.neighborFinset v0).card := by
      rw [← SimpleGraph.degree, ← hv0]; exact hΔpos
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hdeg_pos
    have hadj0 : G.Adj v0 w0 := (G.mem_neighborFinset v0 w0).mp hw0
    have h2clique : G.IsClique ({v0, w0} : Set V) := by
      intro a ha b hb hab
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj0
      · exact hadj0.symm
      · exact absurd rfl hab
    have h2leω : 2 ≤ ω := by
      have hcl : G.IsClique (({v0, w0} : Finset V) : Set V) := by
        simpa [Finset.coe_insert, Finset.coe_singleton] using h2clique
      have hcard : ({v0, w0} : Finset V).card = 2 := Finset.card_pair (G.ne_of_adj hadj0)
      have hleω := hcl.card_le_cliqueNum
      omega
    have hΔ3 : 3 ≤ Δ := by omega
    have hfree : G.CliqueFree (Δ + 1) := by
      intro t ht
      have hleω := ht.1.card_le_cliqueNum
      have htc := ht.2
      omega
    exact hbound Δ
      (OMA.P_ReedOmegaDeltaChi_R3_H1.brooks hΔ3 (Nat.card V) G rfl hdeg_cl hfree)
      (by omega)
