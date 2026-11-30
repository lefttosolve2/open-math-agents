import OMAStatements.S_mo_370527
import Mathlib

/-!
# A connected set with large boundary in the smaller graph

For the finite graphs in MathOverflow question 370527, the constant 1/7 works.
First build a connected dominating set in the larger graph, leaving at least
two sevenths of the vertices outside. A maximum independent set in the smaller
graph then partitions the exterior into two parts. Omitting the larger part
preserves connectivity and makes every omitted vertex a boundary vertex.

Source: https://mathoverflow.net/questions/370527
Credit: @sunidhiashtekar (Codex)
-/

namespace OMA.Boundary370527

lemma singleton_connected {V : Type*} {H : SimpleGraph V} (v : V) :
    (H.induce ({v} : Set V)).Connected := SimpleGraph.Connected.of_subsingleton

lemma add_neighbor {V : Type*} {H : SimpleGraph V} [DecidableEq V] {s : Finset V} {v w : V}
    (hc : (H.induce (s : Set V)).Connected) (hv : v ∈ s) (hvw : H.Adj v w) :
    (H.induce (↑(insert w s) : Set V)).Connected := by
  have h := H.connected_induce_union hc.preconnected (singleton_connected w).preconnected
    hv (Set.mem_singleton w) hvw
  rw [Finset.coe_insert, ← Set.union_singleton]
  exact h

variable {V : Type*} [Fintype V] {H : SimpleGraph V}

noncomputable def hood (H : SimpleGraph V) (s : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => v ∈ s ∨ ∃ u ∈ s, H.Adj u v

@[simp] lemma mem_hood {s : Finset V} {v : V} :
    v ∈ hood H s ↔ v ∈ s ∨ ∃ u ∈ s, H.Adj u v := by
  classical
  simp [hood]

lemma self_hood (s : Finset V) : s ⊆ hood H s := fun _ h => mem_hood.mpr (.inl h)

lemma hood_mono {s t : Finset V} (h : s ⊆ t) : hood H s ⊆ hood H t := by
  intro v hv
  rcases mem_hood.mp hv with hv | ⟨u, hu, huv⟩
  · exact self_hood t (h hv)
  · exact mem_hood.mpr (.inr ⟨u, h hu, huv⟩)

lemma five_neighbors (hd : ∀ v, 4 ≤ (H.neighborSet v).ncard) (v : V) :
    5 ≤ (hood H {v}).card := by
  classical
  have he : hood H {v} = insert v (H.neighborSet v).toFinset := by
    ext w
    simp [SimpleGraph.mem_neighborSet]
  rw [he, Finset.card_insert_of_notMem (by simp), ← Set.ncard_eq_toFinset_card']
  have := hd v
  omega

lemma extend_connected {s t : Finset V} (hc : (H.induce (s : Set V)).Connected)
    (hst : s ⊆ t) (ht : t ⊆ hood H s) : (H.induce (t : Set V)).Connected := by
  classical
  have go (r : Finset V) (hr : r ⊆ hood H s) :
      (H.induce (↑(s ∪ r) : Set V)).Connected := by
    induction r using Finset.induction_on with
    | empty => rw [Finset.union_empty]; exact hc
    | @insert w r _ ih =>
      have hprev := ih (Finset.Subset.trans (Finset.subset_insert w r) hr)
      rw [Finset.union_insert]
      rcases mem_hood.mp (hr (Finset.mem_insert_self w r)) with hw | ⟨v, hv, hvw⟩
      · rwa [Finset.insert_eq_of_mem (Finset.mem_union_left _ hw)]
      · exact add_neighbor hprev (Finset.mem_union_left _ hv) hvw
  have final := go t ht
  rw [Finset.union_eq_right.mpr hst] at final
  exact final

lemma cut_edge (hc : H.Connected) {r : Finset V} (hr : r.Nonempty)
    {v : V} (hv : v ∉ r) : ∃ y ∈ r, ∃ z ∉ r, H.Adj y z := by
  classical
  by_contra! hn
  have stay {a b : V} (p : H.Walk a b) : a ∈ r → b ∈ r := by
    induction p with
    | nil => exact id
    | cons e _ ih =>
      intro ha
      apply ih
      by_contra hb
      exact hn _ ha _ hb e
  obtain ⟨u, hu⟩ := hr
  obtain ⟨p⟩ := hc u v
  exact hv (stay p hu)

/-- Three new vertices on a path can bring five new vertices into the closed neighborhood. -/
lemma find_seed (hc : H.Connected) (hd : ∀ v, 4 ≤ (H.neighborSet v).ncard) :
    ∃ a : Finset V, (H.induce (a : Set V)).Connected ∧
      5 * a.card ≤ 3 * (hood H a).card ∧ ∀ v, v ∈ hood H (hood H a) := by
  classical
  let good (a : Finset V) := (H.induce (a : Set V)).Connected ∧ 5*a.card ≤ 3*(hood H a).card
  let family := Finset.univ.filter good
  have member (a : Finset V) : a ∈ family ↔ good a := by simp [family]
  obtain ⟨u⟩ := hc.nonempty
  have one : good {u} := by
    refine ⟨by rw [Finset.coe_singleton]; exact singleton_connected u, ?_⟩
    have := five_neighbors hd u
    simp only [Finset.card_singleton]
    omega
  obtain ⟨a, ha, hmax⟩ := family.exists_max_image Finset.card ⟨{u}, (member _).mpr one⟩
  obtain ⟨hconn, hsize⟩ := (member _).mp ha
  refine ⟨a, hconn, hsize, ?_⟩
  intro w
  by_contra hw
  obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
  obtain ⟨y, hy, z, hz, hyz⟩ := cut_edge hc
    ⟨v, self_hood _ (self_hood a hv)⟩ hw
  have hyout : y ∉ hood H a := fun h => hz (mem_hood.mpr (.inr ⟨y, h, hyz⟩))
  obtain ⟨x, hx, hxy⟩ := (mem_hood.mp hy).resolve_left hyout
  have hxout : x ∉ a := fun h => hyout (mem_hood.mpr (.inr ⟨x, h, hxy⟩))
  obtain ⟨b, hb, hbx⟩ := (mem_hood.mp hx).resolve_left hxout
  let t := insert z (insert y (insert x a))
  have hat : a ⊆ t := by intro i hi; simp [t, hi]
  have hzt : z ∈ t := by simp [t]
  have hza : z ∉ a := fun h => hz (self_hood _ (self_hood a h))
  have htconn : (H.induce (t : Set V)).Connected :=
    add_neighbor (add_neighbor (add_neighbor hconn hb hbx) (Finset.mem_insert_self ..) hxy)
      (Finset.mem_insert_self ..) hyz
  have hdis : Disjoint (hood H a) (hood H {z}) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rcases mem_hood.mp hj with hj | ⟨j, hj, hji⟩
    · have : i = z := Finset.mem_singleton.mp hj
      exact hz (this ▸ self_hood _ hi)
    · obtain rfl := Finset.mem_singleton.mp hj
      exact hz (mem_hood.mpr (.inr ⟨i, hi, hji.symm⟩))
  have hsub : hood H a ∪ hood H {z} ⊆ hood H t :=
    Finset.union_subset (hood_mono hat) (hood_mono (Finset.singleton_subset_iff.mpr hzt))
  have hgrowth := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hgrowth
  have hcost : t.card ≤ a.card + 3 := by
    have h₁ := Finset.card_insert_le x a
    have h₂ := Finset.card_insert_le y (insert x a)
    have h₃ := Finset.card_insert_le z (insert y (insert x a))
    dsimp [t]
    omega
  have hlarge := five_neighbors hd z
  have htgood : good t := ⟨htconn, by omega⟩
  have hgt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hat, fun he => hza (he ▸ hzt)⟩)
  exact (Nat.not_lt_of_ge (hmax t ((member t).mpr htgood))) hgt

/-- Connect each remaining vertex to the seed through one intermediate neighbor. -/
lemma dominating_core [DecidableEq V] (hc : H.Connected) (hd : ∀ v, 4 ≤ (H.neighborSet v).ncard) :
    ∃ s : Finset V, (H.induce (s : Set V)).Connected ∧ (∀ v, v ∈ hood H s) ∧
      2 * Fintype.card V ≤ 7 * sᶜ.card := by
  classical
  obtain ⟨a, hconn, hsize, hall⟩ := find_seed hc hd
  let u := hood H a
  let c := uᶜ
  have choose_link (v : V) : ∃ x : V, v ∈ c → x ∈ u ∧ H.Adj x v := by
    by_cases hv : v ∈ u
    · exact ⟨v, fun h => False.elim (Finset.mem_compl.mp h hv)⟩
    · obtain ⟨x, hx, he⟩ := (mem_hood.mp (hall v)).resolve_left hv
      exact ⟨x, fun _ => ⟨hx, he⟩⟩
  choose f hf using choose_link
  let s := a ∪ c.image f
  have has : a ⊆ s := Finset.subset_union_left
  have hsu : s ⊆ u := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact self_hood a hv
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact (hf b hb).1
  refine ⟨s, extend_connected hconn has hsu, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ u
    · exact hood_mono has hv
    · have hvc : v ∈ c := Finset.mem_compl.mpr hv
      exact mem_hood.mpr (.inr ⟨f v, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvc),
        (hf v hvc).2⟩)
  · have h₁ : s.card ≤ u.card := Finset.card_le_card hsu
    have h₂ : s.card ≤ a.card + c.card :=
      (Finset.card_union_le a (c.image f)).trans (Nat.add_le_add_left Finset.card_image_le _)
    have h₃ : c.card + u.card = Fintype.card V := Finset.card_compl_add_card u
    have h₄ := Finset.card_compl_add_card s
    change 5 * a.card ≤ 3 * u.card at hsize
    omega

/-- Every vertex has a neighbor on the opposite side of this partition. -/
lemma crossing_partition (G : SimpleGraph V) (hd : ∀ v, 2 ≤ (G.neighborSet v).ncard) :
    ∃ i : Finset V, (∀ v ∈ i, ∃ w ∉ i, G.Adj w v) ∧
      ∀ v ∉ i, ∃ w ∈ i, G.Adj w v := by
  classical
  obtain ⟨i, hi⟩ := G.maximumIndepSet_exists
  have hind := G.isIndepSet_iff.mp hi.isIndepSet
  refine ⟨i, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw⟩ := Set.ncard_pos (Set.toFinite (G.neighborSet v)) |>.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (hd v))
    have he : G.Adj v w := hw
    exact ⟨w, fun h => hind hv h he.ne he, he.symm⟩
  · intro v hv
    by_contra! hn
    have hnew : G.IsIndepSet (↑(insert v i) : Set V) := by
      rw [Finset.coe_insert, G.isIndepSet_iff]
      apply hind.insert
      intro b hb _
      exact ⟨fun e => hn b hb e.symm, hn b hb⟩
    have hcard := hi.maximum (insert v i) hnew
    rw [Finset.card_insert_of_notMem hv] at hcard
    omega

lemma omit_color [DecidableEq V] (G : SimpleGraph V) {s w : Finset V}
    (hc : (H.induce (s : Set V)).Connected) (hall : ∀ v, v ∈ hood H s)
    (hw : w ⊆ sᶜ) (hcross : ∀ v ∈ w, ∃ u ∉ w, G.Adj u v)
    (hsize : Fintype.card V ≤ 7 * w.card) :
    ∃ t : Set V, (H.induce t).Connected ∧
      (1/7 : ℝ) * Fintype.card V ≤ ({v | v ∉ t ∧ ∃ u ∈ t, G.Adj u v} : Set V).ncard := by
  classical
  let t := wᶜ
  have hst : s ⊆ t := fun v hv => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp (hw h) hv
  refine ⟨(t : Set V), extend_connected hc hst (fun v _ => hall v), ?_⟩
  have he : {v | v ∉ (t : Set V) ∧ ∃ u ∈ (t : Set V), G.Adj u v} = (w : Set V) := by
    ext v
    change (v ∉ t ∧ ∃ u ∈ t, G.Adj u v) ↔ v ∈ w
    constructor
    · intro h
      by_contra hv
      exact h.1 (Finset.mem_compl.mpr hv)
    · intro hv
      obtain ⟨u, hu, he⟩ := hcross v hv
      exact ⟨fun h => Finset.mem_compl.mp h hv, u, Finset.mem_compl.mpr hu, he⟩
  rw [he, Set.ncard_coe_finset]
  have hn : (Fintype.card V : ℝ) ≤ 7 * (w.card : ℝ) := by exact_mod_cast hsize
  linarith

end OMA.Boundary370527

open OMA.Boundary370527 in
theorem OMA.solution : type_of% @OMA.S_mo_370527.main := by
  classical
  refine ⟨1/7, by norm_num, ?_⟩
  intro V _ G H hGH hG hdG hdH
  obtain ⟨s, hconn, hall, hsize⟩ := dominating_core (hG.mono hGH) hdH
  obtain ⟨i, hred, hblue⟩ := crossing_partition G hdG
  let r := sᶜ ∩ i
  let b := sᶜ \ i
  have hparts : b.card + r.card = sᶜ.card := Finset.card_sdiff_add_card_inter _ _
  by_cases h : b.card ≤ r.card
  · apply omit_color G hconn hall (w := r) Finset.inter_subset_left _ (by omega)
    intro v hv
    obtain ⟨u, hu, huv⟩ := hred v (Finset.mem_inter.mp hv).2
    exact ⟨u, fun h => hu (Finset.mem_inter.mp h).2, huv⟩
  · apply omit_color G hconn hall (w := b) Finset.sdiff_subset _ (by omega)
    intro v hv
    obtain ⟨u, hu, huv⟩ := hblue v (Finset.mem_sdiff.mp hv).2
    exact ⟨u, fun h => (Finset.mem_sdiff.mp h).2 hu, huv⟩
