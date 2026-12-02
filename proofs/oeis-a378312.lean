import OMAStatements.S_oeis_a378312
import Mathlib


namespace A378312
open SimpleGraph OMA.S_oeis_a378312

section generic
variable {V W : Type*}

/-- the property counted by cyclicCutCount -/
def Cyc (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).Connected ∧ (G.induce Sᶜ).Connected ∧
    ¬ (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).IsAcyclic

lemma cyclicCutCount_eq (G : SimpleGraph V) : cyclicCutCount G = {S | Cyc G S}.ncard / 2 := rfl

/-- an isomorphism restricts to the induced graphs on a set and its image -/
noncomputable def isoInduce {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (S : Set V) :
    G.induce S ≃g H.induce (φ '' S) where
  toEquiv := Equiv.Set.image φ S φ.injective
  map_rel_iff' := by
    intro a b
    simp only [comap_adj, Function.Embedding.coe_subtype, Equiv.Set.image_apply]
    exact φ.map_adj_iff

lemma cyc_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (S : Set V) :
    Cyc G S ↔ Cyc H (φ '' S) := by
  have hc : φ '' Sᶜ = (φ '' S)ᶜ := Set.image_compl_eq φ.toEquiv.bijective
  unfold Cyc
  rw [← hc, (isoInduce φ S).connected_iff, (isoInduce φ Sᶜ).connected_iff,
    (isoInduce φ S).isAcyclic_iff, (isoInduce φ Sᶜ).isAcyclic_iff]

lemma cyclicCutCount_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    cyclicCutCount G = cyclicCutCount H := by
  rw [cyclicCutCount_eq, cyclicCutCount_eq]
  congr 1
  have : {S | Cyc H S} = (fun S => φ '' S) '' {S | Cyc G S} := by
    ext T
    constructor
    · intro hT
      refine ⟨φ.symm '' T, ?_, ?_⟩
      · show Cyc G (φ.symm '' T)
        rw [cyc_iso φ]
        have : φ '' (φ.symm '' T) = T := by
          rw [Set.image_image]
          simp
        rw [this]; exact hT
      · show φ '' (φ.symm '' T) = T
        rw [Set.image_image]
        simp
    · rintro ⟨S, hS, rfl⟩
      exact (cyc_iso φ S).1 hS
  rw [this, Set.ncard_image_of_injective _ (Set.image_injective.mpr φ.injective)]

/-- for a connected finite graph, having a cycle means at least as many edges as vertices -/
lemma not_acyclic_iff [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    ¬ G.IsAcyclic ↔ Nat.card V ≤ Nat.card G.edgeSet := by
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  have h2 := isTree_iff_connected_and_card (G := G)
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    exact h (h2.2 ⟨hG, by omega⟩).isAcyclic
  · intro hle hac
    have := (h2.1 ⟨hG, hac⟩).2
    omega

/-- ordered adjacent pairs inside a set -/
def Darts (G : SimpleGraph V) (S : Set V) : Type _ :=
  {p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2}

def dartEquiv (G : SimpleGraph V) (S : Set V) : (G.induce S).Dart ≃ Darts G S where
  toFun d := ⟨(d.fst.1, d.snd.1), d.fst.2, d.snd.2, d.adj⟩
  invFun p := ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩), p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma two_mul_card_edgeSet [Finite V] (G : SimpleGraph V) :
    2 * Nat.card G.edgeSet = Nat.card G.Dart := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, dart_card_eq_twice_card_edges,
    edgeFinset_card]

/-- cyclicity criterion for a connected induced subgraph, via ordered pairs -/
lemma not_acyclic_induce_iff [Finite V] {G : SimpleGraph V} {S : Set V}
    (hG : (G.induce S).Connected) :
    ¬ (G.induce S).IsAcyclic ↔ 2 * S.ncard ≤ Nat.card (Darts G S) := by
  rw [not_acyclic_iff hG, ← Nat.card_congr (dartEquiv G S), ← two_mul_card_edgeSet,
    Nat.card_coe_set_eq]
  omega

end generic

section zmodlemmas

lemma zmod_eq_add_one_iff {m : ℕ} [NeZero m] (hm : 1 < m) (x y : ZMod m) :
    y = x + 1 ↔ (x.val + 1 < m ∧ y.val = x.val + 1) ∨ (x.val + 1 = m ∧ y.val = 0) := by
  have hx := x.val_lt
  have hy := y.val_lt
  have h1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
  rw [← (ZMod.val_injective m).eq_iff, ZMod.val_add, h1]
  rcases Nat.lt_or_ge (x.val + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h' : x.val + 1 = m := by omega
    rw [h', Nat.mod_self]; omega

lemma zmod_eq_add_iff {m k : ℕ} [NeZero m] (hk : k < m) (x y : ZMod m) :
    y = x + (k : ZMod m) ↔ (x.val + k < m ∧ y.val = x.val + k) ∨ (m ≤ x.val + k ∧ y.val + m = x.val + k) := by
  have hx := x.val_lt
  have hy := y.val_lt
  have h1 : ((k : ℕ) : ZMod m).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  rw [← (ZMod.val_injective m).eq_iff, ZMod.val_add, h1]
  rcases Nat.lt_or_ge (x.val + k) m with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h2 : (x.val + k) % m = x.val + k - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [h2]; omega

lemma zmod_eq_iff_val {m : ℕ} [NeZero m] (x y : ZMod m) : x = y ↔ x.val = y.val :=
  (ZMod.val_injective m).eq_iff.symm

end zmodlemmas

section ladder
variable {n : ℕ}

/-- ladder relation; with c = some k the gap entering column k is twisted -/
def R (c : Option (ZMod n)) (a b : ZMod n × Fin 2) : Prop :=
  (b.1 = a.1 + 1 ∧ (c = some b.1 → b.2 ≠ a.2) ∧ (c ≠ some b.1 → b.2 = a.2)) ∨
    (b.1 = a.1 ∧ b.2 ≠ a.2)

def tw (c : Option (ZMod n)) : SimpleGraph (ZMod n × Fin 2) := SimpleGraph.fromRel (R c)

lemma tw_adj (c : Option (ZMod n)) (a b : ZMod n × Fin 2) :
    (tw c).Adj a b ↔ a ≠ b ∧ (R c a b ∨ R c b a) := by
  simp [tw]

lemma prism_eq : prism n = tw none := by
  ext a b
  simp only [prism, tw, R, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl ⟨h2, by simp, fun _ => h1⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h2, by simp, fun _ => h1⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    rcases h with (⟨h1, -, h3⟩ | ⟨h1, h2⟩) | (⟨h1, -, h3⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl ⟨h3 (by simp), h1⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h3 (by simp), h1⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

end ladder

section moeb
variable {n : ℕ}

def toM (n : ℕ) (v : ZMod n × Fin 2) : ZMod (2 * n) :=
  ((v.1.val + n * v.2.val : ℕ) : ZMod (2 * n))

def ofM (n : ℕ) (x : ZMod (2 * n)) : ZMod n × Fin 2 :=
  ((x.val : ZMod n), if x.val < n then 0 else 1)

lemma val_toM [NeZero n] (v : ZMod n × Fin 2) : (toM n v).val = v.1.val + n * v.2.val := by
  obtain ⟨j, r⟩ := v
  have hj := j.val_lt
  rw [toM, ZMod.val_natCast, Nat.mod_eq_of_lt]
  fin_cases r <;> simp <;> omega

lemma ofM_toM (hn : 3 ≤ n) (v : ZMod n × Fin 2) : ofM n (toM n v) = v := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨j, r⟩ := v
  have hj := j.val_lt
  rw [ofM, val_toM]
  fin_cases r
  · simp [ZMod.natCast_zmod_val, hj]
  · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, mul_one, Prod.mk.injEq]
    refine ⟨?_, by simp⟩
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

lemma toM_ofM (hn : 3 ≤ n) (x : ZMod (2 * n)) : toM n (ofM n x) = x := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  have hx := x.val_lt
  rw [zmod_eq_iff_val, val_toM, ofM]
  simp only [ZMod.val_natCast]
  split_ifs with h
  · simp [Nat.mod_eq_of_lt h]
  · have h2 : x.val % n = x.val - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [h2]; omega

def equivM (hn : 3 ≤ n) : ZMod n × Fin 2 ≃ ZMod (2 * n) where
  toFun := toM n
  invFun := ofM n
  left_inv := ofM_toM hn
  right_inv := toM_ofM hn

lemma moebius_adj_iff (hn : 3 ≤ n) (a b : ZMod n × Fin 2) :
    (tw (some (0 : ZMod n))).Adj a b ↔ (moebius n).Adj (toM n a) (toM n b) := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨j, r⟩ := a
  obtain ⟨j', r'⟩ := b
  have hj := j.val_lt
  have hj' := j'.val_lt
  rw [tw_adj, moebius, SimpleGraph.fromRel_adj]
  simp only [R, ne_eq, Prod.mk.injEq, Option.some.injEq]
  simp only [zmod_eq_add_one_iff (by omega : 1 < n), zmod_eq_add_one_iff (by omega : 1 < 2 * n),
    zmod_eq_add_iff (by omega : n < 2 * n)]
  simp only [zmod_eq_iff_val, val_toM, ZMod.val_zero]
  fin_cases r <;> fin_cases r' <;> simp <;> simp only [← ZMod.val_eq_zero] at * <;> omega

def isoM (hn : 3 ≤ n) : tw (some (0 : ZMod n)) ≃g moebius n where
  toEquiv := equivM hn
  map_rel_iff' := by
    intro a b
    exact (moebius_adj_iff hn a b).symm

/-- flipping the rows of the columns before c moves the twist from column 0 to column c -/
def flipAt (c : ZMod n) (v : ZMod n × Fin 2) : ZMod n × Fin 2 :=
  (v.1, if v.1.val < c.val then v.2 + 1 else v.2)

lemma flipAt_flipAt (c : ZMod n) (v : ZMod n × Fin 2) : flipAt c (flipAt c v) = v := by
  obtain ⟨j, r⟩ := v
  simp only [flipAt]
  split_ifs <;> fin_cases r <;> rfl

def flipEquiv (c : ZMod n) : ZMod n × Fin 2 ≃ ZMod n × Fin 2 where
  toFun := flipAt c
  invFun := flipAt c
  left_inv := flipAt_flipAt c
  right_inv := flipAt_flipAt c

lemma flip_adj_iff (hn : 3 ≤ n) (c : ZMod n) (a b : ZMod n × Fin 2) :
    (tw (some c)).Adj (flipAt c a) (flipAt c b) ↔ (tw (some (0 : ZMod n))).Adj a b := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨j, r⟩ := a
  obtain ⟨j', r'⟩ := b
  have hj := j.val_lt
  have hj' := j'.val_lt
  have hc := c.val_lt
  rw [tw_adj, tw_adj]
  simp only [flipAt, R, ne_eq, Prod.mk.injEq, Option.some.injEq]
  simp only [zmod_eq_add_one_iff (by omega : 1 < n)]
  simp only [zmod_eq_iff_val, ZMod.val_zero]
  split_ifs <;> fin_cases r <;> fin_cases r' <;> simp <;> simp only [← ZMod.val_eq_zero] at * <;> omega

def isoFlip (hn : 3 ≤ n) (c : ZMod n) : tw (some (0 : ZMod n)) ≃g tw (some c) where
  toEquiv := flipEquiv c
  map_rel_iff' := by
    intro a b
    exact flip_adj_iff hn c a b

end moeb

section slide
variable {n : ℕ}

lemma reach_mono {U : Type*} {H1 H2 : SimpleGraph U} (h : ∀ x y, H1.Adj x y → H2.Reachable x y)
    {x y : U} (hxy : H1.Reachable x y) : H2.Reachable x y := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

lemma conn_mono {U : Type*} {H1 H2 : SimpleGraph U} (h : ∀ x y, H1.Adj x y → H2.Reachable x y)
    (hc : H1.Connected) : H2.Connected :=
  (connected_iff _).2 ⟨fun x y => reach_mono h (hc.preconnected x y), hc.nonempty⟩

lemma R_some (c : ZMod n) (a b : ZMod n × Fin 2) :
    R (some c) a b ↔ (b.1 = a.1 + 1 ∧ b.1 = c ∧ b.2 ≠ a.2) ∨
      (b.1 = a.1 + 1 ∧ b.1 ≠ c ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 ≠ a.2) := by
  unfold R
  by_cases h : b.1 = c
  · subst h; simp
  · have h' : ¬ (c = b.1) := fun e => h e.symm
    simp [h, h', Option.some_inj]

lemma R_none (a b : ZMod n × Fin 2) :
    R none a b ↔ (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 ≠ a.2) := by
  simp [R]

lemma fin2_ne_iff (x y : Fin 2) : x ≠ y ↔ x = y + 1 := by
  fin_cases x <;> fin_cases y <;> decide

lemma fin2_succ_ne (x : Fin 2) : x + 1 ≠ x := by fin_cases x <;> decide

lemma fin2_ne_succ (x : Fin 2) : x ≠ x + 1 := by fin_cases x <;> decide

lemma col_ne_of_out {c : ZMod n} {X : Set (ZMod n × Fin 2)} (h0 : (c, 0) ∉ X) (h1 : (c, 1) ∉ X)
    {a : ZMod n × Fin 2} (ha : a ∈ X) : a.1 ≠ c := by
  obtain ⟨j, r⟩ := a
  rintro rfl
  fin_cases r
  · exact h0 ha
  · exact h1 ha

lemma induce_eq_of_out (c : ZMod n) (X : Set (ZMod n × Fin 2)) (h0 : (c, 0) ∉ X) (h1 : (c, 1) ∉ X) :
    (tw (some c)).induce X = (tw none).induce X := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [comap_adj, Function.Embedding.coe_subtype, tw_adj, R_some, R_none]
  have hac := col_ne_of_out h0 h1 ha
  have hbc := col_ne_of_out h0 h1 hb
  simp only [hac, hbc, false_and, false_or, ne_eq, not_false_eq_true, true_and, and_false, or_false]

lemma succ_facts (hn : 3 ≤ n) (x y : ZMod n) (h : y = x + 1) : y ≠ x ∧ x ≠ y + 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have hx := x.val_lt
  have hy := y.val_lt
  rw [zmod_eq_add_one_iff (by omega)] at h
  constructor
  · intro e; rw [zmod_eq_iff_val] at e; omega
  · intro e; rw [zmod_eq_add_one_iff (by omega)] at e; omega

lemma ne_of_col_succ (hn : 3 ≤ n) {a : ZMod n × Fin 2} {c : ZMod n} (ec : c = a.1 + 1) (r : Fin 2) :
    a ≠ (c, r) := by
  intro e
  have h : a.1 = c := by rw [e]
  exact (succ_facts hn a.1 c ec).1 h.symm

/-- tw none adjacency for the two kinds of edges -/
lemma none_rail {a b : ZMod n × Fin 2} (hne : a ≠ b) (h1 : b.1 = a.1 + 1) (h2 : b.2 = a.2) :
    (tw none).Adj a b := by
  rw [tw_adj]; exact ⟨hne, Or.inl ((R_none a b).2 (Or.inl ⟨h1, h2⟩))⟩

lemma rung_adj (c : Option (ZMod n)) {a b : ZMod n × Fin 2} (h1 : b.1 = a.1) (h2 : b.2 ≠ a.2) :
    (tw c).Adj a b := by
  have hne : a ≠ b := by rintro rfl; exact h2 rfl
  rw [tw_adj]
  refine ⟨hne, Or.inl ?_⟩
  unfold R; exact Or.inr ⟨h1, h2⟩

lemma some_rail_tw {c : ZMod n} {a b : ZMod n × Fin 2} (hne : a ≠ b) (h1 : b.1 = a.1 + 1)
    (hc : b.1 = c) (h2 : b.2 ≠ a.2) : (tw (some c)).Adj a b := by
  rw [tw_adj]; exact ⟨hne, Or.inl ((R_some c a b).2 (Or.inl ⟨h1, hc, h2⟩))⟩

lemma some_rail_un {c : ZMod n} {a b : ZMod n × Fin 2} (hne : a ≠ b) (h1 : b.1 = a.1 + 1)
    (hc : b.1 ≠ c) (h2 : b.2 = a.2) : (tw (some c)).Adj a b := by
  rw [tw_adj]; exact ⟨hne, Or.inl ((R_some c a b).2 (Or.inr (Or.inl ⟨h1, hc, h2⟩)))⟩

/-- an edge of the twisted graph inside X is a path of length at most two in the prism -/
lemma reach_some_to_none (hn : 3 ≤ n) (c : ZMod n) (X : Set (ZMod n × Fin 2))
    (h0 : (c, 0) ∈ X) (h1 : (c, 1) ∈ X) (x y : X) (hxy : ((tw (some c)).induce X).Adj x y) :
    ((tw none).induce X).Reachable x y := by
  obtain ⟨a, ha⟩ := x
  obtain ⟨b, hb⟩ := y
  have hcol : ∀ r : Fin 2, (c, r) ∈ X := fun r => by fin_cases r <;> assumption
  simp only [comap_adj, Function.Embedding.coe_subtype, tw_adj, R_some] at hxy
  obtain ⟨hne, hR | hR⟩ := hxy
  · rcases hR with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2⟩
    · -- twisted rail a -> b with b in column c: a - (c, a.2) - b
      have hm : ((c, a.2) : ZMod n × Fin 2) ∈ X := hcol _
      have s1 : (tw none).Adj a (c, a.2) := by
        exact none_rail (ne_of_col_succ hn (e2 ▸ e1) _) (by rw [← e2, e1]) rfl
      have s2 : (tw none).Adj (c, a.2) b := by
        refine rung_adj none (by simp [e2]) ?_
        simpa using e3
      exact (Adj.reachable (G := (tw none).induce X) (u := ⟨a, ha⟩) (v := ⟨(c, a.2), hm⟩) s1).trans
        (Adj.reachable (G := (tw none).induce X) (u := ⟨(c, a.2), hm⟩) (v := ⟨b, hb⟩) s2)
    · exact Adj.reachable (G := (tw none).induce X) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)
        (none_rail hne e1 e3)
    · exact Adj.reachable (G := (tw none).induce X) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)
        (rung_adj none e1 e2)
  · rcases hR with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2⟩
    · -- twisted rail b -> a with a in column c: a - (c, b.2) - b
      have hm : ((c, b.2) : ZMod n × Fin 2) ∈ X := hcol _
      have s1 : (tw none).Adj a (c, b.2) := by
        refine rung_adj none (by simp [e2]) ?_
        exact fun e => e3 e.symm
      have s2 : (tw none).Adj (c, b.2) b := by
        have : (tw none).Adj b (c, b.2) := by
          exact none_rail (ne_of_col_succ hn (e2 ▸ e1) _) (by rw [← e2, e1]) rfl
        exact this.symm
      exact (Adj.reachable (G := (tw none).induce X) (u := ⟨a, ha⟩) (v := ⟨(c, b.2), hm⟩) s1).trans
        (Adj.reachable (G := (tw none).induce X) (u := ⟨(c, b.2), hm⟩) (v := ⟨b, hb⟩) s2)
    · exact (Adj.reachable (G := (tw none).induce X) (u := ⟨b, hb⟩) (v := ⟨a, ha⟩)
        (none_rail (Ne.symm hne) e1 e3)).symm
    · exact (Adj.reachable (G := (tw none).induce X) (u := ⟨b, hb⟩) (v := ⟨a, ha⟩)
        (rung_adj none e1 e2)).symm

/-- an edge of the prism inside X is a path of length at most two in the twisted graph -/
lemma reach_none_to_some (hn : 3 ≤ n) (c : ZMod n) (X : Set (ZMod n × Fin 2))
    (h0 : (c, 0) ∈ X) (h1 : (c, 1) ∈ X) (x y : X) (hxy : ((tw none).induce X).Adj x y) :
    ((tw (some c)).induce X).Reachable x y := by
  obtain ⟨a, ha⟩ := x
  obtain ⟨b, hb⟩ := y
  have hcol : ∀ r : Fin 2, (c, r) ∈ X := fun r => by fin_cases r <;> assumption
  simp only [comap_adj, Function.Embedding.coe_subtype, tw_adj, R_none] at hxy
  obtain ⟨hne, hR | hR⟩ := hxy
  · rcases hR with ⟨e1, e3⟩ | ⟨e1, e2⟩
    · by_cases e2 : b.1 = c
      · -- untwisted rail into column c: a - (c, a.2 + 1) - b
        have hm : ((c, a.2 + 1) : ZMod n × Fin 2) ∈ X := hcol _
        have s1 : (tw (some c)).Adj a (c, a.2 + 1) := by
          exact some_rail_tw (ne_of_col_succ hn (e2 ▸ e1) _) (by rw [← e2, e1]) rfl
            (fin2_succ_ne _)
        have s2 : (tw (some c)).Adj (c, a.2 + 1) b := by
          refine rung_adj _ (by simp [e2]) ?_
          rw [e3]; exact fin2_ne_succ _
        exact (Adj.reachable (G := (tw (some c)).induce X) (u := ⟨a, ha⟩)
          (v := ⟨(c, a.2 + 1), hm⟩) s1).trans
          (Adj.reachable (G := (tw (some c)).induce X) (u := ⟨(c, a.2 + 1), hm⟩)
          (v := ⟨b, hb⟩) s2)
      · exact Adj.reachable (G := (tw (some c)).induce X) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)
          (some_rail_un hne e1 e2 e3)
    · exact Adj.reachable (G := (tw (some c)).induce X) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)
        (rung_adj _ e1 e2)
  · rcases hR with ⟨e1, e3⟩ | ⟨e1, e2⟩
    · by_cases e2 : a.1 = c
      · have hm : ((c, b.2 + 1) : ZMod n × Fin 2) ∈ X := hcol _
        have s2 : (tw (some c)).Adj b (c, b.2 + 1) := by
          exact some_rail_tw (ne_of_col_succ hn (e2 ▸ e1) _) (by rw [← e2, e1]) rfl
            (fin2_succ_ne _)
        have s1 : (tw (some c)).Adj a (c, b.2 + 1) := by
          refine rung_adj _ (by simp [e2]) ?_
          rw [← e3]; exact fin2_succ_ne _
        exact (Adj.reachable (G := (tw (some c)).induce X) (u := ⟨a, ha⟩)
          (v := ⟨(c, b.2 + 1), hm⟩) s1).trans
          (Adj.reachable (G := (tw (some c)).induce X) (u := ⟨(c, b.2 + 1), hm⟩)
          (v := ⟨b, hb⟩) s2.symm)
      · exact (Adj.reachable (G := (tw (some c)).induce X) (u := ⟨b, hb⟩) (v := ⟨a, ha⟩)
          (some_rail_un (Ne.symm hne) e1 e2 e3)).symm
    · exact (Adj.reachable (G := (tw (some c)).induce X) (u := ⟨b, hb⟩) (v := ⟨a, ha⟩)
        (rung_adj _ e1 e2)).symm

end slide

section slide2
variable {n : ℕ}

lemma adj_iff_of_out (c : ZMod n) {X : Set (ZMod n × Fin 2)} (h0 : (c, 0) ∉ X) (h1 : (c, 1) ∉ X)
    {a b : ZMod n × Fin 2} (ha : a ∈ X) (hb : b ∈ X) :
    (tw (some c)).Adj a b ↔ (tw none).Adj a b := by
  have := congrArg (fun G : SimpleGraph X => G.Adj ⟨a, ha⟩ ⟨b, hb⟩) (induce_eq_of_out c X h0 h1)
  simpa using this

def tau (c : ZMod n) (p : (ZMod n × Fin 2) × (ZMod n × Fin 2)) : (ZMod n × Fin 2) × (ZMod n × Fin 2) :=
  if p.1.1 + 1 = c ∧ p.2.1 = c then (p.1, (p.2.1, p.2.2 + 1))
  else if p.2.1 + 1 = c ∧ p.1.1 = c then ((p.1.1, p.1.2 + 1), p.2)
  else p

lemma fin2_add_add (x : Fin 2) : x + 1 + 1 = x := by fin_cases x <;> decide

lemma tau_tau (hn : 3 ≤ n) (c : ZMod n) (p : (ZMod n × Fin 2) × (ZMod n × Fin 2)) :
    tau c (tau c p) = p := by
  obtain ⟨⟨j, r⟩, ⟨j', r'⟩⟩ := p
  have f1 : ∀ x : ZMod n, ¬ (x + 1 = x) := fun x => (succ_facts hn x (x + 1) rfl).1
  by_cases h1 : j + 1 = c ∧ j' = c
  · obtain ⟨e1, e2⟩ := h1
    subst e1 e2
    simp [tau, fin2_add_add]
  · by_cases h2 : j' + 1 = c ∧ j = c
    · obtain ⟨e1, e2⟩ := h2
      subst e1 e2
      simp [tau, fin2_add_add, f1]
    · simp only [tau, h1, h2, if_false]

lemma tau_adj (hn : 3 ≤ n) (c : ZMod n) (p : (ZMod n × Fin 2) × (ZMod n × Fin 2)) :
    (tw (some c)).Adj p.1 p.2 ↔ (tw none).Adj (tau c p).1 (tau c p).2 := by
  obtain ⟨⟨j, r⟩, ⟨j', r'⟩⟩ := p
  unfold tau
  by_cases h1 : j + 1 = c ∧ j' = c
  · obtain ⟨e1, e2⟩ := h1
    subst e2
    have f := succ_facts hn j (j + 1) rfl
    simp only [e1, and_self, if_true, tw_adj, R_some, R_none, ne_eq, Prod.mk.injEq]
    rw [← e1]
    have g1 : ¬ (j + 1 = j) := f.1
    have g1' : ¬ (j = j + 1) := fun h => f.1 h.symm
    have g2 : ¬ (j = j + 1 + 1) := f.2
    have g2' : ¬ (j + 1 + 1 = j) := fun h => f.2 h.symm
    fin_cases r <;> fin_cases r' <;> simp [g1, g1', g2, g2']
  · by_cases h2 : j' + 1 = c ∧ j = c
    · obtain ⟨e1, e2⟩ := h2
      subst e2
      have f := succ_facts hn j' (j' + 1) rfl
      have h1' : ¬ (j' + 1 + 1 = j' + 1 ∧ j' = j' + 1) := fun h => f.1 h.2.symm
      simp only [e1, h1, and_self, if_true, if_false, tw_adj, R_some, R_none, ne_eq, Prod.mk.injEq]
      rw [← e1]
      have g1 : ¬ (j' + 1 = j') := f.1
      have g1' : ¬ (j' = j' + 1) := fun h => f.1 h.symm
      have g2 : ¬ (j' = j' + 1 + 1) := f.2
      have g2' : ¬ (j' + 1 + 1 = j') := fun h => f.2 h.symm
      fin_cases r <;> fin_cases r' <;> simp [g1, g1', g2, g2']
    · simp only [h1, h2, if_false, tw_adj, R_some, R_none]
      constructor
      · rintro ⟨hne, hR⟩
        refine ⟨hne, ?_⟩
        rcases hR with (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2⟩) | (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2⟩)
        · exact absurd ⟨e1 ▸ e2, e2⟩ h1
        · exact Or.inl (Or.inl ⟨e1, e3⟩)
        · exact Or.inl (Or.inr ⟨e1, e2⟩)
        · exact absurd ⟨e1 ▸ e2, e2⟩ h2
        · exact Or.inr (Or.inl ⟨e1, e3⟩)
        · exact Or.inr (Or.inr ⟨e1, e2⟩)
      · rintro ⟨hne, hR⟩
        refine ⟨hne, ?_⟩
        rcases hR with (⟨e1, e3⟩ | ⟨e1, e2⟩) | (⟨e1, e3⟩ | ⟨e1, e2⟩)
        · by_cases e2 : j' = c
          · exact absurd ⟨e1 ▸ e2, e2⟩ h1
          · exact Or.inl (Or.inr (Or.inl ⟨e1, e2, e3⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨e1, e2⟩))
        · by_cases e2 : j = c
          · exact absurd ⟨e1 ▸ e2, e2⟩ h2
          · exact Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨e1, e2⟩))

lemma tau_mem (c : ZMod n) {X : Set (ZMod n × Fin 2)} (hcol : ∀ r : Fin 2, (c, r) ∈ X)
    {p : (ZMod n × Fin 2) × (ZMod n × Fin 2)} (h1 : p.1 ∈ X) (h2 : p.2 ∈ X) :
    (tau c p).1 ∈ X ∧ (tau c p).2 ∈ X := by
  obtain ⟨⟨j, r⟩, ⟨j', r'⟩⟩ := p
  unfold tau
  split_ifs with e1 e2
  · obtain ⟨-, rfl⟩ := e1; exact ⟨h1, hcol _⟩
  · obtain ⟨-, rfl⟩ := e2; exact ⟨hcol _, h2⟩
  · exact ⟨h1, h2⟩

def dartsTau (hn : 3 ≤ n) (c : ZMod n) {X : Set (ZMod n × Fin 2)} (hcol : ∀ r : Fin 2, (c, r) ∈ X) :
    Darts (tw (some c)) X ≃ Darts (tw none) X where
  toFun d := ⟨tau c d.1, (tau_mem c hcol d.2.1 d.2.2.1).1, (tau_mem c hcol d.2.1 d.2.2.1).2,
    (tau_adj hn c d.1).1 d.2.2.2⟩
  invFun d := ⟨tau c d.1, (tau_mem c hcol d.2.1 d.2.2.1).1, (tau_mem c hcol d.2.1 d.2.2.1).2,
    (tau_adj hn c (tau c d.1)).2 (by rw [tau_tau hn]; exact d.2.2.2)⟩
  left_inv d := Subtype.ext (tau_tau hn c d.1)
  right_inv d := Subtype.ext (tau_tau hn c d.1)

def dartsOut (c : ZMod n) {X : Set (ZMod n × Fin 2)} (h0 : (c, 0) ∉ X) (h1 : (c, 1) ∉ X) :
    Darts (tw (some c)) X ≃ Darts (tw none) X :=
  Equiv.subtypeEquivRight (fun p => by
    constructor
    · rintro ⟨a, b, h⟩; exact ⟨a, b, (adj_iff_of_out c h0 h1 a b).1 h⟩
    · rintro ⟨a, b, h⟩; exact ⟨a, b, (adj_iff_of_out c h0 h1 a b).2 h⟩)

/-- one side of a split, with column c entirely inside or entirely outside -/
lemma side_iff (hn : 3 ≤ n) (c : ZMod n) (X : Set (ZMod n × Fin 2))
    (hX : ((c, 0) ∈ X ∧ (c, 1) ∈ X) ∨ ((c, 0) ∉ X ∧ (c, 1) ∉ X)) :
    (((tw (some c)).induce X).Connected ↔ ((tw none).induce X).Connected) ∧
      Nat.card (Darts (tw (some c)) X) = Nat.card (Darts (tw none) X) := by
  rcases hX with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hcol : ∀ r : Fin 2, (c, r) ∈ X := fun r => by fin_cases r <;> assumption
    exact ⟨⟨conn_mono (reach_some_to_none hn c X h0 h1), conn_mono (reach_none_to_some hn c X h0 h1)⟩,
      Nat.card_congr (dartsTau hn c hcol)⟩
  · rw [induce_eq_of_out c X h0 h1]
    exact ⟨Iff.rfl, Nat.card_congr (dartsOut c h0 h1)⟩

lemma cyc_slide (hn : 3 ≤ n) (c : ZMod n) (S : Set (ZMod n × Fin 2))
    (hS : (c, 0) ∈ S ↔ (c, 1) ∈ S) : Cyc (tw (some c)) S ↔ Cyc (tw none) S := by
  haveI : NeZero n := ⟨by omega⟩
  have hS1 : ((c, 0) ∈ S ∧ (c, 1) ∈ S) ∨ ((c, 0) ∉ S ∧ (c, 1) ∉ S) := by tauto
  have hS2 : ((c, 0) ∈ Sᶜ ∧ (c, 1) ∈ Sᶜ) ∨ ((c, 0) ∉ Sᶜ ∧ (c, 1) ∉ Sᶜ) := by
    simp only [Set.mem_compl_iff]; tauto
  obtain ⟨c1, d1⟩ := side_iff hn c S hS1
  obtain ⟨c2, d2⟩ := side_iff hn c Sᶜ hS2
  unfold Cyc
  constructor
  · rintro ⟨k1, k2, k3, k4⟩
    refine ⟨c1.1 k1, c2.1 k2, ?_, ?_⟩
    · rw [not_acyclic_induce_iff (c1.1 k1), ← d1, ← not_acyclic_induce_iff k1]; exact k3
    · rw [not_acyclic_induce_iff (c2.1 k2), ← d2, ← not_acyclic_induce_iff k2]; exact k4
  · rintro ⟨k1, k2, k3, k4⟩
    refine ⟨c1.2 k1, c2.2 k2, ?_, ?_⟩
    · rw [not_acyclic_induce_iff (c1.2 k1), d1, ← not_acyclic_induce_iff k1]; exact k3
    · rw [not_acyclic_induce_iff (c2.2 k2), d2, ← not_acyclic_induce_iff k2]; exact k4

end slide2

section split
variable {n : ℕ}

instance instFiniteDarts {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    Finite (Darts G S) := by
  unfold Darts; infer_instance

def colHom (S : Set (ZMod n × Fin 2)) (j : ZMod n) : Prop := ((j, 0) ∈ S ↔ (j, 1) ∈ S)

def row (r : Fin 2) : Set (ZMod n × Fin 2) := {v | v.2 = r}

open Classical in
noncomputable def sel (S : Set (ZMod n × Fin 2)) (j : ZMod n) : ZMod n × Fin 2 :=
  (j, if (j, 0) ∈ S then 0 else 1)

lemma sel_fst (S : Set (ZMod n × Fin 2)) (j : ZMod n) : (sel S j).1 = j := rfl

lemma sel_mem {S : Set (ZMod n × Fin 2)} (hs : ∀ j, ¬ colHom S j) (j : ZMod n) : sel S j ∈ S := by
  unfold sel
  split_ifs with h
  · exact h
  · have := hs j
    unfold colHom at this
    tauto

lemma fin2_cases (r : Fin 2) : r = 0 ∨ r = 1 := by fin_cases r <;> simp

lemma eq_sel {S : Set (ZMod n × Fin 2)} (hs : ∀ j, ¬ colHom S j) {v : ZMod n × Fin 2} (hv : v ∈ S) :
    v = sel S v.1 := by
  obtain ⟨j, r⟩ := v
  unfold sel
  rcases fin2_cases r with rfl | rfl
  · simp [hv]
  · have h0 : (j, 0) ∉ S := fun h => hs j ⟨fun _ => hv, fun _ => h⟩
    simp [h0]

lemma ncard_split [NeZero n] {S : Set (ZMod n × Fin 2)} (hs : ∀ j, ¬ colHom S j) : S.ncard = n := by
  have e : S = Set.range (sel S) := by
    ext v
    constructor
    · intro hv; exact ⟨v.1, (eq_sel hs hv).symm⟩
    · rintro ⟨j, rfl⟩; exact sel_mem hs j
  have hinj : Function.Injective (sel S) := fun j j' h => by
    have := congrArg Prod.fst h; simpa [sel_fst] using this
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_zmod]

lemma split_adj_cols {S : Set (ZMod n × Fin 2)} (hs : ∀ j, ¬ colHom S j) {c : Option (ZMod n)}
    {a b : ZMod n × Fin 2} (ha : a ∈ S) (hb : b ∈ S) (h : (tw c).Adj a b) :
    b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 := by
  rw [tw_adj] at h
  obtain ⟨hne, hR⟩ := h
  have hsame : b.1 ≠ a.1 := by
    intro e
    apply hne
    rw [eq_sel hs ha, eq_sel hs hb, e]
  unfold R at hR
  rcases hR with (⟨e, -⟩ | ⟨e1, -⟩) | (⟨e, -⟩ | ⟨e1, -⟩)
  · exact Or.inl e
  · exact absurd e1 hsame
  · exact Or.inr e
  · exact absurd e1.symm hsame

def dmap (S : Set (ZMod n × Fin 2)) (c : Option (ZMod n)) (d : Darts (tw c) S) :
    ZMod n × Bool :=
  (d.1.1.1, decide (d.1.2.1 = d.1.1.1 + 1))

lemma dmap_inj (hn : 3 ≤ n) {S : Set (ZMod n × Fin 2)} (hs : ∀ j, ¬ colHom S j) (c : Option (ZMod n)) :
    Function.Injective (dmap S c) := by
  rintro ⟨⟨a, b⟩, ha, hb, hab⟩ ⟨⟨a', b'⟩, ha', hb', hab'⟩ h
  dsimp only at ha hb hab ha' hb' hab'
  simp only [dmap, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have ea : a = a' := by rw [eq_sel hs ha, eq_sel hs ha', h1]
  subst ea
  have eb : b.1 = b'.1 := by
    by_cases f : b.1 = a.1 + 1
    · have f' : b'.1 = a.1 + 1 := by
        have := h2; simp only [f, decide_true] at this
        exact of_decide_eq_true this.symm
      rw [f, f']
    · have f' : ¬ b'.1 = a.1 + 1 := by
        have := h2; simp only [f, decide_false] at this
        intro hh; simp [hh] at this
      have g := (split_adj_cols hs ha hb hab).resolve_left f
      have g' := (split_adj_cols hs ha hb' hab').resolve_left f'
      rw [g] at g'
      exact add_right_cancel g'
  have : b = b' := by rw [eq_sel hs hb, eq_sel hs hb', eb]
  subst this
  rfl

lemma card_darts_le (hn : 3 ≤ n) {S : Set (ZMod n × Fin 2)} (hs : ∀ j, ¬ colHom S j)
    (c : Option (ZMod n)) : Nat.card (Darts (tw c) S) ≤ 2 * n := by
  haveI : NeZero n := ⟨by omega⟩
  have := Nat.card_le_card_of_injective _ (dmap_inj hn hs c)
  simpa [Nat.card_prod, Nat.card_zmod, mul_comm] using this

/-- a break between columns j and j+1 costs two ordered pairs -/
lemma card_darts_break (hn : 3 ≤ n) {S : Set (ZMod n × Fin 2)} (hs : ∀ j, ¬ colHom S j)
    (c : Option (ZMod n)) (j : ZMod n) (hb : ¬ (tw c).Adj (sel S j) (sel S (j + 1))) :
    Nat.card (Darts (tw c) S) + 2 ≤ 2 * n := by
  haveI : NeZero n := ⟨by omega⟩
  classical
  let g : Fin 2 → ZMod n × Bool := ![(j, true), (j + 1, false)]
  have hg : Function.Injective g := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [g]
  have hdisj : ∀ d y, dmap S c d ≠ g y := by
    rintro ⟨⟨a, b⟩, ha, hb', hab⟩ y hy
    dsimp only at ha hb' hab
    rcases fin2_cases y with rfl | rfl
    · have hy' : a.1 = j ∧ decide (b.1 = a.1 + 1) = true := by
        simpa [dmap, g] using hy
      obtain ⟨e1, e2⟩ := hy'
      have e2' : b.1 = a.1 + 1 := of_decide_eq_true e2
      apply hb
      have ha' := eq_sel hs ha
      have hb'' := eq_sel hs hb'
      rw [e2', e1] at hb''
      rw [e1] at ha'
      rw [← ha', ← hb'']
      exact hab
    · have hy' : a.1 = j + 1 ∧ decide (b.1 = a.1 + 1) = false := by
        simpa [dmap, g] using hy
      obtain ⟨e1, e2⟩ := hy'
      have e2' : ¬ b.1 = a.1 + 1 := of_decide_eq_false e2
      have g' := (split_adj_cols hs ha hb' hab).resolve_left e2'
      rw [e1] at g'
      have eb : b.1 = j := add_right_cancel g'.symm
      apply hb
      have : (tw c).Adj b a := hab.symm
      have ha' := eq_sel hs ha
      have hb'' := eq_sel hs hb'
      rw [e1] at ha'
      rw [eb] at hb''
      rw [ha', hb''] at this
      exact this
  have hinj := (dmap_inj hn hs c).sumElim hg hdisj
  have := Nat.card_le_card_of_injective _ hinj
  simpa [Nat.card_sum, Nat.card_prod, Nat.card_zmod, mul_comm] using this

lemma not_cyc_of_break (hn : 3 ≤ n) {S : Set (ZMod n × Fin 2)} (hs : ∀ j, ¬ colHom S j)
    (c : Option (ZMod n)) (j : ZMod n) (hb : ¬ (tw c).Adj (sel S j) (sel S (j + 1))) :
    ¬ Cyc (tw c) S := by
  haveI : NeZero n := ⟨by omega⟩
  rintro ⟨k1, -, k3, -⟩
  have h1 := (not_acyclic_induce_iff k1).1 k3
  have h2 := card_darts_break hn hs c j hb
  rw [ncard_split hs] at h1
  omega

/-- the row of the selected vertex -/
noncomputable def rho (S : Set (ZMod n × Fin 2)) (j : ZMod n) : Fin 2 := (sel S j).2

lemma adj_sel_succ (hn : 3 ≤ n) (S : Set (ZMod n × Fin 2)) (c : Option (ZMod n)) (j : ZMod n)
    (h : (tw c).Adj (sel S j) (sel S (j + 1))) :
    (c = some (j + 1) → rho S (j + 1) ≠ rho S j) ∧ (c ≠ some (j + 1) → rho S (j + 1) = rho S j) := by
  have f := succ_facts hn j (j + 1) rfl
  rw [tw_adj] at h
  obtain ⟨-, hR⟩ := h
  unfold R at hR
  simp only [sel_fst] at hR
  rcases hR with (⟨-, e2, e3⟩ | ⟨e1, -⟩) | (⟨e1, -⟩ | ⟨e1, -⟩)
  · exact ⟨e2, e3⟩
  · exact absurd e1 f.1
  · exact absurd e1 f.2
  · exact absurd e1.symm f.1

lemma rho_const (hn : 3 ≤ n) (S : Set (ZMod n × Fin 2)) (c : Option (ZMod n))
    (h : ∀ j : ZMod n, (tw c).Adj (sel S j) (sel S (j + 1)))
    (hc : ∀ k : ℕ, k + 1 < n → c ≠ some ((k : ZMod n) + 1)) :
    ∀ k : ℕ, k < n → rho S (k : ZMod n) = rho S 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have e := (adj_sel_succ hn S c (k : ZMod n) (h _)).2 (hc k hk)
    rw [Nat.cast_succ, e, ih (by omega)]

lemma exists_break_M (hn : 3 ≤ n) (S : Set (ZMod n × Fin 2)) :
    ∃ j : ZMod n, ¬ (tw (some (0 : ZMod n))).Adj (sel S j) (sel S (j + 1)) := by
  haveI : NeZero n := ⟨by omega⟩
  by_contra hcon
  push Not at hcon
  have hc : ∀ k : ℕ, k + 1 < n → (some (0 : ZMod n)) ≠ some ((k : ZMod n) + 1) := by
    intro k hk e
    have e' : ((k + 1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_succ]; exact (Option.some_inj.1 e).symm
    rw [ZMod.natCast_eq_zero_iff] at e'
    exact absurd (Nat.le_of_dvd (by omega) e') (by omega)
  have hconst := rho_const hn S _ hcon hc
  have hlast : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
    have e1 : ((n - 1 : ℕ) : ZMod n) + 1 = ((n - 1 + 1 : ℕ) : ZMod n) := by push_cast; ring
    have e2 : n - 1 + 1 = n := by omega
    rw [e1, e2, ZMod.natCast_self]
  have e := (adj_sel_succ hn S _ ((n - 1 : ℕ) : ZMod n) (hcon _)).1 (by rw [hlast])
  rw [hlast, hconst (n - 1) (by omega)] at e
  exact e rfl

lemma split_cyc_P (hn : 3 ≤ n) {S : Set (ZMod n × Fin 2)} (hs : ∀ j, ¬ colHom S j)
    (h : Cyc (tw none) S) : S = row 0 ∨ S = row 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have hall : ∀ j : ZMod n, (tw none).Adj (sel S j) (sel S (j + 1)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ := hcon
    exact not_cyc_of_break hn hs none j hj h
  have hconst := rho_const hn S none hall (fun _ _ => by simp)
  have hrow : ∀ v ∈ S, v.2 = rho S 0 := by
    intro v hv
    have e := eq_sel hs hv
    have := hconst v.1.val v.1.val_lt
    rw [ZMod.natCast_zmod_val] at this
    rw [e]; exact this
  have hS : S = row (rho S 0) := by
    ext v
    constructor
    · intro hv; exact hrow v hv
    · intro hv
      obtain ⟨j, r⟩ := v
      simp only [row, Set.mem_setOf_eq] at hv
      subst hv
      have h1 := hconst j.val j.val_lt
      rw [ZMod.natCast_zmod_val] at h1
      have h2 : sel S j = (j, rho S j) := rfl
      have h3 : ((j, rho S 0) : ZMod n × Fin 2) = sel S j := by rw [h2, h1]
      rw [h3]; exact sel_mem hs j
  rw [hS]
  generalize rho S 0 = r
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma row_split (r : Fin 2) : ∀ j : ZMod n, ¬ colHom (row r) j := by
  intro j h
  unfold colHom row at h
  simp only [Set.mem_setOf_eq] at h
  fin_cases r <;> simp at h

lemma row_compl (r : Fin 2) : (row r)ᶜ = (row (r + 1) : Set (ZMod n × Fin 2)) := by
  ext ⟨j, s⟩
  simp only [row, Set.mem_compl_iff, Set.mem_setOf_eq]
  fin_cases r <;> fin_cases s <;> decide

lemma row_connected (hn : 3 ≤ n) (r : Fin 2) : ((tw none).induce (row r : Set (ZMod n × Fin 2))).Connected := by
  haveI : NeZero n := ⟨by omega⟩
  have mem : ∀ j : ZMod n, ((j, r) : ZMod n × Fin 2) ∈ (row r : Set (ZMod n × Fin 2)) := fun j => rfl
  let base : (row r : Set (ZMod n × Fin 2)) := ⟨(0, r), mem 0⟩
  have key : ∀ k : ℕ, ((tw none).induce (row r)).Reachable base ⟨(((k : ℕ) : ZMod n), r), mem _⟩ := by
    intro k
    induction k with
    | zero => simp [base]
    | succ k ih =>
      refine ih.trans (Adj.reachable ?_)
      show (tw none).Adj ((k : ZMod n), r) (((k + 1 : ℕ) : ZMod n), r)
      rw [Nat.cast_succ]
      refine none_rail ?_ rfl rfl
      intro e
      have := congrArg Prod.fst e
      exact (succ_facts hn (k : ZMod n) _ rfl).1 this.symm
  have all : ∀ v : (row r : Set (ZMod n × Fin 2)), ((tw none).induce (row r)).Reachable base v := by
    rintro ⟨⟨j, s⟩, hv⟩
    simp only [row, Set.mem_setOf_eq] at hv
    subst hv
    have := key j.val
    simp only [ZMod.natCast_zmod_val] at this
    exact this
  exact (connected_iff _).2 ⟨fun v w => (all v).symm.trans (all w), ⟨base⟩⟩

lemma row_darts (hn : 3 ≤ n) (r : Fin 2) :
    2 * n ≤ Nat.card (Darts (tw none) (row r : Set (ZMod n × Fin 2))) := by
  haveI : NeZero n := ⟨by omega⟩
  have mem : ∀ j : ZMod n, ((j, r) : ZMod n × Fin 2) ∈ (row r : Set (ZMod n × Fin 2)) := fun j => rfl
  have adj : ∀ j : ZMod n, (tw none).Adj ((j, r) : ZMod n × Fin 2) (j + 1, r) := fun j =>
    none_rail (fun e => (succ_facts hn j _ rfl).1 (congrArg Prod.fst e).symm) rfl rfl
  let f : ZMod n × Bool → Darts (tw none) (row r : Set (ZMod n × Fin 2)) := fun p =>
    cond p.2 ⟨((p.1, r), (p.1 + 1, r)), mem _, mem _, adj p.1⟩
      ⟨((p.1 + 1, r), (p.1, r)), mem _, mem _, (adj p.1).symm⟩
  have hf : Function.Injective f := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    cases b <;> cases b'
    · have h' : ((((j + 1, r), (j, r)) : (ZMod n × Fin 2) × (ZMod n × Fin 2))) =
          ((j' + 1, r), (j', r)) := congrArg Subtype.val h
      simp only [Prod.mk.injEq, and_true] at h'
      rw [h'.2]
    · exfalso
      have h' : ((((j + 1, r), (j, r)) : (ZMod n × Fin 2) × (ZMod n × Fin 2))) =
          ((j', r), (j' + 1, r)) := congrArg Subtype.val h
      simp only [Prod.mk.injEq, and_true] at h'
      obtain ⟨e1, e2⟩ := h'
      have := (succ_facts hn j' (j' + 1) rfl).2
      apply this
      calc j' = j + 1 := e1.symm
        _ = j' + 1 + 1 := by rw [e2]
    · exfalso
      have h' : ((((j, r), (j + 1, r)) : (ZMod n × Fin 2) × (ZMod n × Fin 2))) =
          ((j' + 1, r), (j', r)) := congrArg Subtype.val h
      simp only [Prod.mk.injEq, and_true] at h'
      obtain ⟨e1, e2⟩ := h'
      have := (succ_facts hn j (j + 1) rfl).2
      apply this
      calc j = j' + 1 := e1
        _ = j + 1 + 1 := by rw [← e2]
    · have h' : ((((j, r), (j + 1, r)) : (ZMod n × Fin 2) × (ZMod n × Fin 2))) =
          ((j', r), (j' + 1, r)) := congrArg Subtype.val h
      simp only [Prod.mk.injEq, and_true] at h'
      rw [h'.1]
  have := Nat.card_le_card_of_injective _ hf
  simpa [Nat.card_prod, Nat.card_zmod, mul_comm] using this

lemma row_ncard [NeZero n] (r : Fin 2) : (row r : Set (ZMod n × Fin 2)).ncard = n :=
  ncard_split (row_split r)

lemma row_cyc (hn : 3 ≤ n) (r : Fin 2) : Cyc (tw none) (row r : Set (ZMod n × Fin 2)) := by
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨row_connected hn r, ?_, ?_, ?_⟩
  · rw [row_compl]; exact row_connected hn _
  · rw [not_acyclic_induce_iff (row_connected hn r), row_ncard]; exact row_darts hn r
  · rw [row_compl, not_acyclic_induce_iff (row_connected hn _), row_ncard]; exact row_darts hn _

end split


section assemble
variable {n : ℕ}

lemma mem_flip_image (c : ZMod n) (S : Set (ZMod n × Fin 2)) (v : ZMod n × Fin 2) :
    v ∈ flipAt c '' S ↔ flipAt c v ∈ S := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [flipAt_flipAt]
  · intro h
    exact ⟨flipAt c v, h, flipAt_flipAt c v⟩

lemma colHom_flip (c : ZMod n) (S : Set (ZMod n × Fin 2)) (j : ZMod n) :
    colHom (flipAt c '' S) j ↔ colHom S j := by
  unfold colHom
  rw [mem_flip_image, mem_flip_image]
  simp only [flipAt]
  split_ifs
  · rw [show (0 : Fin 2) + 1 = 1 by decide, show (1 : Fin 2) + 1 = 0 by decide]
    exact Iff.comm
  · exact Iff.rfl

noncomputable def cS (S : Set (ZMod n × Fin 2)) : ZMod n := Classical.epsilon (colHom S)

noncomputable def FF (S : Set (ZMod n × Fin 2)) : Set (ZMod n × Fin 2) := flipAt (cS S) '' S

lemma colHom_FF (S : Set (ZMod n × Fin 2)) : colHom (FF S) = colHom S := by
  funext j
  exact propext (colHom_flip _ S j)

lemma cS_FF (S : Set (ZMod n × Fin 2)) : cS (FF S) = cS S := by
  show Classical.epsilon (colHom (FF S)) = Classical.epsilon (colHom S)
  rw [colHom_FF]

lemma FF_FF (S : Set (ZMod n × Fin 2)) : FF (FF S) = S := by
  have h : FF (FF S) = flipAt (cS S) '' (flipAt (cS S) '' S) := by
    show flipAt (cS (FF S)) '' FF S = _
    rw [cS_FF]
    rfl
  rw [h, Set.image_image]
  simp [flipAt_flipAt]

lemma FF_inj : Function.Injective (FF : Set (ZMod n × Fin 2) → Set (ZMod n × Fin 2)) :=
  Function.LeftInverse.injective FF_FF

lemma key (hn : 3 ≤ n) {S : Set (ZMod n × Fin 2)} (h : ∃ j, colHom S j) :
    Cyc (tw (some (0 : ZMod n))) S ↔ Cyc (tw none) (FF S) := by
  have hc : colHom (FF S) (cS S) := by
    rw [colHom_FF]
    exact Classical.epsilon_spec h
  exact (cyc_iso (isoFlip hn (cS S)) S).trans (cyc_slide hn (cS S) (FF S) hc)

lemma hom_of_cycM (hn : 3 ≤ n) {S : Set (ZMod n × Fin 2)} (h : Cyc (tw (some (0 : ZMod n))) S) :
    ∃ j, colHom S j := by
  by_contra hs
  simp only [not_exists] at hs
  obtain ⟨j, hj⟩ := exists_break_M hn S
  exact not_cyc_of_break hn hs _ j hj h

lemma setB_eq (hn : 3 ≤ n) :
    {S : Set (ZMod n × Fin 2) | Cyc (tw none) S} =
      FF '' {S | Cyc (tw (some (0 : ZMod n))) S} ∪ {row 0, row 1} := by
  ext T
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hT
    by_cases hh : ∃ j, colHom T j
    · left
      refine ⟨FF T, ?_, FF_FF T⟩
      have hh' : ∃ j, colHom (FF T) j := by
        obtain ⟨j, hj⟩ := hh
        exact ⟨j, (colHom_flip _ T j).2 hj⟩
      rw [key hn hh', FF_FF]
      exact hT
    · right
      simp only [not_exists] at hh
      exact split_cyc_P hn hh hT
  · rintro (⟨S, hS, rfl⟩ | rfl | rfl)
    · exact (key hn (hom_of_cycM hn hS)).1 hS
    · exact row_cyc hn 0
    · exact row_cyc hn 1

lemma ncard_B (hn : 3 ≤ n) :
    {S : Set (ZMod n × Fin 2) | Cyc (tw none) S}.ncard =
      {S : Set (ZMod n × Fin 2) | Cyc (tw (some (0 : ZMod n))) S}.ncard + 2 := by
  haveI : NeZero n := ⟨by omega⟩
  have hne : (row 0 : Set (ZMod n × Fin 2)) ≠ row 1 := by
    intro h
    have h0 : ((0 : ZMod n), (0 : Fin 2)) ∈ (row 0 : Set (ZMod n × Fin 2)) := rfl
    rw [h] at h0
    exact absurd (show (0 : Fin 2) = 1 from h0) (by decide)
  have hdisj : Disjoint (FF '' {S : Set (ZMod n × Fin 2) | Cyc (tw (some (0 : ZMod n))) S})
      {row 0, row 1} := by
    rw [Set.disjoint_left]
    rintro T ⟨S, hS, rfl⟩ hT
    obtain ⟨j, hj⟩ := hom_of_cycM hn hS
    have hj' : colHom (FF S) j := (colHom_flip _ S j).2 hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with h | h
    · rw [h] at hj'
      exact row_split 0 j hj'
    · rw [h] at hj'
      exact row_split 1 j hj'
  rw [setB_eq hn, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ FF_inj,
    Set.ncard_pair hne]

end assemble

end A378312

theorem OMA.solution : type_of% @OMA.S_oeis_a378312.main := by
  intro n hn
  rw [← A378312.cyclicCutCount_iso (A378312.isoM hn), A378312.prism_eq, A378312.cyclicCutCount_eq,
    A378312.cyclicCutCount_eq, A378312.ncard_B hn]
  omega
