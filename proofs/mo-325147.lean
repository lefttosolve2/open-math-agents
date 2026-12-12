import OMAStatements.S_mo_325147
import Mathlib.Tactic.Linarith

open SimpleGraph Finset OMA.S_mo_325147

namespace PebbleQueries

variable {V : Type} [DecidableEq V]

/-- Pass a pile along one edge, paying two for each pebble sent. -/
lemma relay {G : SimpleGraph V} {x y r : V} (h : G.Adj x y) (k : ℕ)
    (finish : ∀ c : V → ℕ, k ≤ c y → Can G r c) (m : ℕ)
    (c : V → ℕ) (hx : 2 * m ≤ c x) (hy : k ≤ c y + m) : Can G r c := by
  induction m generalizing c with
  | zero => exact finish c (by omega)
  | succ m ih =>
    refine Can.step h (by omega) (ih _ ?_ ?_)
    · simp only [move, if_true]
      omega
    · simp only [move, if_neg h.ne.symm, if_true]
      omega

lemma pile {G : SimpleGraph V} {x r : V} (w : G.Walk x r) :
    ∃ k : ℕ, ∀ c : V → ℕ, k ≤ c x → Can G r c := by
  induction w with
  | nil => exact ⟨1, fun _ h => Can.done h⟩
  | cons e _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨2 * k, fun c hc => relay e k hk k c hc (by omega)⟩

section
variable [Fintype V]

/-- A finite threshold exists on every connected input. -/
lemma threshold (G : SimpleGraph V) (h : G.Connected) :
    ∃ a : ℕ, ∀ k, a ≤ k ↔ Enough G k := by
  classical
  have hp : ∀ x r, ∃ k : ℕ, ∀ c : V → ℕ, k ≤ c x → Can G r c :=
    fun x r => (h.preconnected x r).elim fun w => pile w
  choose k hk using hp
  have hex : ∃ a, Enough G a := by
    refine ⟨(∑ x, univ.sup (k x)) + 1, ?_⟩
    intro c hc r
    by_contra hn
    have hle : ∑ x, c x ≤ ∑ x, univ.sup (k x) := by
      apply sum_le_sum
      intro x _
      have hh : c x < k x r := lt_of_not_ge fun hxr => hn (hk x r c hxr)
      exact hh.le.trans (le_sup (f := k x) (mem_univ r))
    omega
  refine ⟨Nat.find hex, fun b => ⟨?_, Nat.find_min' hex⟩⟩
  exact fun hb c hc => Nat.find_spec hex c (hb.trans hc)

end

/-- Read each still relevant unordered pair once. -/
lemma scan {W : Type} [Fintype W] [DecidableEq W] (f : V → W)
    (S : Finset (Sym2 V)) (P : SimpleGraph W → Prop)
    (hc : ∀ G, P G → G.Connected)
    (det : ∀ G H, P G → P H →
      (∀ x y, s(x,y) ∈ S → (G.Adj (f x) (f y) ↔ H.Adj (f x) (f y))) → G = H) :
    Budget P S.card := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    by_cases hp : ∃ G, P G
    · obtain ⟨G, hG⟩ := hp
      obtain ⟨a, ha⟩ := threshold G (hc G hG)
      refine Budget.answer a ?_
      intro H hH
      rw [det H G hH hG (by simp)]
      exact ha
    · exact Budget.answer 0 (fun G hG => (hp ⟨G, hG⟩).elim)
  | @insert e S he ih =>
    obtain ⟨u,v⟩ := e
    rw [card_insert_of_notMem he]
    have nextDet (G H : SimpleGraph W) (pg : P G) (ph : P H)
        (eq : G.Adj (f u) (f v) ↔ H.Adj (f u) (f v))
        (rest : ∀ x y, s(x,y) ∈ S → (G.Adj (f x) (f y) ↔ H.Adj (f x) (f y))) : G = H := by
      apply det G H pg ph
      intro x y hxy
      rcases mem_insert.mp hxy with h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact eq
        · exact ⟨fun a => (eq.mp a.symm).symm, fun a => (eq.mpr a.symm).symm⟩
      · exact rest x y h
    apply Budget.ask (f u) (f v)
    · apply ih _ (fun G hp => hc G hp.1)
      exact fun G H g h => nextDet G H g.1 h.1 (iff_of_true g.2 h.2)
    · apply ih _ (fun G hp => hc G hp.1)
      exact fun G H g h => nextDet G H g.1 h.1 (iff_of_false g.2 h.2)

section
variable [Fintype V]

lemma allUpper :
    Budget (fun G : SimpleGraph V => G.Connected) ((Fintype.card V).choose 2) := by
  rw [← card_edgeFinset_top_eq_card_choose_two]
  refine scan id _ _ (fun _ h => h) ?_
  intro G H _ _ h
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases hxy : x = y
  · subst y
    simp
  exact h x y (by simp [hxy])

lemma coneUpper :
    Budget (fun G : SimpleGraph (Option V) => G.IsUniversal none)
      ((Fintype.card V).choose 2) := by
  rw [← card_edgeFinset_top_eq_card_choose_two]
  refine scan some _ _ (fun _ h => Connected.of_isUniversal h) ?_
  intro G H hg hh h
  apply SimpleGraph.ext
  funext x y
  apply propext
  cases x <;> cases y
  · simp
  · exact iff_of_true (hg (by simp)) (hh (by simp))
  · exact iff_of_true (hg (by simp)).symm (hh (by simp)).symm
  · rename_i x y
    by_cases hxy : x = y
    · subst y
      simp
    exact h x y (by simp [hxy])

end


/-- Adjoin a new vertex adjacent to every old vertex. -/
def cone (H : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | some a, some b => H.Adj a b
    | _, _ => True
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact h
    · trivial
    · trivial
    · exact SimpleGraph.Adj.symm h
  loopless := by
    constructor
    intro x
    cases x <;> simp

lemma hub {V : Type} (H : SimpleGraph V) : (cone H).IsUniversal none := by
  intro x hx
  cases x
  · exact (hx rfl).elim
  · trivial

lemma fromHub (H : SimpleGraph V) (c : Option V → ℕ) (r : V) (h : 2 ≤ c none) :
    Can (cone H) (some r) c := by
  apply Can.step (hub H (show none ≠ some r by simp)) h
  exact Can.done (by simp [move])

lemma viaHub (H : SimpleGraph V) (c : Option V → ℕ) (r x : V)
    (hx : 2 ≤ c (some x)) (hh : 1 ≤ c none) :
    Can (cone H) (some r) c := by
  apply Can.step (hub H (show none ≠ some x by simp)).symm hx
  exact fromHub H _ _ (by simp [move]; omega)

/-- A pile can be passed along a path occupied up to the final vertex. -/
lemma along {H : SimpleGraph V} {x r : V} (p : H.Walk x r) (hp : p.IsPath)
    (c : Option V → ℕ) (hx : 2 ≤ c (some x))
    (h : ∀ z ∈ p.support, z ≠ r → 1 ≤ c (some z)) :
    Can (cone H) (some r) c := by
  induction p generalizing c with
  | nil => exact Can.done (by omega)
  | @cons u v w e p ih =>
    obtain ⟨hpp, hu⟩ := (Walk.cons_isPath_iff e p).mp hp
    apply Can.step (show (cone H).Adj (some u) (some v) from e) hx
    by_cases hv : v = w
    · subst v
      exact Can.done (by simp [move, Ne.symm e.ne])
    have hv1 := h v (by simp) hv
    refine ih hpp _ ?_ ?_
    · simp [move, Ne.symm e.ne]
      omega
    · intro z hz hzw
      have hzu : z ≠ u := fun he => hu (he ▸ hz)
      have hz1 := h z (by simp [hz]) hzw
      simp [move, hzu]
      split <;> omega

section
variable [Fintype V]

lemma supply {B : Type} [Fintype B] (c : B → ℕ) (r : B)
    (hr : c r = 0) (hc : Fintype.card B ≤ ∑ i, c i) : ∃ x, 2 ≤ c x := by
  by_contra! hn
  have h := sum_lt_sum (s := (univ : Finset B)) (f := c) (g := fun _ => 1)
    (fun i _ => by have := hn i; omega) ⟨r, mem_univ _, by omega⟩
  simp at h
  omega

lemma coneWin {H : SimpleGraph V} (hc : H.Connected) :
    Enough (cone H) (Fintype.card V + 1) := by
  intro c hm r
  by_cases hr : 0 < c r
  · exact Can.done hr
  have hz : c r = 0 := by omega
  obtain ⟨x,hx⟩ := supply c r hz (by simpa using hm)
  cases x with
  | none =>
    cases r with
    | none => omega
    | some t => exact fromHub H c t hx
  | some x =>
    cases r with
    | none =>
      apply Can.step (hub H (show none ≠ some x by simp)).symm hx
      exact Can.done (by simp [move])
    | some r =>
      by_cases hh : 1 ≤ c none
      · exact viaHub H c r x hx hh
      by_cases h4 : 4 ≤ c (some x)
      · apply Can.step (hub H (show none ≠ some x by simp)).symm hx
        apply viaHub H _ r x
        · simp [move]; omega
        · simp [move]
      by_cases h2 : ∃ y, y ≠ x ∧ 2 ≤ c (some y)
      · obtain ⟨y,hy,hy2⟩ := h2
        apply Can.step (hub H (show none ≠ some x by simp)).symm hx
        apply viaHub H _ r y
        · simpa [move,hy] using hy2
        · simp [move]
      -- Only one pile can move. With the hub and the target both empty,
      -- every other base vertex must already be occupied.
      obtain ⟨p,hp⟩ := hc.exists_isPath x r
      apply along p hp c hx
      intro z _ hzr
      have hxr : x ≠ r := by intro e; subst r; omega
      let b : V → ℕ := fun i => (if i = r then 0 else 1) + (if i = x then 2 else 0)
      have hsum : (∑ i, b i) + 1 = Fintype.card V + 2 := by
        have he : ∀ i, b i + (if i = r then 1 else 0) =
            1 + (if i = x then 2 else 0) := by
          intro i
          unfold b
          split <;> split <;> omega
        have hf := sum_congr (s₁ := univ) rfl (fun i _ => he i)
        simpa [sum_add_distrib] using hf
      by_contra hn
      have hs : ∑ i, c (some i) < ∑ i, b i := by
        apply sum_lt_sum
        · intro i _
          by_cases hix : i = x
          · subst i; simp [b,hxr]; omega
          have hi : c (some i) < 2 := lt_of_not_ge fun hi => h2 ⟨i,hix,hi⟩
          by_cases hir : i = r
          · subst i; simp [hz]
          simp [b,hix,hir]; omega
        · refine ⟨z,mem_univ _,?_⟩
          simp [b,hzr]
          omega
      rw [Fintype.sum_option] at hm
      omega

end

/-- In the bad configuration there is at most one mobile pile. It stays
in the starting component until it sends its last surplus to the hub. -/
def Trapped (H : SimpleGraph V) (x t : V) (c : Option V → ℕ) : Prop :=
  c (some t) = 0 ∧ c none ≤ 1 ∧
    ∀ a, 2 ≤ c (some a) →
      H.Reachable x a ∧ c (some a) ≤ 3 ∧ c none = 0 ∧
        ∀ b, b ≠ a → c (some b) ≤ 1

lemma noEscape {H : SimpleGraph V} {x t : V} (hxt : ¬ H.Reachable x t)
    {c : Option V → ℕ} (win : Can (cone H) (some t) c) : ¬ Trapped H x t c := by
  induction win with
  | done h => exact fun htrap => (Nat.ne_of_gt h) htrap.1
  | @step c a b e hc _ ih =>
    rintro ⟨ht,hh,hhp⟩
    cases a with
    | none => omega
    | some a =>
      obtain ⟨hra,ha,h0,hrest⟩ := hhp a hc
      have hta : t ≠ a := by rintro rfl; contradiction
      apply ih
      cases b with
      | none =>
        refine ⟨by simp [move,hta,ht], by simp [move,h0], ?_⟩
        intro v hv
        by_cases hva : v = a
        · subst v; simp [move] at hv; omega
        have := hrest v hva
        simp [move,hva] at hv
        omega
      | some b =>
        have eab : H.Adj a b := e
        have hrb := hra.trans eab.reachable
        have htb : t ≠ b := by rintro rfl; contradiction
        have hba := eab.ne.symm
        have hb := hrest b hba
        refine ⟨by simp [move,hta,htb,ht], by simp [move,h0], ?_⟩
        intro v hv
        have hvb : v = b := by
          by_contra hvb
          by_cases hva : v = a
          · subst v; simp [move] at hv; omega
          have := hrest v hva
          simp [move,hva,hvb] at hv
          omega
        subst v
        refine ⟨hrb, by simp [move,hba]; omega, by simp [move,h0], ?_⟩
        intro w hw
        by_cases hwa : w = a
        · subst w; simp [move]; omega
        simpa [move,hwa,hw] using hrest w hwa

variable [Fintype V] [Nonempty V]

lemma coneThreshold (H : SimpleGraph V) :
    Enough (cone H) (Fintype.card V + 1) ↔ H.Connected := by
  refine ⟨?_,coneWin⟩
  intro win
  apply SimpleGraph.Connected.mk
  intro x t
  by_contra hxt
  have htx : t ≠ x := fun h => hxt (h ▸ Reachable.refl t)
  let c : Option V → ℕ := fun v => match v with
    | none => 0
    | some i => (if i = t then 0 else 1) + (if i = x then 2 else 0)
  have hsum : (∑ i, c i) = Fintype.card V + 1 := by
    have he : ∀ i, c (some i) + (if i = t then 1 else 0) =
        1 + (if i = x then 2 else 0) := by
      intro i
      simp only [c]
      split <;> split <;> omega
    have hf := sum_congr (s₁ := univ) rfl (fun i _ => he i)
    simp [sum_add_distrib] at hf
    rw [Fintype.sum_option]
    change 0 + _ = _
    omega
  apply noEscape hxt (win c hsum.ge (some t))
  refine ⟨by simp [c,htx], by simp [c], ?_⟩
  intro a ha
  by_cases hax : a = x
  · subst a
    refine ⟨Reachable.refl _, by simp [c, htx.symm], rfl, ?_⟩
    intro b hb
    simp [c,hb]
    split <;> omega
  · simp [c,hax] at ha
    split at ha <;> omega


/-- The adversary has a connected graph of possible edges G. The pairs in
S are still free. Every present edge already confirmed is a bridge of G. -/
def Fits (G : SimpleGraph V) (S : Finset (Sym2 V)) (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ ∀ e ∈ G.edgeSet, e ∉ S → e ∈ H.edgeSet

/-- As long as a free edge remains, deleting all free edges disconnects
the graph. Otherwise a path of bridges together with a free edge makes a cycle. -/
lemma splitLeaf {V : Type} {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hs : ∀ e ∈ S, e ∈ G.edgeSet)
    (hb : ∀ e ∈ G.edgeSet, e ∉ S → G.IsBridge e)
    (conn : (G.deleteEdges (S : Set (Sym2 V))).Connected) : S = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨u,v⟩ := e
  have ha := G.mem_edgeSet.mp (hs _ he)
  obtain ⟨p,hp⟩ := conn.exists_isPath u v
  have sub := SimpleGraph.deleteEdges_le (G := G) (S : Set (Sym2 V))
  have allp : ∀ a ∈ (p.mapLe sub).edges, a ∈ G.edgeSet ∧ a ∉ S := by
    rw [Walk.edges_mapLe_eq_edges]
    intro a h
    have hmem := p.edges_subset_edgeSet h
    rw [edgeSet_deleteEdges] at hmem
    exact hmem
  have cy : (Walk.cons ha.symm (p.mapLe sub)).IsCycle := by
    refine (Walk.cons_isCycle_iff _ _).mpr ⟨hp.mapLe sub, ?_⟩
    rw [Sym2.eq_swap]
    exact fun h => (allp _ h).2 he
  have hn : (p.mapLe sub).edges ≠ [] := by
    rw [Ne, Walk.edges_eq_nil]
    exact (p.mapLe sub).not_nil_of_ne ha.ne
  obtain ⟨a,hm⟩ := List.exists_mem_of_ne_nil _ hn
  exact (hb a (allp a hm).1 (allp a hm).2).notMem_edges_of_isCycle cy (List.mem_cons_of_mem _ hm)

lemma keep {V : Type} {G : SimpleGraph V} {S : Finset (Sym2 V)} {H : SimpleGraph V}
    (hf : Fits G S H) {x y : V} (he : s(x,y) ∉ S) :
    H.Adj x y ↔ G.Adj x y :=
  ⟨fun h => hf.1 h, fun h => (H.mem_edgeSet).mp (hf.2 _ (G.mem_edgeSet.mpr h) he)⟩

/-- Answer no whenever the possible graph stays connected, and yes only
for a bridge. Even an adaptive query removes at most one free pair. -/
lemma adversary {P : SimpleGraph (Option V) → Prop} {d : ℕ} (alg : Budget P d)
    (G : SimpleGraph V) (S : Finset (Sym2 V)) (cg : G.Connected)
    (hs : ∀ e ∈ S, e ∈ G.edgeSet)
    (hb : ∀ e ∈ G.edgeSet, e ∉ S → G.IsBridge e)
    (ok : ∀ H, Fits G S H → P (cone H)) : S.card ≤ d := by
  induction alg generalizing G S with
  | @answer P d a leaf =>
    have hG := leaf (cone G) (ok G ⟨le_rfl, fun _ he _ => he⟩) (Fintype.card V + 1)
    let L := G.deleteEdges (S : Set (Sym2 V))
    have hL : Fits G S L := by
      refine ⟨deleteEdges_le _, ?_⟩
      intro e he h
      unfold L
      rw [edgeSet_deleteEdges]
      exact ⟨he,h⟩
    have cL : L.Connected := (coneThreshold L).mp
      ((leaf (cone L) (ok L hL) _).mp (hG.mpr (coneWin cg)))
    rw [splitLeaf hs hb cL, card_empty]
    exact Nat.zero_le _
  | @ask P d u v yesTree noTree yes no =>
    have fixed (hfix : ∀ H, Fits G S H →
        ((cone H).Adj u v ↔ (cone G).Adj u v)) : S.card ≤ d + 1 := by
      by_cases ha : (cone G).Adj u v
      · exact Nat.le_succ_of_le (yes G S cg hs hb fun H hf =>
          ⟨ok H hf, (hfix H hf).mpr ha⟩)
      · exact Nat.le_succ_of_le (no G S cg hs hb fun H hf =>
          ⟨ok H hf, fun h => ha ((hfix H hf).mp h)⟩)
    cases u <;> cases v
    · exact fixed fun _ _ => Iff.rfl
    · exact fixed fun _ _ => Iff.rfl
    · exact fixed fun _ _ => Iff.rfl
    · rename_i x y
      by_cases he : s(x,y) ∈ S
      · let T := S.erase s(x,y)
        have size (h : T.card ≤ d) : S.card ≤ d + 1 := by
          simp only [T, card_erase_of_mem he] at h
          omega
        apply size
        by_cases br : G.IsBridge s(x,y)
        · refine yes G T cg (fun e h => hs _ (mem_erase.mp h).2) ?_ ?_
          · intro e eg et
            by_cases ee : e = s(x,y)
            · exact ee.symm ▸ br
            exact hb e eg (fun es => et (mem_erase.mpr ⟨ee,es⟩))
          · intro H hf
            refine ⟨ok H ⟨hf.1, fun e eg en =>
              hf.2 e eg (fun h => en (mem_erase.mp h).2)⟩, ?_⟩
            exact H.mem_edgeSet.mp (hf.2 _ (hs _ he) (notMem_erase _ _))
        · let K := G.deleteEdges {s(x,y)}
          have le : K ≤ G := deleteEdges_le _
          refine no K T (cg.connected_delete_edge_of_not_isBridge br) ?_ ?_ ?_
          · intro e et
            obtain ⟨hne,hes⟩ := mem_erase.mp et
            unfold K
            rw [edgeSet_deleteEdges]
            exact ⟨hs _ hes,hne⟩
          · intro e eg et
            have ep : e ∈ G.edgeSet ∧ e ≠ s(x,y) := by
              unfold K at eg
              rw [edgeSet_deleteEdges] at eg
              exact eg
            exact (hb _ ep.1 (fun es => et (mem_erase.mpr ⟨ep.2,es⟩))).anti le
          · intro H hf
            constructor
            · apply ok H
              refine ⟨hf.1.trans le, ?_⟩
              intro e eg en
              apply hf.2 e _ (fun et => en (mem_erase.mp et).2)
              unfold K
              rw [edgeSet_deleteEdges]
              exact ⟨eg, fun h => en ((show e = s(x,y) from h).symm ▸ he)⟩
            · intro ha
              exact (deleteEdges_adj.mp (hf.1 (show H.Adj x y from ha))).2 rfl
      · exact fixed fun H hf => keep hf he

lemma initial {P : SimpleGraph (Option V) → Prop} {d : ℕ} (alg : Budget P d)
    (hp : ∀ G, P (cone G)) : (Fintype.card V).choose 2 ≤ d := by
  rw [← card_edgeFinset_top_eq_card_choose_two]
  apply adversary alg ⊤ _ connected_top
  · exact fun _ he => mem_edgeFinset.mp he
  · exact fun _ he hn => (hn (mem_edgeFinset.mpr he)).elim
  · exact fun H _ => hp H

end PebbleQueries

open PebbleQueries

theorem OMA.solution : type_of% @OMA.S_mo_325147.main := by
  intro V _ _ _
  exact ⟨allUpper, coneUpper, fun _ alg => initial alg hub,
    fun _ alg => initial alg fun H => Connected.of_isUniversal (hub H)⟩
