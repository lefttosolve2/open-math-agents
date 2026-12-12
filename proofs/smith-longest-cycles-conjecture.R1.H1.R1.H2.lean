import OMAReductions.R_smith_longest_cycles_conjecture_R1_H1_R1

-- Credit: @dywsy21
-- Smith for connectivity seven and eight. We formalize the articulation
-- argument of I. A. Stewart and B. Thompson, On the intersections of
-- longest cycles in a graph, Experimental Mathematics 4 (1995), 41–48.
-- For at most five common vertices we use the argument from our sibling
-- proof of the small-intersection theorem of M. Grötschel (1984).
--
-- Compress each tour into arcs between consecutive common vertices.
-- Minimize a path outside the common set over pairs of parallel arcs
-- and pairs of unmatched arcs in opposite tours. The parallel case
-- is impossible. The same minimization in a restricted region shows
-- that a path joining parallel copies must meet an unmatched arc of
-- each colour. This supplies both access to unmatched arcs and the
-- disjointness needed for simultaneous splices.
--
-- Chart.rules transfers these facts to numbered weighted edges. For
-- each order the certificates below give actual routes, sometimes
-- combined with shorter cycles. The verifier checks simplicity,
-- incidence and the sum of the resulting length inequalities.
-- Finally we check the relabellings of all 120 and 720 rooted orders,
-- reducing to 10 and 28 representatives respectively. The search for
-- certificates and relabellings plays no role in their verification.

open SimpleGraph OMA.S_smith_longest_cycles_conjecture
open OMA.R_smith_longest_cycles_conjecture_R1

namespace SevenIntersections

variable {V : Type} {G : SimpleGraph V} {a b c d : V} {L : ℕ}

-- A stretch of a walk, represented by its internal vertices.
def Span (G : SimpleGraph V) (a : V) (l : List V) (b : V) : Prop :=
  (a :: (l ++ [b])).IsChain G.Adj

lemma Span.flip {l : List V} (h : Span G a l b) : Span G b l.reverse a := by
  have q : (a :: (l ++ [b])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (List.IsChain.imp (fun _ _ hr => hr.symm) h)
  simpa [Span] using q

lemma Span.paste {l r : List V} (h : Span G a l b) (k : Span G b r c) :
    Span G a (l ++ b :: r) c := by
  unfold Span
  rw [List.append_assoc, List.cons_append, List.isChain_cons_split]
  exact ⟨h, k⟩

lemma Span.split {l r : List V} (h : Span G a (l ++ b :: r) c) :
    Span G a l b ∧ Span G b r c := by
  unfold Span at h
  rw [List.append_assoc, List.cons_append, List.isChain_cons_split] at h
  exact h

-- Allow also the degenerate closed walks of length at most two in the bound.
def Ceiling (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (a : V) (l : List V), Span G a l a → (a :: l).Nodup → l.length + 1 ≤ L

lemma ceiling_of_longest {n : ℕ} {H : SimpleGraph (Fin n)} {u : Fin n}
    {p : H.Walk u u} (hp : IsLongestCycle H p) : Ceiling H p.length := by
  intro x l hs hn
  by_cases hl : 3 ≤ l.length + 1
  · let w : H.Walk x x :=
      (Walk.ofSupport (x :: (l ++ [x])) (by simp) hs).copy rfl
        (List.getLast_append_singleton (x :: l))
    have hws : w.support = x :: (l ++ [x]) := by
      exact (Walk.support_copy (Walk.ofSupport (x :: (l ++ [x])) (by simp) hs)
        rfl (List.getLast_append_singleton (x :: l))).trans (Walk.support_ofSupport _ hs)
    have hwlen : w.length = l.length + 1 := by
      have le := w.length_support
      rw [hws] at le
      simp only [List.length_cons, List.length_append, List.length_nil] at le
      omega
    rw [← hwlen]
    apply hp.2
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, hwlen.symm ▸ hl⟩
    rw [Walk.isPath_def, w.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr
      (by omega)), hws, List.tail_cons, List.nodup_append_comm, List.singleton_append]
    exact hn
  · have := hp.1.three_le_length
    omega

lemma circumference {n k : ℕ} {H : SimpleGraph (Fin n)} {u : Fin n}
    [DecidableRel H.Adj] {p : H.Walk u u} (hp : IsLongestCycle H p) (hk : 3 ≤ k)
    (hdeg : ∀ x, k ≤ H.degree x) : k ≤ p.length := by
  classical
  let : Nonempty (Fin n) := ⟨u⟩
  obtain ⟨v, w, q, hq, hm⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  let A := (Finset.range (k - 1)).image q.getVert
  have hA : A.card < (H.neighborFinset v).card := by
    have h1 : A.card ≤ k - 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    have h2 : k ≤ (H.neighborFinset v).card := hdeg v
    omega
  obtain ⟨x, hx, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hA
  have hvx := (H.mem_neighborFinset v x).mp hx
  have hmem : x ∈ q.support := by
    by_contra he
    have hh := hm x w (Walk.cons hvx.symm q) (hq.cons he)
    simp at hh
  obtain ⟨i, hi, hiq⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  have hik : k - 1 ≤ i := le_of_not_gt fun h =>
    hn (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, hi⟩)
  have ha : H.Adj (q.getVert i) v := hi.symm ▸ hvx.symm
  let r := Walk.cons ha (q.take i)
  have hr : r.length = i + 1 := by
    simp only [r, Walk.length_cons, Walk.take_length, inf_eq_left.mpr hiq]
  have hcy : r.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    simpa [r] using hq.take i
  have := hp.2 _ r hcy
  omega

structure Arc (V : Type) where
  src : V
  dst : V
  mid : List V

def Arc.block (e : Arc V) := e.src :: e.mid
def Arc.len (e : Arc V) := e.mid.length + 1

def Sound (G : SimpleGraph V) (S : Finset V) (e : Arc V) : Prop :=
  e.src ∈ S ∧ e.dst ∈ S ∧ (∀ x ∈ e.mid, x ∉ S) ∧ Span G e.src e.mid e.dst

inductive Follow : V → List (Arc V) → V → Prop
  | nil (x) : Follow x [] x
  | cons {x y z : V} {l : List V} {r : List (Arc V)} (h : Follow y r z) :
      Follow x (⟨x, y, l⟩ :: r) z

variable {S : Finset V} {E F : List (Arc V)} {e f : Arc V}

lemma Follow.join (h : Follow a E b) (k : Follow b F c) : Follow a (E ++ F) c := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

lemma Follow.atArc {A B : List (Arc V)} (h : Follow a (A ++ e :: B) b) :
    Follow a A e.src ∧ Follow e.dst B b := by
  induction A generalizing a with
  | nil =>
    cases h with
    | cons h => exact ⟨.nil _, h⟩
  | cons g A ih =>
    cases h with
    | cons h =>
      obtain ⟨p, q⟩ := ih h
      exact ⟨.cons p, q⟩

lemma pack (ha : a ∈ S) (hb : b ∈ S) (l r : List V)
    (hl : ∀ x ∈ l, x ∉ S) (h : Span G a (l ++ r) b) :
    ∃ E : List (Arc V), Follow a E b ∧ E.flatMap Arc.block = a :: (l ++ r) ∧
      ∀ e ∈ E, Sound G S e := by
  induction r generalizing a l with
  | nil =>
    rw [List.append_nil] at h ⊢
    refine ⟨[⟨a, b, l⟩], .cons (.nil _), by simp [Arc.block], ?_⟩
    intro e he
    rw [List.mem_singleton] at he
    subst e
    exact ⟨ha, hb, hl, h⟩
  | cons x r ih =>
    by_cases hx : x ∈ S
    · obtain ⟨p, q⟩ := h.split
      obtain ⟨E, hE, he, hv⟩ := ih hx [] (by simp) q
      refine ⟨⟨a, x, l⟩ :: E, .cons hE, ?_, ?_⟩
      · rw [List.flatMap_cons, he]
        rfl
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨ha, hx, hl, p⟩
        · exact hv _ hg
    · rw [← List.singleton_append (l := r), ← List.append_assoc] at h ⊢
      apply ih ha _ _ h
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hl _ hy
      · simpa [List.mem_singleton.mp hy] using hx

structure Tour (G : SimpleGraph V) (S : Finset V) (L : ℕ) (E : List (Arc V)) : Prop where
  closed : ∃ a, Follow a E a
  sound : ∀ e ∈ E, Sound G S e
  simple : (E.flatMap Arc.block).Nodup
  covers : ∀ x ∈ S, x ∈ E.flatMap Arc.block
  total : (E.flatMap Arc.block).length = L

lemma compress {n : ℕ} {H : SimpleGraph (Fin n)} {u : Fin n} {p : H.Walk u u}
    (hp : p.IsCycle) {T : Finset (Fin n)} (ht : T.Nonempty)
    (hsub : T ⊆ p.support.toFinset) :
    ∃ E, Tour H T p.length E ∧ ∀ x, x ∈ E.flatMap Arc.block ↔ x ∈ p.support := by
  obtain ⟨a, ha⟩ := ht
  have hap := List.mem_toFinset.mp (hsub ha)
  let q := p.rotate a hap
  have hq : q.IsCycle := hp.rotate hap
  have hqn : ¬q.Nil := Walk.not_nil_iff_lt_length.mpr (by have := hq.three_le_length; omega)
  let l := q.dropLast.support.tail
  have hd : q.dropLast.support = a :: l := walk_support_cons_tail _
  have hqs : q.support = a :: (l ++ [a]) := by
    rw [← Walk.support_dropLast_concat hqn, hd, List.cons_append]
  have hspan : Span H a l a := by
    unfold Span
    rw [← hqs]
    exact q.isChain_adj_support
  obtain ⟨E, hw, he, hs⟩ := pack ha ha [] l (by simp) hspan
  change E.flatMap Arc.block = a :: l at he
  have hmem : ∀ x, x ∈ E.flatMap Arc.block ↔ x ∈ p.support := by
    intro x
    rw [he, ← Walk.mem_support_rotate_iff p a hap, hqs]
    simp [or_comm]
  refine ⟨E, ⟨⟨a, hw⟩, hs, ?_, fun x hx => (hmem x).mpr
    (List.mem_toFinset.mp (hsub hx)), ?_⟩, hmem⟩
  · have hn := hq.support_nodup
    rw [hqs, List.tail_cons, List.nodup_append_comm, List.singleton_append] at hn
    rwa [he]
  · rw [he, ← hd, ← Walk.length_rotate p a hap]
    have h := q.length_support
    rw [← Walk.support_dropLast_concat hqn, List.length_append, List.length_singleton] at h
    exact Nat.add_right_cancel h

lemma Tour.cut (h : Tour G S L E) (he : e ∈ E) :
    ∃ R, Follow e.dst R e.src ∧ E.Perm (e :: R) := by
  obtain ⟨x, hc⟩ := h.closed
  obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp he
  have hh := hc.atArc
  exact ⟨B ++ A, hh.2.join hh.1, List.perm_middle.trans (List.Perm.cons _ List.perm_append_comm)⟩

lemma Tour.mid_nodup (h : Tour G S L E) (he : e ∈ E) : e.mid.Nodup :=
  (List.nodup_cons.mp ((List.nodup_flatMap.mp h.simple).1 _ he)).2

lemma Tour.unique (h : Tour G S L E) (he : e ∈ E) (hf : f ∈ E) {x : V}
    (hx : x ∈ e.mid) (hy : x ∈ f.mid) : e = f := by
  obtain ⟨R, _, hp⟩ := h.cut he
  rcases List.mem_cons.mp (hp.mem_iff.mp hf) with rfl | hf
  · rfl
  have hn := (hp.flatMap_right Arc.block).nodup h.simple
  rw [List.flatMap_cons, List.nodup_append] at hn
  exact False.elim (hn.2.2 x (List.mem_cons_of_mem _ hx) x
    (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ hy⟩) rfl)

lemma Tour.private_exists (h : Tour G S L E) (hlt : S.card < L) :
    ∃ e ∈ E, ∃ x, x ∈ e.mid := by
  classical
  have ht : S.card < (E.flatMap Arc.block).toFinset.card := by
    rwa [List.toFinset_card_of_nodup h.simple, h.total]
  obtain ⟨x, hx, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  refine ⟨e, he, x, (List.mem_cons.mp hxe).resolve_left ?_⟩
  exact fun heq => hy (heq.symm ▸ (h.sound _ he).1)

lemma starts_nodup (h : (E.flatMap Arc.block).Nodup) : (E.map Arc.src).Nodup := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.flatMap_cons, Arc.block, List.cons_append, List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_append.mp h.2).2.1⟩
    intro hh
    obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hh
    exact h.1 (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨f, hf, List.mem_cons.mpr (.inl hfe.symm)⟩))

lemma Tour.starts (h : Tour G S L E) (x : V) : x ∈ E.map Arc.src ↔ x ∈ S := by
  constructor
  · intro hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (h.sound _ he).1
  · intro hx
    obtain ⟨e, he, hx'⟩ := List.mem_flatMap.mp (h.covers x hx)
    have heq := (List.mem_cons.mp hx').resolve_right fun hm => (h.sound _ he).2.2.1 x hm hx
    exact List.mem_map.mpr ⟨e, he, heq.symm⟩

lemma Follow.expand (h : Follow a E b) (hs : ∀ e ∈ E, Sound G S e) :
    ∃ l, E.flatMap Arc.block ++ [b] = a :: l ∧ (a :: l).IsChain G.Adj := by
  induction h with
  | nil x => exact ⟨[], rfl, .singleton _⟩
  | @cons x y z l r h ih =>
    obtain ⟨t, ht, hc⟩ := ih (fun e he => hs _ (List.mem_cons_of_mem _ he))
    refine ⟨l ++ y :: t, ?_, List.isChain_cons_split.mpr
      ⟨(hs _ List.mem_cons_self).2.2.2, hc⟩⟩
    simp only [List.flatMap_cons, Arc.block, List.append_assoc, ht, List.cons_append]

def Same (a b c d : V) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

lemma Same.symm (h : Same a b c d) : Same c d a b := by
  unfold Same at *
  tauto

def Parallel (e f : Arc V) : Prop := Same e.src e.dst f.src f.dst

lemma Parallel.symm (h : Parallel e f) : Parallel f e := Same.symm h

def Apart (E F : List (Arc V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ F, ∀ x ∈ e.mid, x ∉ f.mid

lemma Apart.symm (h : Apart E F) : Apart F E :=
  fun f hf e he x hx hy => h e he f hf x hy hx

lemma Tour.replace_le (h : Tour G S L E) (ht : Ceiling G L) (he : e ∈ E)
    {l : List V} (hs : Span G e.src l e.dst) (hn : l.Nodup)
    (hd : ∀ x ∈ l, x ∉ E.flatMap Arc.block) : l.length ≤ e.mid.length := by
  obtain ⟨R, hR, hp⟩ := h.cut he
  obtain ⟨t, ht', hc⟩ := hR.expand (G := G) (S := S) (fun g hg =>
    h.sound _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hg)))
  have hw : Span G e.src (l ++ R.flatMap Arc.block) e.src := by
    unfold Span
    rw [List.append_assoc, ht', List.isChain_cons_split]
    exact ⟨hs, hc⟩
  have perm := hp.flatMap_right Arc.block
  have hnd := perm.nodup h.simple
  have hlen := perm.length_eq
  simp only [List.flatMap_cons, Arc.block, List.cons_append] at hnd hlen
  have hnd' : (e.src :: (l ++ R.flatMap Arc.block)).Nodup := by
    have hd' : ∀ x ∈ l, x ∉ e.src :: (e.mid ++ R.flatMap Arc.block) :=
      fun x hx hx' => hd x hx (perm.mem_iff.mpr (by simpa [Arc.block] using hx'))
    rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append]
    rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
    refine ⟨⟨fun he' => hd' _ he' List.mem_cons_self, hnd.1.2⟩,
      hn, hnd.2.2.1, ?_⟩
    rintro x hx _ hy rfl
    exact hd' x hx (List.mem_cons_of_mem _ (List.mem_append_right _ hy))
  have hh := ht _ _ hw hnd'
  rw [h.total, List.length_cons, List.length_append] at hlen
  rw [List.length_append] at hh
  omega

lemma Tour.parallel_le (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L)
    (ha : Apart E F) (he : e ∈ E) (hf : f ∈ F) (hp : Parallel e f) :
    f.mid.length ≤ e.mid.length := by
  have hn := k.mid_nodup hf
  have hs := (k.sound _ hf).2.2.2
  have hd : ∀ x ∈ f.mid, x ∉ E.flatMap Arc.block := by
    intro x hx hx'
    obtain ⟨g, hg, hmem⟩ := List.mem_flatMap.mp hx'
    rcases List.mem_cons.mp hmem with rfl | hy
    · exact (k.sound _ hf).2.2.1 _ hx (h.sound _ hg).1
    · exact ha _ hg _ hf x hy hx
  rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h.replace_le ht he (by rw [h₁, h₂]; exact hs) hn hd
  · rw [← List.length_reverse]
    exact h.replace_le ht he (by rw [h₁, h₂]; exact hs.flip) (List.nodup_reverse.mpr hn)
      (fun x hx => hd x (List.mem_reverse.mp hx))

lemma Tour.parallel_eq (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L)
    (ha : Apart E F) (he : e ∈ E) (hf : f ∈ F) (hp : Parallel e f) :
    e.mid.length = f.mid.length :=
  le_antisymm (k.parallel_le h ht ha.symm hf he hp.symm) (h.parallel_le k ht ha he hf hp)

-- An eligible pair consists of corresponding arcs or two arcs without
-- counterparts. These are precisely the pairs over which we minimize.
def Unmatched (F : List (Arc V)) (e : Arc V) : Prop := ∀ f ∈ F, ¬ Parallel e f

def Eligible (E F : List (Arc V)) (e f : Arc V) : Prop :=
  Parallel e f ∨ (Unmatched F e ∧ Unmatched E f)

def Marks (E F : List (Arc V)) (x y : V) : Prop :=
  ∃ e ∈ E, ∃ f ∈ F, Eligible E F e f ∧ x ∈ e.mid ∧ y ∈ f.mid

lemma Marks.swap (h : Marks E F a b) : Marks F E b a := by
  obtain ⟨e, he, f, hf, h, ha, hb⟩ := h
  exact ⟨f, hf, e, he, h.imp Parallel.symm And.symm, hb, ha⟩

lemma Marks.ne (h : Marks E F a b) (k : Marks E F c d) (ha : Apart E F) : a ≠ d := by
  obtain ⟨e, he, _, _, _, hx, _⟩ := h
  obtain ⟨_, _, f, hf, _, _, hy⟩ := k
  exact fun hh => ha _ he _ hf a hx (hh ▸ hy)

lemma marks_exist (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L)
    (ha : Apart E F) (hlt : S.card < L) : ∃ x y, Marks E F x y := by
  classical
  obtain ⟨e, he, x, hx⟩ := h.private_exists hlt
  obtain ⟨f, hf, y, hy⟩ := k.private_exists hlt
  by_cases hm : Unmatched F e
  · by_cases hn : Unmatched E f
    · exact ⟨x, y, e, he, f, hf, .inr ⟨hm, hn⟩, hx, hy⟩
    · unfold Unmatched at hn
      push Not at hn
      obtain ⟨g, hg, hfg⟩ := hn
      have hlen := h.parallel_eq k ht ha hg hf hfg.symm
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (l := g.mid) (by
        intro hh
        rw [hh, List.length_nil] at hlen
        exact (List.ne_nil_of_mem hy) (List.length_eq_zero_iff.mp hlen.symm))
      exact ⟨z, y, g, hg, f, hf, .inl hfg.symm, hz, hy⟩
  · unfold Unmatched at hm
    push Not at hm
    obtain ⟨g, hg, heg⟩ := hm
    have hlen := h.parallel_eq k ht ha he hg heg
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (l := g.mid) (by
      intro hh
      rw [hh, List.length_nil] at hlen
      exact (List.ne_nil_of_mem hx) (List.length_eq_zero_iff.mp hlen))
    exact ⟨x, z, e, he, g, hg, .inl heg, hx, hz⟩

def Avoid (S : Finset V) (l : List V) : Prop := ∀ x ∈ l, x ∉ S

def Candidate (G : SimpleGraph V) (D : V → Prop) (M : V → V → Prop) (l : List V) : Prop :=
  l.IsChain G.Adj ∧ l.Nodup ∧ (∀ z ∈ l, D z) ∧ ∃ x ∈ l, ∃ y ∈ l, M x y

variable {D : V → Prop} {M : V → V → Prop}

-- Removing either end of a shortest candidate destroys every marked pair.
lemma shortest_ends {r : List V} (h : Candidate G D M (a :: (r ++ [b])))
    (hm : ∀ l, Candidate G D M l → (a :: (r ++ [b])).length ≤ l.length)
    (hc : c ∈ a :: (r ++ [b])) (hd : d ∈ a :: (r ++ [b])) (hcd : M c d) :
    Same c d a b := by
  have hl : c = a ∨ d = a := by
    by_contra! hne
    have hh := hm (r ++ [b]) ⟨h.1.of_cons, (List.nodup_cons.mp h.2.1).2,
      fun x hx => h.2.2.1 x (List.mem_cons_of_mem _ hx), c,
      (List.mem_cons.mp hc).resolve_left hne.1, d, (List.mem_cons.mp hd).resolve_left hne.2, hcd⟩
    simp at hh
  have hr : c = b ∨ d = b := by
    by_contra! hne
    rw [← List.cons_append] at hc hd h
    have hh := hm (a :: r) ⟨h.1.left_of_append, (List.nodup_append.mp h.2.1).1,
      fun x hx => h.2.2.1 x (List.mem_append_left _ hx), c,
      (List.mem_append.mp hc).resolve_right (by simpa using hne.1), d,
      (List.mem_append.mp hd).resolve_right (by simpa using hne.2), hcd⟩
    simp at hh
  have hab : a ≠ b := fun heq => (List.nodup_cons.mp h.2.1).1 (by simp [heq])
  unfold Same
  grind

def Isolated (E F : List (Arc V)) (P : List V) (x y : V) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, Marks E F u v → u = x ∧ v = y

lemma Isolated.swap {P : List V} (h : Isolated E F P a b) : Isolated F E P b a :=
  fun u hu v hv hh => (h v hv u hu hh.swap).symm

lemma minimize (ha : ∀ {a b c d}, M a b → M c d → a ≠ d) (hc : ∃ l, Candidate G D M l) :
    ∃ (x y : V) (r : List V), Span G x r y ∧ (x :: (r ++ [y])).Nodup ∧
      (∀ z ∈ x :: (r ++ [y]), D z) ∧ M x y ∧
      ∀ u ∈ x :: (r ++ [y]), ∀ v ∈ x :: (r ++ [y]), M u v → u = x ∧ v = y := by
  classical
  have hx : ∃ n, ∃ l, Candidate G D M l ∧ l.length = n := by
    obtain ⟨l, h⟩ := hc
    exact ⟨_, l, h, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hx
  have hmin : ∀ t, Candidate G D M t → l.length ≤ t.length :=
    fun t ht => hlen ▸ Nat.find_min' hx ⟨t, ht, rfl⟩
  obtain ⟨x, hxl, y, hyl, hm⟩ := hl.2.2.2
  have hxy := ha hm hm
  obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hxl)
  have hs : s ≠ [] := by
    rintro rfl
    exact hxy ((List.mem_singleton.mp hxl).trans (List.mem_singleton.mp hyl).symm)
  obtain ⟨b, t, ht⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hs)
  have he : s = t.reverse ++ [b] := by rw [← List.reverse_cons, ← ht, List.reverse_reverse]
  rw [he] at hl hmin hxl hyl
  have hends := shortest_ends hl hmin hxl hyl hm
  have only : ∀ u ∈ a :: (t.reverse ++ [b]), ∀ v ∈ a :: (t.reverse ++ [b]), M u v → u = x ∧ v = y := by
    intro u hu v hv huv
    have hu' := shortest_ends hl hmin hu hv huv
    have hne := ha huv hm
    unfold Same at hends hu'
    grind
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, _, hl.1, hl.2.1, hl.2.2.1, hm, only⟩
  · have hr : x :: (t ++ [y]) = (y :: (t.reverse ++ [x])).reverse := by simp
    refine ⟨x, y, t, ?_, ?_, ?_, hm, ?_⟩
    · simpa only [List.reverse_reverse] using
        (Span.flip (show Span G y t.reverse x from hl.1))
    · rw [hr, List.nodup_reverse]
      exact hl.2.1
    · rw [hr]
      exact fun z hz => hl.2.2.1 _ (List.mem_reverse.mp hz)
    · rw [hr]
      exact fun u hu v hv => only u (List.mem_reverse.mp hu) v (List.mem_reverse.mp hv)

variable {P : List V} {x y : V}

def Clear (P : List V) (e : Arc V) : Prop := ∀ z ∈ e.mid, z ∉ P

lemma Isolated.only_end (i : Isolated E F P x y) (he : e ∈ E) (hf : f ∈ F)
    (hel : Eligible E F e f) (hy : y ∈ f.mid) (hyp : y ∈ P) :
    ∀ u ∈ e.mid, u ∈ P → u = x :=
  fun u hu hup => (i u hup y hyp ⟨e, he, f, hf, hel, hu, hy⟩).1

-- If a different arc meets the bridge, its parallel copy misses it.
lemma Isolated.mate_clear (h : Tour G S L E) (i : Isolated E F P x y)
    (he : e ∈ E) (hx : x ∈ e.mid) {g j : Arc V} (hg : g ∈ E) (hj : j ∈ F)
    (hne : g ≠ e) (ht : ¬ Clear P g) (hp : Parallel g j) : Clear P j := by
  unfold Clear at ht
  push Not at ht
  obtain ⟨u, hu, hup⟩ := ht
  intro v hv hvp
  have hu' := (i u hup v hvp ⟨g, hg, j, hj, .inl hp, hu, hv⟩).1
  exact hne (h.unique hg he hu (hu'.symm ▸ hx))

lemma Isolated.side (i : Isolated E F P x y) (h : Tour G S L E) (f : Arc V)
    (he : e ∈ E) (hx : x ∈ e.mid) :
    (∀ g ∈ E, g ≠ e → Unmatched F g → Clear P g) ∨
    (∀ j ∈ F, j ≠ f → Unmatched E j → Clear P j) := by
  by_cases hleft : ∀ g ∈ E, g ≠ e → Unmatched F g → Clear P g
  · exact .inl hleft
  right
  unfold Clear at hleft
  push Not at hleft
  obtain ⟨g, hg, hne, hgm, u, hu, hup⟩ := hleft
  intro j hj _ hjm v hv hvp
  have hu' := (i u hup v hvp ⟨g, hg, j, hj, .inr ⟨hgm, hjm⟩, hu, hv⟩).1
  exact hne (h.unique hg he hu (hu'.symm ▸ hx))

lemma Isolated.unmatched_side (i : Isolated E F P x y) (h : Tour G S L E)
    (he : e ∈ E) (hf : f ∈ F) (hx : x ∈ e.mid) (hy : y ∈ f.mid) (hyp : y ∈ P)
    (hm : Unmatched E f) : ∀ g ∈ E, g ≠ e → Unmatched F g → Clear P g := by
  intro g hg hne hgm u hu hup
  have heq := i.only_end hg hf (.inr ⟨hgm, hm⟩) hy hyp u hu hup
  exact hne (h.unique hg he hu (heq.symm ▸ hx))

-- A weighted path on the marked vertices. The list records exactly the
-- marked vertices between the two endpoints, in order.
inductive Route (R : V → V → ℕ → Prop) : V → List V → V → ℕ → Prop
  | one {a b : V} {m : ℕ} : R a b m → Route R a [] b m
  | more {a b c : V} {l : List V} {m n : ℕ} :
      R a b m → Route R b l c n → Route R a (b :: l) c (m + n)

variable {R R' : V → V → ℕ → Prop} {l r : List V} {m n : ℕ}

def Full (S : Finset V) (a : V) (l : List V) (b : V) : Prop :=
  (a :: (l ++ [b])).Nodup ∧ (∀ x, x ∈ a :: (l ++ [b]) ↔ x ∈ S)

lemma Full.card (h : Full S a l b) : S.card = l.length + 2 := by
  classical
  have he : (a :: (l ++ [b])).toFinset = S := by
    ext z
    rw [List.mem_toFinset, h.2]
  rw [← he, List.toFinset_card_of_nodup h.1]
  simp

lemma Full.ends (h : Full S a l b) : a ∈ S ∧ b ∈ S ∧ a ≠ b :=
  ⟨(h.2 a).mp List.mem_cons_self, (h.2 b).mp (by simp), fun heq =>
    (List.nodup_cons.mp h.1).1 (by simp [heq])⟩

lemma Follow.route (h : Follow a E b) (hne : E ≠ [])
    (hs : ∀ e ∈ E, R e.src e.dst e.len) :
    ∃ l, E.map Arc.src = a :: l ∧ Route R a l b (E.flatMap Arc.block).length := by
  induction h with
  | nil => exact (hne rfl).elim
  | @cons x y z l r h ih =>
    have he := hs _ List.mem_cons_self
    by_cases hr : r = []
    · subst r
      cases h
      refine ⟨[], rfl, ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact .one he
    · obtain ⟨t, ht, hrt⟩ := ih hr (fun g hg => hs _ (List.mem_cons_of_mem _ hg))
      refine ⟨y :: t, by rw [List.map_cons, ht], ?_⟩
      rw [List.flatMap_cons, List.length_append]
      exact .more he hrt

lemma Tour.rest (h : Tour G S L E) (htwo : 2 ≤ S.card) (he : e ∈ E)
    (hs : ∀ g ∈ E, g ≠ e → R g.src g.dst g.len) :
    ∃ l n, Full S e.dst l e.src ∧ Route R e.dst l e.src n ∧ e.len + n = L := by
  obtain ⟨A, hA, hp⟩ := h.cut he
  have hn := (hp.map Arc.src).nodup (starts_nodup h.simple)
  have hmem : ∀ x, x ∈ e.src :: A.map Arc.src ↔ x ∈ S :=
    fun x => (hp.map Arc.src).mem_iff.symm.trans (h.starts x)
  have hne : A ≠ [] := by
    classical
    rintro rfl
    have hS : S = {e.src} := by
      ext x
      rw [← hmem]
      simp
    rw [hS, Finset.card_singleton] at htwo
    omega
  obtain ⟨l, hl, hr⟩ := hA.route (R := R) hne (by
    intro g hg
    refine hs _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hg)) ?_
    intro heq
    subst g
    exact (List.nodup_cons.mp hn).1 (List.mem_map.mpr ⟨_, hg, rfl⟩))
  refine ⟨l, _, ⟨?_, ?_⟩, hr, ?_⟩
  · rw [← List.cons_append, List.nodup_append_comm, List.singleton_append, ← hl]
    exact hn
  · intro x
    rw [← hmem, hl]
    simp only [List.mem_cons, List.mem_append]
    tauto
  · have hv := (hp.flatMap_right Arc.block).length_eq
    rw [h.total, List.flatMap_cons, List.length_append] at hv
    exact hv.symm

-- A link can be traversed in either direction. Its interior is disjoint
-- from the chosen bridge P. It can come from either original cycle.
def Link (K : List (Arc V)) (P : List V) (a b : V) (m : ℕ) : Prop :=
  ∃ e ∈ K, Clear P e ∧ Same a b e.src e.dst ∧ e.len = m

variable {K : List (Arc V)}

lemma Link.rev (h : Link K P a b n) : Link K P b a n := by
  obtain ⟨g, hg, hc, hh, hl⟩ := h
  exact ⟨g, hg, hc, by unfold Same at *; tauto, hl⟩

lemma Isolated.link (i : Isolated E F P x y) (h : Tour G S L E) (k : Tour G S L F)
    (ht : Ceiling G L) (ha : Apart E F) (he : e ∈ E) (hx : x ∈ e.mid)
    (hK : E ⊆ K) (kK : F ⊆ K)
    (hs : ∀ g ∈ E, g ≠ e → Unmatched F g → Clear P g) :
    ∀ g ∈ E, g ≠ e → Link K P g.src g.dst g.len := by
  classical
  intro g hg hne
  by_cases hc : Clear P g
  · exact ⟨g, hK hg, hc, .inl ⟨rfl, rfl⟩, rfl⟩
  have hm : ¬ Unmatched F g := fun hu => hc (hs g hg hne hu)
  unfold Unmatched at hm
  push Not at hm
  obtain ⟨j, hj, hp⟩ := hm
  exact ⟨j, kK hj, i.mate_clear h he hx hg hj hne hc hp, hp,
    congrArg (· + 1) (h.parallel_eq k ht ha hg hj hp).symm⟩

-- The union of the two decompositions has pairwise disjoint interiors.
structure Pool (G : SimpleGraph V) (S : Finset V) (K : List (Arc V)) : Prop where
  sound : ∀ e ∈ K, Sound G S e
  nodup : ∀ e ∈ K, e.mid.Nodup
  unique : ∀ e ∈ K, ∀ f ∈ K, ∀ z ∈ e.mid, z ∈ f.mid → e = f

lemma pool (h : Tour G S L E) (k : Tour G S L F) (ha : Apart E F) : Pool G S (E ++ F) := by
  constructor
  · intro g hg
    exact (List.mem_append.mp hg).elim (h.sound _) (k.sound _)
  · intro g hg
    exact (List.mem_append.mp hg).elim h.mid_nodup k.mid_nodup
  · intro g hg j hj z hz hz'
    rcases List.mem_append.mp hg with hg | hg <;> rcases List.mem_append.mp hj with hj | hj
    · exact h.unique hg hj hz hz'
    · exact (ha _ hg _ hj _ hz hz').elim
    · exact (ha _ hj _ hg _ hz' hz).elim
    · exact k.unique hg hj hz hz'

-- A vertex used to realize a route is either marked, or internal to
-- a clear arc with both endpoints on the route.
def Used (S : Finset V) (K : List (Arc V)) (P T : List V) (z : V) : Prop :=
  (z ∈ S ∧ z ∈ T) ∨ ∃ g ∈ K, Clear P g ∧ z ∈ g.mid ∧ g.src ∈ T ∧ g.dst ∈ T

lemma Used.mono {T U : List V} {z : V} (h : Used S K P T z) (hTU : T ⊆ U) :
    Used S K P U z := by
  rcases h with ⟨hs, ht⟩ | ⟨g, hg, hc, hz, h₁, h₂⟩
  · exact .inl ⟨hs, hTU ht⟩
  · exact .inr ⟨g, hg, hc, hz, hTU h₁, hTU h₂⟩

lemma Link.open_up (q : Pool G S K) (h : Link K P a b n) (T : List V)
    (ha : a ∉ T) (hb : b ∈ T) :
    b ∈ S ∧ ∃ l, Span G a l b ∧ l.length + 1 = n ∧ (a :: l).Nodup ∧
      ∀ z ∈ a :: l, Used S K P (a :: T) z ∧ ¬Used S K P T z := by
  obtain ⟨g, hg, hc, hp, rfl⟩ := h
  obtain ⟨hu, hv, hm, hs⟩ := q.sound _ hg
  have has : a ∈ S ∧ b ∈ S := by unfold Same at hp; grind
  have hmid : ∃ l, Span G a l b ∧ l.length + 1 = g.len ∧ l.Nodup ∧ l ⊆ g.mid := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g.mid, hs, rfl, q.nodup _ hg, List.Subset.refl _⟩
    · exact ⟨g.mid.reverse, hs.flip, by simp [Arc.len], List.nodup_reverse.mpr (q.nodup _ hg),
        fun _ hz => List.mem_reverse.mp hz⟩
  obtain ⟨l, hl, hl', hn, hsub⟩ := hmid
  refine ⟨has.2, l, hl, hl', List.nodup_cons.mpr
    ⟨fun hh => hm _ (hsub hh) has.1, hn⟩, ?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · refine ⟨.inl ⟨has.1, List.mem_cons_self⟩, ?_⟩
    rintro (⟨_, hh⟩ | ⟨j, hj, _, hh, _, _⟩)
    · exact ha hh
    · exact (q.sound _ hj).2.2.1 _ hh has.1
  · refine ⟨.inr ⟨g, hg, hc, hsub hz, ?_⟩, ?_⟩
    · unfold Same at hp
      simp only [List.mem_cons]
      grind
    · rintro (⟨hh, _⟩ | ⟨j, hj, _, hh, hu', hv'⟩)
      · exact hm _ (hsub hz) hh
      · have he := q.unique _ hg _ hj _ (hsub hz) hh
        subst j
        unfold Same at hp
        grind

lemma Route.inflate (q : Pool G S K) (h : Route (Link K P) a l b n)
    (hn : (a :: (l ++ [b])).Nodup) :
    ∃ t, Span G a t b ∧ t.length + 1 = n ∧ (a :: (t ++ [b])).Nodup ∧
      ∀ z ∈ a :: (t ++ [b]), Used S K P (a :: (l ++ [b])) z := by
  induction h with
  | @one a b m h =>
    obtain ⟨hb, t, ht, hlen, hnd, hu⟩ := h.open_up q [b]
      (List.nodup_cons.mp hn).1 List.mem_cons_self
    refine ⟨t, ht, hlen, ?_, ?_⟩
    · rw [← List.cons_append]
      refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩
      rintro z hz w hw rfl
      rw [List.mem_singleton] at hw
      subst z
      exact (hu _ hz).2 (.inl ⟨hb, List.mem_cons_self⟩)
    · intro z hz
      rw [← List.cons_append] at hz
      rcases List.mem_append.mp hz with h | h
      · exact (hu _ h).1
      · rw [List.mem_singleton] at h
        subst z
        exact .inl ⟨hb, by simp⟩
  | @more a b c l m n h _ ih =>
    have hn' := List.nodup_cons.mp hn
    obtain ⟨_, t, ht, hlen, hnd, hu⟩ := h.open_up q (b :: (l ++ [c])) hn'.1 List.mem_cons_self
    obtain ⟨r, hr, hrlen, hrnd, hv⟩ := ih hn'.2
    refine ⟨t ++ b :: r, ht.paste hr, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_cons]
      omega
    · rw [List.append_assoc, List.cons_append, ← List.cons_append]
      refine List.nodup_append.mpr ⟨hnd, hrnd, ?_⟩
      rintro z hz w hw rfl
      exact (hu _ hz).2 (hv _ hw)
    · intro z hz
      rw [List.append_assoc, List.cons_append, ← List.cons_append] at hz
      rcases List.mem_append.mp hz with h | h
      · exact (hu _ h).1
      · exact (hv _ h).mono (fun _ hm => List.mem_cons_of_mem _ hm)

-- Splitting at a bridge endpoint gives two arms from the marked vertices.
def Arm (G : SimpleGraph V) (e : Arc V) (x a : V) (m : ℕ) : Prop :=
  ∃ t, Span G a t x ∧ t.length + 1 = m ∧ t.Nodup ∧ ∀ z ∈ t, z ∈ e.mid ∧ z ≠ x

lemma arms (h : Tour G S L E) (he : e ∈ E) (hx : x ∈ e.mid) :
    ∃ m n, Arm G e x e.src m ∧ Arm G e x e.dst n ∧ m + n = e.len := by
  obtain ⟨l, r, hr⟩ := List.mem_iff_append.mp hx
  have hs := (h.sound _ he).2.2.2
  have hn := h.mid_nodup he
  rw [hr] at hs hn
  obtain ⟨hl, ht, hd⟩ := List.nodup_append.mp hn
  obtain ⟨hx', hr'⟩ := List.nodup_cons.mp ht
  refine ⟨_, _, ⟨l, hs.split.1, rfl, hl, ?_⟩, ⟨r.reverse, hs.split.2.flip, rfl,
    List.nodup_reverse.mpr hr', ?_⟩, ?_⟩
  · intro z hz
    rw [hr]
    exact ⟨List.mem_append_left _ hz, hd _ hz _ List.mem_cons_self⟩
  · intro z hz
    rw [List.mem_reverse] at hz
    rw [hr]
    exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hz), fun heq => hx' (heq ▸ hz)⟩
  · simp only [Arc.len, hr, List.length_append, List.length_cons, List.length_reverse]
    omega

lemma Used.off_bridge {T : List V} {z : V} (h : Used S K P T z) (hp : Avoid S P) :
    z ∉ P := by
  rintro hw
  rcases h with ⟨hs, _⟩ | ⟨g, _, hc, hz, _, _⟩
  · exact hp _ hw hs
  · exact hc _ hz hw

lemma Used.off_arc {T : List V} {z : V} (h : Used S K P T z) (q : Pool G S K)
    (he : e ∈ K) (hx : x ∈ e.mid) (hxp : x ∈ P) : z ∉ e.mid := by
  intro hw
  rcases h with ⟨hs, _⟩ | ⟨g, hg, hc, hz, _, _⟩
  · exact (q.sound _ he).2.2.1 _ hw hs
  · have hh := q.unique _ he _ hg _ hw hz
    subst g
    exact hc _ hx hxp

lemma nodup_join {s t : List V} (hs : s.Nodup) (ht : t.Nodup)
    (hd : ∀ z ∈ s, z ∉ t) : (s ++ t).Nodup := by
  refine List.nodup_append.mpr ⟨hs, ht, ?_⟩
  rintro z hz w hw rfl
  exact hd _ hz hw

lemma splice_bound {u v t : List V}
    (ht : Ceiling G L) (ha : Span G a u x) (hb : Span G b v y)
    (hp : Span G x r y) (hq : Span G a t b)
    (hn : ((a :: (t ++ [b])) ++ (v ++ (x :: (r ++ [y])).reverse ++ u.reverse)).Nodup) :
    u.length + 1 + (t.length + 1) + (v.length + 1) < L := by
  have hs := hq.paste (hb.paste (hp.flip.paste ha.flip))
  have hn' : (a :: (t ++ b :: (v ++ y :: (r.reverse ++ x :: u.reverse)))).Nodup := by
    simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil,
      List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using hn
  have hh := ht a _ hs hn'
  simp only [List.length_append, List.length_cons, List.length_reverse] at hh
  omega

-- Every route between the chosen ends gives a strict inequality: its
-- two arms and the route, together with the positive-length bridge,
-- form a closed walk with distinct vertices before the last step.
def Bounds (R : V → V → ℕ → Prop) (S : Finset V) (L : ℕ)
    (A B : V → ℕ → Prop) : Prop :=
  ∀ {a b : V} {l : List V} {i j n : ℕ},
    A a i → B b j → Full S a l b → Route R a l b n → i + n + j < L

lemma bounds (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L) (ha : Apart E F)
    (he : e ∈ E) (hf : f ∈ F) (hx : x ∈ e.mid) (hy : y ∈ f.mid)
    (hs : Span G x r y) (hn : (x :: (r ++ [y])).Nodup) (hav : Avoid S (x :: (r ++ [y])))
    (hel : Eligible E F e f) (hi : Isolated E F (x :: (r ++ [y])) x y) :
    Bounds (Link (E ++ F) (x :: (r ++ [y]))) S L (Arm G e x) (Arm G f y) := by
  let p := x :: (r ++ [y])
  have hxp : x ∈ p := List.mem_cons_self
  have hyp : y ∈ p := by simp [p]
  have he' : e ∈ E ++ F := List.mem_append_left _ he
  have hf' : f ∈ E ++ F := List.mem_append_right _ hf
  have q := pool h k ha
  intro a b l i j n hu hv hl hr
  obtain ⟨u, hu, rfl, hnu, hmu⟩ := hu
  obtain ⟨v, hv, rfl, hnv, hmv⟩ := hv
  obtain ⟨t, ht', rfl, hnt, hmt⟩ := hr.inflate q hl.1
  apply splice_bound ht hu hv hs ht'
  have huv : ∀ z ∈ u, z ∉ p := fun z hz hzp =>
    (hmu _ hz).2 (hi.only_end he hf hel hy hyp _ (hmu _ hz).1 hzp)
  have hvv : ∀ z ∈ v, z ∉ p := fun z hz hzp =>
    (hmv _ hz).2 (hi.swap.only_end hf he (hel.imp Parallel.symm And.symm)
      hx hxp _ (hmv _ hz).1 hzp)
  refine nodup_join hnt (nodup_join
    (nodup_join hnv (List.nodup_reverse.mpr hn) ?_) (List.nodup_reverse.mpr hnu) ?_) ?_
  · intro z hz ht''
    exact hvv _ hz (List.mem_reverse.mp ht'')
  · intro z hz ht''
    rw [List.mem_reverse] at ht''
    rcases List.mem_append.mp hz with h | h
    · exact ha _ he _ hf _ (hmu _ ht'').1 (hmv _ h).1
    · exact huv _ ht'' (List.mem_reverse.mp h)
  · intro z hz hh
    have hz' := hmt _ hz
    rcases List.mem_append.mp hh with hh | hh
    · rcases List.mem_append.mp hh with hh | hh
      · exact hz'.off_arc q hf' hy hyp (hmv _ hh).1
      · exact hz'.off_bridge hav (List.mem_reverse.mp hh)
    · exact hz'.off_arc q he' hx hxp (hmu _ (List.mem_reverse.mp hh)).1

-- Combinatorics of the two orders on S.

def SymmetricEdges (R : V → V → ℕ → Prop) : Prop := ∀ ⦃u v m⦄, R u v m → R v u m

lemma Route.mono (h : Route R a l b n) (f : ∀ u v m, R u v m → R' u v m) :
    Route R' a l b n := by
  induction h with
  | one e => exact .one (f _ _ _ e)
  | more e _ ih => exact .more (f _ _ _ e) ih

lemma Route.snoc (h : Route R a l b n) (g : R b c m) :
    Route R a (l ++ [b]) c (n + m) := by
  induction h with
  | one e => exact .more e (.one g)
  | more e _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .more e (ih g)

lemma Route.flip (h : Route R a l b n) (sr : SymmetricEdges R) :
    Route R b l.reverse a n := by
  induction h with
  | one e => exact .one (sr e)
  | more e _ ih =>
    rw [List.reverse_cons, Nat.add_comm]
    exact ih.snoc (sr e)

lemma Full.flip (h : Full S a l b) : Full S b l.reverse a := by
  have he : b :: (l.reverse ++ [a]) = (a :: (l ++ [b])).reverse := by simp
  unfold Full
  rw [he, List.nodup_reverse]
  exact ⟨h.1, fun z => List.mem_reverse.trans (h.2 z)⟩

variable {A B : V → ℕ → Prop} {i j u v : ℕ}

lemma Bounds.swap (h : Bounds R S L A B) (sr : SymmetricEdges R) :
    Bounds R S L B A := by
  intro a b l i j n h₁ h₂ hf hr
  have := h h₂ h₁ hf.flip (hr.flip sr)
  omega

lemma parallel_case (w : Bounds R S L A B) (sr : SymmetricEdges R)
    (ha : A a i) (hb : A b j) (hc : B c u) (hd : B d v)
    (he : Same a b c d) (hl : Full S a l b) (hp : Route R a l b n)
    (hs : i + j + n = L) (ht : u + v + n = L) : False := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := w ha hd hl hp
    have := w hb hc hl.flip (hp.flip sr)
    omega
  · have := w ha hc hl hp
    have := w hb hd hl.flip (hp.flip sr)
    omega

def Except (R : V → V → ℕ → Prop) (c d : V) (a b : V) (m : ℕ) : Prop :=
  R a b m ∧ ¬Same a b c d

lemma Route.forget (h : Route (Except R c d) a l b n) : Route R a l b n :=
  h.mono fun _ _ _ e => e.1

lemma Route.uncons (h : Route R a (b :: l) c n) :
    ∃ i j, R a b i ∧ Route R b l c j ∧ n = i + j := by
  cases h with
  | more he hr => exact ⟨_, _, he, hr, rfl⟩

lemma Route.last (h : Route R a [] b n) : R a b n := by
  cases h with
  | one he => exact he

lemma middle_order (hl : Full S a l b) (hp : Route (Except R c d) a l b n)
    (ht : S.card ≤ 5) (hc : c ∈ S) (hd : d ∈ S) (hcd : c ≠ d)
    (h₁ : a ≠ c) (h₂ : a ≠ d) (h₃ : b ≠ c) (h₄ : b ≠ d) :
    ∃ z, l = [c, z, d] ∨ l = [d, z, c] := by
  have hc' := (hl.2 c).mpr hc
  have hd' := (hl.2 d).mpr hd
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄, false_or] at hc' hd'
  have ht' := hl.card
  cases l with
  | nil => simp at hc'
  | cons p l =>
    obtain ⟨_, _, _, hp, _⟩ := hp.uncons
    cases l with
    | nil => simp_all
    | cons q l =>
      obtain ⟨_, _, hpq, hp, _⟩ := hp.uncons
      have hne : ¬Same p q c d := hpq.2
      cases l with
      | nil =>
        simp at hc' hd'
        unfold Same at hne
        grind
      | cons s l =>
        have hlen : l = [] := by
          simp only [List.length_cons] at ht'
          exact List.length_eq_zero_iff.mp (by omega)
        subst l
        obtain ⟨_, _, hqs, _, _⟩ := hp.uncons
        have hne' : ¬Same q s c d := hqs.2
        refine ⟨q, ?_⟩
        simp at hc' hd' ⊢
        unfold Same at hne hne'
        grind

lemma Full.perm (h : Full S a l b) (hp : (a :: (l ++ [b])).Perm (c :: (r ++ [d]))) :
    Full S c r d :=
  ⟨hp.nodup h.1, fun z => hp.mem_iff.symm.trans (h.2 z)⟩

lemma Full.exchange {z : V} (h : Full S a [c,z,d] b) : Full S a [c,z,b] d :=
  h.perm (.cons _ (.cons _ (.cons _ (.swap _ _ _))))

lemma Full.move {z : V} (h : Full S a [c,z,d] b) : Full S a [c,b,z] d :=
  h.perm (.cons _ (.cons _ (List.perm_middle (l₁ := [z,d]) (l₂ := []) (a := b))))

lemma Full.fifth {z t : V} (h : Full S a [c,z,d] b) (k : Full S c [a,t,b] d) : t = z := by
  have hh := (h.2 t).mpr ((k.2 t).mp (by simp))
  have hn := k.1
  simp at hn hh
  grind

-- In the disjoint case the only two orders, up to reversing the paths,
-- are a c z d b paired with c a z b d or c b z a d.
lemma five_case {z : V} (w : Bounds R S L A B) (sr : SymmetricEdges R)
    (ha : A a i) (hb : A b j) (hc : B c u) (hd : B d v)
    (hl : Full S a [c,z,d] b) (hp : Route R a [c,z,d] b m)
    (hq : Route R c [a,z,b] d n ∨ Route R c [b,z,a] d n)
    (hs : i + j + m = L) (ht : u + v + n = L) : False := by
  obtain ⟨_, _, p₁, hp1, rfl⟩ := hp.uncons
  obtain ⟨_, _, p₂, hp2, rfl⟩ := hp1.uncons
  obtain ⟨_, _, p₃, hp3, rfl⟩ := hp2.uncons
  have p₄ := hp3.last
  have hr : Full S b [d,z,c] a := hl.flip
  rcases hq with hq | hq
  · obtain ⟨_, _, q₁, hq1, rfl⟩ := hq.uncons
    obtain ⟨_, _, q₂, hq2, rfl⟩ := hq1.uncons
    obtain ⟨_, _, q₃, hq3, rfl⟩ := hq2.uncons
    have q₄ := hq3.last
    have h₁ := w ha hd hl.exchange (.more p₁ (.more p₂ (.more q₃ (.one q₄))))
    have h₂ := w hb hc hr.exchange
      (.more (sr p₄) (.more (sr p₃) (.more (sr q₂) (.one (sr q₁)))))
    omega
  · obtain ⟨_, _, q₁, hq1, rfl⟩ := hq.uncons
    obtain ⟨_, _, q₂, hq2, rfl⟩ := hq1.uncons
    obtain ⟨_, _, q₃, hq3, rfl⟩ := hq2.uncons
    have q₄ := hq3.last
    have h₁ := w ha hd hl.move (.more p₁ (.more q₁ (.more q₂ (.one p₃))))
    have h₂ := w hb hc hr.move
      (.more (sr p₄) (.more (sr q₄) (.more (sr q₃) (.one (sr p₂)))))
    omega

lemma five_orders {z t : V} (w : Bounds R S L A B) (sr : SymmetricEdges R)
    (ha : A a i) (hb : A b j) (hc : B c u) (hd : B d v)
    (hl : Full S a [c,z,d] b) (hp : Route R a [c,z,d] b m)
    (hk : Full S c r d) (hq : Route R c r d n)
    (hr : r = [a,t,b] ∨ r = [b,t,a])
    (hs : i + j + m = L) (ht : u + v + n = L) : False := by
  apply five_case w sr ha hb hc hd hl hp _ hs ht
  rcases hr with rfl | rfl
  · rw [← hl.fifth hk]
    exact .inl hq
  · have hk' : Full S c [a,t,b] d :=
      hk.perm (.cons _ ((List.reverse_perm [b,t,a]).symm.append_right [d]))
    rw [← hl.fifth hk']
    exact .inr hq

lemma unmatched_case (w : Bounds R S L A B) (sr : SymmetricEdges R) (hsize : S.card ≤ 5)
    (ha : A a i) (hb : A b j) (hc : B c u) (hd : B d v)
    (hl : Full S a l b) (hp : Route (Except R c d) a l b m)
    (hk : Full S c r d) (hq : Route (Except R a b) c r d n)
    (hs : i + j + m = L) (ht : u + v + n = L) : False := by
  have p := hp.forget
  have q := hq.forget
  by_cases h₁ : a = c
  · subst c
    have := w hb hc hl.flip (p.flip sr)
    have := w ha hd hk q
    omega
  by_cases h₂ : a = d
  · subst d
    have := w hb hd hl.flip (p.flip sr)
    have := w ha hc hk.flip (q.flip sr)
    omega
  by_cases h₃ : b = c
  · subst c
    have := w ha hc hl p
    have := w hb hd hk q
    omega
  by_cases h₄ : b = d
  · subst d
    have := w ha hd hl p
    have := w hb hc hk.flip (q.flip sr)
    omega
  obtain ⟨z, hz⟩ := middle_order hl hp hsize hk.ends.1 hk.ends.2.1 hk.ends.2.2 h₁ h₂ h₃ h₄
  obtain ⟨t, ht'⟩ := middle_order hk hq hsize hl.ends.1 hl.ends.2.1 hl.ends.2.2
    (Ne.symm h₁) (Ne.symm h₃) (Ne.symm h₂) (Ne.symm h₄)
  rcases hz with rfl | rfl
  · exact five_orders w sr ha hb hc hd hl p hk q ht' hs ht
  · exact five_orders w sr hb ha hc hd hl.flip (p.flip sr) hk q ht'.symm (by omega) ht

lemma Unmatched.except (hm : Unmatched E f) (he : e ∈ E)
    (hr : R e.src e.dst n) : Except R f.dst f.src e.src e.dst n := by
  refine ⟨hr, fun hh => hm _ he ?_⟩
  unfold Parallel Same
  unfold Same at hh
  grind

lemma obstruct (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L)
    (ha : Apart E F) (h₂ : 2 ≤ S.card)
    (hs : Span G x r y) (hn : (x :: (r ++ [y])).Nodup) (hav : Avoid S (x :: (r ++ [y])))
    (hm : Marks E F x y) (hi : Isolated E F (x :: (r ++ [y])) x y) :
    5 < S.card ∧ ∃ e ∈ E, ∃ f ∈ F, Unmatched F e ∧ Unmatched E f ∧
      x ∈ e.mid ∧ y ∈ f.mid := by
  obtain ⟨e, he, f, hf, hel, hx, hy⟩ := hm
  let P := x :: (r ++ [y])
  let W := Link (E ++ F) P
  have sr : SymmetricEdges W := fun _ _ _ h => Link.rev h
  have w : Bounds W S L (Arm G e x) (Arm G f y) :=
    bounds h k ht ha he hf hx hy hs hn hav hel hi
  obtain ⟨j, i, hb, ha', heq⟩ := arms h he hx
  obtain ⟨v, u, hd, hc, hfq⟩ := arms k hf hy
  have hE : E ⊆ E ++ F := fun _ hg => List.mem_append_left _ hg
  have hF : F ⊆ E ++ F := fun _ hg => List.mem_append_right _ hg
  have p := hi.link h k ht ha he hx hE hF
  have q := hi.swap.link k h ht ha.symm hf hy hF hE
  rcases hel with hp | ⟨heu, hfu⟩
  · exfalso
    have hp' : Same e.dst e.src f.dst f.src := by
      unfold Parallel Same at hp
      unfold Same
      tauto
    have eq : e.len = f.len := congrArg (· + 1) (h.parallel_eq k ht ha he hf hp)
    rcases hi.side h f he hx with hh | hh
    · obtain ⟨l, n, hl, hr, hlen⟩ := h.rest h₂ he (p hh)
      exact parallel_case w sr ha' hb hc hd hp' hl hr (by omega) (by omega)
    · obtain ⟨l, n, hl, hr, hlen⟩ := k.rest h₂ hf (q hh)
      exact parallel_case (w.swap sr) sr hc hd ha' hb hp'.symm hl hr (by omega) (by omega)
  · refine ⟨?_, e, he, f, hf, heu, hfu, hx, hy⟩
    by_contra! h₅
    have pp := p (hi.unmatched_side h he hf hx hy (by simp) hfu)
    have qq := q (hi.swap.unmatched_side k hf he hy hx List.mem_cons_self heu)
    obtain ⟨l, n, hl, hr, hlen⟩ := h.rest (R := Except W f.dst f.src) h₂ he
      (fun g hg hn => hfu.except hg (pp _ hg hn))
    obtain ⟨l', n', hl', hr', hlen'⟩ := k.rest (R := Except W e.dst e.src) h₂ hf
      (fun g hg hn => heu.except hg (qq _ hg hn))
    exact unmatched_case w sr h₅ ha' hb hc hd hl hr hl' hr' (by omega) (by omega)

end SevenIntersections

namespace SevenIntersections

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
  {E F K : List (Arc V)} {e f g j : Arc V} {a b c d x y : V}
  {l r P : List V} {D : V → Prop} {M : V → V → Prop}

-- Paths in a prescribed region. Joining two such paths need not
-- preserve simplicity, so we remove repetitions before minimizing.
def Via (G : SimpleGraph V) (D : V → Prop) (a b : V) : Prop :=
  ∃ p : G.Walk a b, ∀ v ∈ p.support, D v

lemma Via.trans (h : Via G D a b) (k : Via G D b c) : Via G D a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  exact ⟨p.append q, fun v hv => ((p.mem_support_append_iff q).mp hv).elim (hp v) (hq v)⟩

lemma Via.symm (h : Via G D a b) : Via G D b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun v hv => hp v (by simpa using hv)⟩

lemma Via.of_chain (h : l.IsChain G.Adj) (hd : ∀ z ∈ l, D z) (ha : a ∈ l) (hb : b ∈ l) :
    Via G D a b := by
  classical
  let p := Walk.ofSupport l (List.ne_nil_of_mem ha) h
  have he : p.support = l := Walk.support_ofSupport _ h
  have hn : ∀ z ∈ l, Via G D (l.head (List.ne_nil_of_mem ha)) z := by
    intro z hz
    have hz' : z ∈ p.support := he.symm ▸ hz
    exact ⟨p.takeUntil z hz', fun w hw => hd w (he ▸ p.support_takeUntil_subset_support hz' hw)⟩
  exact (hn a ha).symm.trans (hn b hb)

lemma Via.candidate (h : Via G D a b) (hm : M a b) : ∃ l, Candidate G D M l := by
  classical
  obtain ⟨p, hp⟩ := h
  exact ⟨p.bypass.support, p.bypass.isChain_adj_support, p.bypass_isPath.support_nodup,
    fun v hv => hp _ (p.support_bypass_subset_support hv), a, p.bypass.start_mem_support, b,
    p.bypass.end_mem_support, hm⟩

-- All the graph-theoretic hypotheses used after compression.
structure Scene (G : SimpleGraph V) (S : Finset V) (L : ℕ) (E F : List (Arc V)) : Prop where
  left : Tour G S L E
  right : Tour G S L F
  top : Ceiling G L
  apart : Apart E F
  two : 2 ≤ S.card
  large : S.card < L
  connected : ∀ a ∉ S, ∀ b ∉ S, Via G (fun z => z ∉ S) a b

lemma Scene.swap (s : Scene G S L E F) : Scene G S L F E :=
  ⟨s.right, s.left, s.top, s.apart.symm, s.two, s.large, s.connected⟩

lemma Scene.both (s : Scene G S L E F) : Pool G S (E ++ F) :=
  pool s.left s.right s.apart

lemma Scene.choose (s : Scene G S L E F) (hD : ∀ z, D z → z ∉ S)
    (h : Via G D a b) (hm : Marks E F a b) :
    5 < S.card ∧ ∃ (x y : V) (r : List V), Span G x r y ∧ (x :: (r ++ [y])).Nodup ∧
      (∀ z ∈ x :: (r ++ [y]), D z) ∧ Isolated E F (x :: (r ++ [y])) x y ∧
      ∃ e ∈ E, ∃ f ∈ F, Unmatched F e ∧ Unmatched E f ∧ x ∈ e.mid ∧ y ∈ f.mid := by
  obtain ⟨x, y, r, hs, hn, hd, hm', hi⟩ := minimize
    (fun h k => Marks.ne h k s.apart) (h.candidate hm)
  obtain ⟨ht, hh⟩ := obstruct s.left s.right s.top s.apart s.two hs hn
    (fun z hz => hD z (hd _ hz)) hm' hi
  exact ⟨ht, x, y, r, hs, hn, hd, hi, hh⟩

lemma Scene.cross (s : Scene G S L E F) :
    5 < S.card ∧ ∃ (x y : V) (r : List V), Span G x r y ∧ (x :: (r ++ [y])).Nodup ∧
      Avoid S (x :: (r ++ [y])) ∧ Isolated E F (x :: (r ++ [y])) x y ∧
      ∃ e ∈ E, ∃ f ∈ F, Unmatched F e ∧ Unmatched E f ∧ x ∈ e.mid ∧ y ∈ f.mid := by
  obtain ⟨a, b, hm⟩ := marks_exist s.left s.right s.top s.apart s.large
  obtain ⟨e, he, f, hf, _, ha, hb⟩ := id hm
  exact s.choose (fun _ h => h) (s.connected a ((s.left.sound _ he).2.2.1 _ ha)
    b ((s.right.sound _ hf).2.2.1 _ hb)) hm

-- Even a walk between two parallel copies has to encounter the
-- interior of an unmatched arc of each colour.
lemma Scene.barrier (s : Scene G S L E F) (he : e ∈ E) (hf : f ∈ F) (hp : Parallel e f)
    (ha : a ∈ e.mid) (hb : b ∈ f.mid) (hD : ∀ z, D z → z ∉ S) (h : Via G D a b) :
    (∃ i ∈ E, Unmatched F i ∧ ∃ z ∈ i.mid, D z) ∧
    (∃ j ∈ F, Unmatched E j ∧ ∃ z ∈ j.mid, D z) := by
  obtain ⟨_, x, y, r, _, _, hd, _, i, hi, j, hj, hu, hv, hx, hy⟩ :=
    s.choose hD h ⟨e, he, f, hf, .inl hp, ha, hb⟩
  exact ⟨⟨i, hi, hu, x, hx, hd _ List.mem_cons_self⟩,
    ⟨j, hj, hv, y, hy, hd _ (by simp)⟩⟩

-- A bridge exposed at its two ends, possibly crossing other arcs.
structure Passage (G : SimpleGraph V) (S : Finset V) (e f : Arc V)
    (x : V) (r : List V) (y : V) : Prop where
  span : Span G x r y
  simple : (x :: (r ++ [y])).Nodup
  avoid : Avoid S (x :: (r ++ [y]))
  ne : e ≠ f
  left : x ∈ e.mid
  right : y ∈ f.mid
  onlyL : ∀ z ∈ e.mid, z ∈ x :: (r ++ [y]) → z = x
  onlyR : ∀ z ∈ f.mid, z ∈ x :: (r ++ [y]) → z = y

def Single (E F : List (Arc V)) (g : Arc V) : Prop :=
  (g ∈ E ∧ Unmatched F g) ∨ (g ∈ F ∧ Unmatched E g)

lemma Single.mem (h : Single E F g) : g ∈ E ++ F :=
  List.mem_append.mpr (h.imp And.left And.left)

lemma Single.swap (h : Single E F g) : Single F E g := Or.symm h

lemma Single.diff (h : Single E F g) (he : e ∈ E) (hf : f ∈ F) (hp : Parallel e f) :
    g ≠ e ∧ g ≠ f := by
  have hee : Parallel e e := .inl ⟨rfl, rfl⟩
  have hff : Parallel f f := .inl ⟨rfl, rfl⟩
  constructor
  · rintro rfl
    exact h.elim (fun k => k.2 _ hf hp) (fun k => k.2 _ he hee)
  · rintro rfl
    exact h.elim (fun k => k.2 _ hf hff) (fun k => k.2 _ he hp.symm)

def Exposes (K : List (Arc V)) (B : Arc V → Prop) (e f : Arc V) (P : List V) : Prop :=
  ∀ g ∈ K, B g → g ≠ e → g ≠ f → Clear P g

-- Start on a specified arc and stop at the first eligible arc.
lemma Scene.first (s : Scene G S L E F) (he : e ∈ E ++ F) (hne : e.mid ≠ [])
    (B : Arc V → Prop) (hB : ∃ f ∈ E ++ F, B f ∧ f ≠ e ∧ f.mid ≠ []) :
    ∃ f ∈ E ++ F, B f ∧ ∃ x r y, Passage G S e f x r y ∧
      Exposes (E ++ F) B e f (x :: (r ++ [y])) := by
  let K := E ++ F
  let M := fun u v => u ∈ e.mid ∧ ∃ f ∈ K, B f ∧ f ≠ e ∧ v ∈ f.mid
  have sep : ∀ {a b c d}, M a b → M c d → a ≠ d := by
    intro a b c d h k eq
    obtain ⟨_, g, hg, _, hne, hd⟩ := k
    exact hne (s.both.unique _ hg _ he _ hd (eq ▸ h.1))
  have init : ∃ l, Candidate G (fun z => z ∉ S) M l := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨f, hf, hb, hd, hh⟩ := hB
    obtain ⟨b, hbf⟩ := List.exists_mem_of_ne_nil _ hh
    exact (s.connected a ((s.both.sound _ he).2.2.1 _ ha)
      b ((s.both.sound _ hf).2.2.1 _ hbf)).candidate ⟨ha, f, hf, hb, hd, hbf⟩
  obtain ⟨x, y, r, hs, hn, hd, ⟨hx, f, hf, hb, hne, hy⟩, hi⟩ := minimize sep init
  have hl : ∀ z ∈ e.mid, z ∈ x :: (r ++ [y]) → z = x :=
    fun z hz hz' => (hi z hz' y (by simp) ⟨hz, f, hf, hb, hne, hy⟩).1
  have hr : ∀ g ∈ K, B g → g ≠ e → ∀ z ∈ g.mid, z ∈ x :: (r ++ [y]) → z = y :=
    fun g hg h h' z hz hz' => (hi x List.mem_cons_self z hz' ⟨hx, g, hg, h, h', hz⟩).2
  refine ⟨f, hf, hb, x, r, y, ⟨hs, hn, hd, Ne.symm hne, hx, hy, hl, hr _ hf hb hne⟩, ?_⟩
  intro g hg h h' hh z hz hz'
  have eq := hr _ hg h h' z hz hz'
  exact hh (s.both.unique _ hg _ hf _ hz (eq.symm ▸ hy))

end SevenIntersections

namespace SevenIntersections

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
  {E F K : List (Arc V)} {e f g j : Arc V} {a b c d x y : V}
  {l r P : List V} {D : V → Prop}

-- A path may touch one member of a parallel pair. Its other
-- member can then be used in either tour, with unchanged length.
def Spare (E F : List (Arc V)) (P : List V) : Prop :=
  ∀ i ∈ E, ∀ j ∈ F, Parallel i j → Clear P i ∨ Clear P j

structure OpenAt (E F : List (Arc V)) (e f : Arc V) (P : List V) : Prop where
  spare : Spare E F P
  exposed : Exposes (E ++ F) (Single E F) e f P

lemma OpenAt.swap (h : OpenAt E F e f P) : OpenAt F E e f P where
  spare := fun j hj i hi hp => (h.spare i hi j hj hp.symm).symm
  exposed := fun i _ hi => h.exposed i hi.swap.mem hi.swap

lemma Scene.main_passage (s : Scene G S L E F) :
    5 < S.card ∧ ∃ e ∈ E, ∃ f ∈ F, Unmatched F e ∧ Unmatched E f ∧
      ∃ x r y, Passage G S e f x r y ∧ OpenAt E F e f (x :: (r ++ [y])) := by
  obtain ⟨ht, x, y, r, hs, hn, hd, hi, e, he, f, hf, hu, hv, hx, hy⟩ := s.cross
  have hne : e ≠ f := by rintro rfl; exact s.apart _ he _ hf _ hx hx
  have hel : Eligible E F e f := .inr ⟨hu, hv⟩
  refine ⟨ht, e, he, f, hf, hu, hv, x, r, y, ⟨hs, hn, hd, hne, hx, hy,
    hi.only_end he hf hel hy (by simp),
    hi.swap.only_end hf he (.inr ⟨hv, hu⟩) hx List.mem_cons_self⟩, ?_, ?_⟩
  · intro i hi' j hj hp
    by_cases h : Clear (x :: (r ++ [y])) i
    · exact .inl h
    exact .inr (hi.mate_clear s.left he hx hi' hj
      (by rintro rfl; exact hu _ hj hp) h hp)
  · rintro i _ (⟨hi', hm⟩ | ⟨hi', hm⟩) hne hne'
    · exact hi.unmatched_side s.left he hf hx hy (by simp) hv _ hi' hne hm
    · exact hi.swap.unmatched_side s.right hf he hy hx List.mem_cons_self hu _ hi' hne' hm

-- A region meeting at most one unmatched arc cannot join two copies.
lemma Scene.at_most_one (s : Scene G S L E F) (he : e ∈ E) (hf : f ∈ F) (hp : Parallel e f)
    (ha : a ∈ e.mid) (hb : b ∈ f.mid) (hD : ∀ z, D z → z ∉ S) (h : Via G D a b)
    (one : ∀ i, Single E F i → ∀ z ∈ i.mid, D z → i = g) : False := by
  obtain ⟨⟨i, hi, hu, x, hx, hdx⟩, ⟨j, hj, hv, y, hy, hdy⟩⟩ :=
    s.barrier he hf hp ha hb hD h
  have eq := (one i (.inl ⟨hi, hu⟩) _ hx hdx).trans (one j (.inr ⟨hj, hv⟩) _ hy hdy).symm
  subst j
  exact s.apart _ hi _ hj _ hx hx

def Paired (E F : List (Arc V)) (e : Arc V) : Prop :=
  (e ∈ E ∧ ∃ f ∈ F, Parallel e f) ∨ (e ∈ F ∧ ∃ f ∈ E, Parallel e f)

lemma Paired.mem (h : Paired E F e) : e ∈ E ++ F := List.mem_append.mpr (h.imp And.left And.left)

lemma Paired.not_single (h : Paired E F e) (hi : Single E F g) : g ≠ e := by
  rcases h with ⟨he, f, hf, hp⟩ | ⟨he, f, hf, hp⟩
  · exact (hi.diff he hf hp).1
  · exact (hi.swap.diff he hf hp).1

lemma Scene.access (s : Scene G S L E F) (he : Paired E F e) (hne : e.mid ≠ [])
    (B : Arc V → Prop) (hB : ∀ i, Single E F i → B i) :
    ∃ g ∈ E ++ F, B g ∧ ∃ x r y, Passage G S e g x r y ∧
      OpenAt E F e g (x :: (r ++ [y])) ∧ Exposes (E ++ F) B e g (x :: (r ++ [y])) := by
  obtain ⟨_, i, hi, _, _, hu, _, a, _, _, hpass, _⟩ := s.main_passage
  have hs : Single E F i := .inl ⟨hi, hu⟩
  obtain ⟨g, hg, hbg, x, r, y, h, ho⟩ := s.first he.mem hne B
    ⟨i, hs.mem, hB _ hs, he.not_single hs, List.ne_nil_of_mem hpass.left⟩
  refine ⟨g, hg, hbg, x, r, y, h, ⟨?_, fun k hk hh => ho _ hk (hB _ hh)⟩, ho⟩
  intro u hu v hv hp
  by_contra! hc
  unfold Clear at hc
  push Not at hc
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hc
  refine s.at_most_one (g := g) hu hv hp ha hb h.avoid
    (Via.of_chain h.span (fun z hz => hz) ha' hb') ?_
  intro k hk z hz hz'
  by_contra hk'
  exact ho k hk.mem (hB _ hk) (he.not_single hk) hk' _ hz hz'

-- A direct passage has no further contact at all with either tour.
def Direct (K : List (Arc V)) (e g : Arc V) (P : List V) : Prop :=
  ∀ i ∈ K, i ≠ e → i ≠ g → Clear P i

lemma Scene.direct (s : Scene G S L E F) (he : Paired E F e) (hne : e.mid ≠ []) :
    ∃ g ∈ E ++ F, ∃ x r y, Passage G S e g x r y ∧
      OpenAt E F e g (x :: (r ++ [y])) ∧ Direct (E ++ F) e g (x :: (r ++ [y])) := by
  obtain ⟨g, hg, _, x, r, y, h, ho, hd⟩ := s.access he hne (fun _ => True) (by simp)
  exact ⟨g, hg, x, r, y, h, ho, fun i hi => hd i hi trivial⟩

lemma Passage.no_first (h : Passage G S e g x r y) (hd : Direct (E ++ F) e g (x :: (r ++ [y])))
    (he : Paired E F e) (hi : Single E F j) (hz : a ∈ j.mid) (ha : a ∈ x :: r) : False := by
  have hm : a ∈ x :: (r ++ [y]) := by
    rw [← List.cons_append]
    exact List.mem_append_left _ ha
  by_cases hj : j = g
  · subst j
    have eq := h.onlyR _ hz hm
    have hn := h.simple
    rw [← List.cons_append, List.nodup_append] at hn
    exact hn.2.2 _ ha _ List.mem_cons_self eq
  exact hd _ hi.mem (he.not_single hi) hj _ hz hm

-- Direct passages out of two parallel copies cannot end on
-- the same unmatched arc, nor can they meet even once.
lemma Scene.separate (s : Scene G S L E F)
    (he : e ∈ E) (hf : f ∈ F) (hp : Parallel e f)
    (h : Passage G S e g x r y) (k : Passage G S f j a l b)
    (hd : Direct (E ++ F) e g (x :: (r ++ [y])))
    (kd : Direct (E ++ F) f j (a :: (l ++ [b]))) (hg : Single E F g) (hj : Single E F j) :
    g ≠ j ∧ ∀ z ∈ x :: (r ++ [y]), z ∉ a :: (l ++ [b]) := by
  have paired : Paired E F e := .inl ⟨he, f, hf, hp⟩
  have paired' : Paired E F f := .inr ⟨hf, e, he, hp.symm⟩
  have ne : g ≠ j := by
    rintro rfl
    let D := fun z => z ∈ x :: (r ++ [y]) ∨ z ∈ g.mid ∨ z ∈ a :: (l ++ [b])
    have hm := (s.both.sound _ hg.mem).2.2
    have hm' : g.mid.IsChain G.Adj := hm.2.of_cons.left_of_append
    have hD : ∀ z, D z → z ∉ S :=
      fun z hz => hz.elim (h.avoid z) (fun hh => hh.elim (hm.1 z) (k.avoid z))
    have h₁ : Via G D x y := Via.of_chain h.span (fun _ hz => .inl hz)
      List.mem_cons_self (by simp)
    have h₂ : Via G D y b := Via.of_chain hm' (fun _ hz => .inr (.inl hz)) h.right k.right
    have h₃ : Via G D b a := Via.of_chain k.span (fun _ hz => .inr (.inr hz))
      (by simp) List.mem_cons_self
    refine s.at_most_one (g := g) he hf hp h.left k.left hD (h₁.trans (h₂.trans h₃)) ?_
    intro i hi z hz hz'
    by_contra hne
    rcases hz' with hh | hh | hh
    · exact hd _ hi.mem (paired.not_single hi) hne _ hz hh
    · exact hne (s.both.unique _ hi.mem _ hg.mem _ hz hh)
    · exact kd _ hi.mem (paired'.not_single hi) hne _ hz hh
  refine ⟨ne, ?_⟩
  intro z hz hz'
  have hzy : z ≠ y := by
    rintro rfl
    exact kd _ hg.mem (paired'.not_single hg) ne _ h.right hz'
  have hzp : z ∈ x :: r := by
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at hz
    exact hz.resolve_right hzy
  let D := fun w => w ∈ x :: r ∨ w ∈ a :: (l ++ [b])
  have hD : ∀ w, D w → w ∉ S := by
    intro w hw
    rcases hw with hh | hh
    · exact h.avoid _ (by rw [← List.cons_append]; exact List.mem_append_left _ hh)
    · exact k.avoid _ hh
  have hs := h.span
  unfold Span at hs
  rw [← List.cons_append] at hs
  have h₁ : Via G D x z := Via.of_chain hs.left_of_append (fun _ hw => .inl hw)
    List.mem_cons_self hzp
  have h₂ : Via G D z a := Via.of_chain k.span (fun _ hw => .inr hw) hz' List.mem_cons_self
  refine s.at_most_one (g := j) he hf hp h.left k.left hD (h₁.trans h₂) ?_
  intro i hi w hw hw'
  by_contra hne
  exact hw'.elim (h.no_first hd paired hi hw) (kd _ hi.mem (paired'.not_single hi) hne _ hw)

end SevenIntersections

namespace SevenIntersections

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
  {E F K : List (Arc V)} {e f g j : Arc V} {a b c d x y z : V}
  {l r P Q : List V} {i n m u v : ℕ}

-- Close a simple path by another path whose interior is disjoint.
lemma close_route (ht : Ceiling G L) (q : Pool G S K) (h : Route (Link K P) a l b n)
    (hn : (a :: (l ++ [b])).Nodup) (hs : Span G a r b) (hr : r.Nodup)
    (hd : ∀ z ∈ r, ¬ Used S K P (a :: (l ++ [b])) z) : n + (r.length + 1) ≤ L := by
  obtain ⟨t, h₁, rfl, h₂, hu⟩ := h.inflate q hn
  have hw := h₁.paste hs.flip
  have hf : (a :: (t ++ b :: r.reverse)).Nodup := by
    have hnd := nodup_join h₂ (List.nodup_reverse.mpr hr)
      (fun z hz hz' => hd _ (List.mem_reverse.mp hz') (hu _ hz))
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using hnd
  have hc := ht _ _ hw hf
  simp only [List.length_append, List.length_cons, List.length_reverse] at hc
  omega

lemma close_edge (ht : Ceiling G L) (q : Pool G S K) (he : e ∈ K)
    (hp : Same a b e.src e.dst) (h : Route (Link K e.mid) a l b n)
    (hn : (a :: (l ++ [b])).Nodup) : n + e.len ≤ L := by
  have he' := (q.sound _ he).2.2.2
  have hd : ∀ z ∈ e.mid, ¬ Used S K e.mid (a :: (l ++ [b])) z :=
    fun _ hz hu => hu.off_arc q he hz hz hz
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_route ht q h hn he' (q.nodup _ he) hd
  · have hl := close_route ht q h hn he'.flip (List.nodup_reverse.mpr (q.nodup _ he))
      (fun _ hz => hd _ (List.mem_reverse.mp hz))
    simpa only [Arc.len, List.length_reverse] using hl

def Zone (e f : Arc V) (P : List V) (z : V) : Prop := z ∈ e.mid ∨ z ∈ f.mid ∨ z ∈ P

lemma Passage.avoided (h : Passage G S e f x r y) (q : Pool G S K)
    (he : e ∈ K) (hf : f ∈ K) {T : List V} (hu : Used S K P T z)
    (hs : x :: (r ++ [y]) ⊆ P) (hz : Zone e f (x :: (r ++ [y])) z) : False := by
  rcases hz with hz | hz | hz
  · exact hu.off_arc q he h.left (hs List.mem_cons_self) hz
  · exact hu.off_arc q hf h.right (hs (by simp)) hz
  rcases hu with ⟨hx, _⟩ | ⟨_, _, hc, hw, _, _⟩
  · exact h.avoid _ hz hx
  · exact hc _ hw (hs hz)

-- A path through a bridge uses one arm from each of its two arcs.
-- We retain a description of its interior for a second simultaneous splice.
lemma Passage.form (h : Passage G S e f x r y) (q : Pool G S K)
    (he : e ∈ K) (hf : f ∈ K) (ha : Arm G e x a m) (hb : Arm G f y b n) :
    ∃ t, Span G a t b ∧ t.Nodup ∧ Avoid S t ∧ m + n < t.length + 1 ∧
      ∀ z ∈ t, Zone e f (x :: (r ++ [y])) z := by
  obtain ⟨s, hs, rfl, hns, hms⟩ := ha
  obtain ⟨t, ht, rfl, hnt, hmt⟩ := hb
  let P := x :: (r ++ [y])
  have hp : Span G a ((s ++ P) ++ t.reverse) b := by
    simpa only [P, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
      hs.paste (h.span.paste ht.flip)
  have mem : ∀ z ∈ (s ++ P) ++ t.reverse, Zone e f P z := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (List.mem_append.mp hz).elim (fun h => .inl (hms _ h).1) (fun h => .inr (.inr h))
    · exact .inr (.inl (hmt _ (List.mem_reverse.mp hz)).1)
  refine ⟨_, hp, nodup_join (nodup_join hns h.simple ?_) (List.nodup_reverse.mpr hnt) ?_,
    ?_, ?_, mem⟩
  · intro z hz hz'
    exact (hms _ hz).2 (h.onlyL _ (hms _ hz).1 hz')
  · intro z hz hz'
    have ht' := hmt _ (List.mem_reverse.mp hz')
    rcases List.mem_append.mp hz with hz | hz
    · exact h.ne (q.unique _ he _ hf _ (hms _ hz).1 ht'.1)
    · exact ht'.2 (h.onlyR _ ht'.1 hz)
  · intro z hz
    rcases mem _ hz with hz | hz | hz
    · exact (q.sound _ he).2.2.1 _ hz
    · exact (q.sound _ hf).2.2.1 _ hz
    · exact h.avoid _ hz
  · simp only [P, List.length_append, List.length_cons, List.length_nil, List.length_reverse]
    omega

lemma Passage.bound (h : Passage G S e f x r y) (ht : Ceiling G L) (q : Pool G S K)
    (he : e ∈ K) (hf : f ∈ K) (ha : Arm G e x a m) (hb : Arm G f y b n)
    (hr : Route (Link K (x :: (r ++ [y]))) a l b i) (hn : (a :: (l ++ [b])).Nodup) :
    m + i + n < L := by
  obtain ⟨t, hs, hnd, _, hl, hm⟩ := h.form q he hf ha hb
  have hh := close_route ht q hr hn hs hnd (fun z hz hu =>
    h.avoided q he hf hu (List.Subset.refl _) (hm _ hz))
  omega

lemma Pool.different (q : Pool G S K) (he : e ∈ K) (hf : f ∈ K)
    (hne : e ≠ f) (hx : x ∈ e.mid) (hy : x ∈ f.mid) : False :=
  hne (q.unique _ he _ hf _ hx hy)

lemma disjoint_zones (q : Pool G S K) (he : e ∈ K) (hf : f ∈ K) (hg : g ∈ K) (hj : j ∈ K)
    (h₁ : e ≠ f) (h₂ : e ≠ j) (h₃ : g ≠ f) (h₄ : g ≠ j)
    (hd : Direct K e g P) (kd : Direct K f j Q)
    (hdis : ∀ z ∈ P, z ∉ Q) (hz : Zone e g P z) (hz' : Zone f j Q z) : False := by
  rcases hz with h | h | h <;> rcases hz' with k | k | k
  · exact q.different he hf h₁ h k
  · exact q.different he hj h₂ h k
  · exact kd _ he h₁ h₂ _ h k
  · exact q.different hg hf h₃ h k
  · exact q.different hg hj h₄ h k
  · exact kd _ hg h₃ h₄ _ h k
  · exact hd _ hf h₁.symm h₃.symm _ k h
  · exact hd _ hj h₂.symm h₄.symm _ k h
  · exact hdis _ h k

-- Both splicings turn at a common endpoint a of the parallel pair.
-- The complementary route from b to c must omit a.
lemma double_bound {x' y' : V} {r' : List V}
    (ht : Ceiling G L) (q : Pool G S K) (he : e ∈ K) (hf : f ∈ K) (hg : g ∈ K) (hj : j ∈ K)
    (h : Passage G S e g x r y) (k : Passage G S f j x' r' y')
    (hd : ∀ z, Zone e g (x :: (r ++ [y])) z → Zone f j (x' :: (r' ++ [y'])) z → False)
    (ha : Arm G e x a m) (hb : Arm G g y b n) (ha' : Arm G f x' a u) (hc : Arm G j y' c v)
    (has : a ∈ S)
    (hr : Route (Link K ((x :: (r ++ [y])) ++ (x' :: (r' ++ [y'])))) b l c i)
    (hn : (a :: b :: (l ++ [c])).Nodup) : m + n + u + v + i < L := by
  obtain ⟨t, hs, hnd, hAv, hl, hm⟩ := h.form q he hg ha hb
  obtain ⟨w, hw, hwnd, hAw, hwlen, hwm⟩ := k.form q hf hj ha' hc
  have hs' := hs.flip.paste hw
  have hnod : (t.reverse ++ a :: w).Nodup := by
    refine nodup_join (List.nodup_reverse.mpr hnd)
      (List.nodup_cons.mpr ⟨fun h => hAw _ h has, hwnd⟩) ?_
    intro z hz hz'
    rw [List.mem_reverse] at hz
    rcases List.mem_cons.mp hz' with rfl | hz'
    · exact hAv _ hz has
    · exact hd _ (hm _ hz) (hwm _ hz')
  have hns := List.nodup_cons.mp hn
  have res : i + ((t.reverse ++ a :: w).length + 1) ≤ L := by
    refine close_route ht q hr hns.2 hs' hnod ?_
    intro z hz hu
    rcases List.mem_append.mp hz with hz | hz
    · exact h.avoided q he hg hu (fun _ h => List.mem_append_left _ h)
        (hm _ (List.mem_reverse.mp hz))
    rcases List.mem_cons.mp hz with rfl | hz
    · rcases hu with ⟨_, h⟩ | ⟨i, hi, _, hz, _, _⟩
      · exact hns.1 h
      · exact (q.sound _ hi).2.2.1 _ hz has
    · exact k.avoided q hf hj hu (fun _ h => List.mem_append_right _ h) (hwm _ hz)
  rw [List.length_append, List.length_reverse, List.length_cons] at res
  omega

end SevenIntersections

namespace SevenIntersections

-- Undirected edges on the common vertices, which we number by naturals.
abbrev Edge := ℕ × ℕ

def edge (a b : ℕ) : Edge := (min a b, max a b)

lemma edge_eq {a b c d : ℕ} : edge a b = edge c d ↔ Same a b c d := by
  simp only [edge, Prod.mk.injEq, Same]
  omega

def touches (e : Edge) (a : ℕ) : Prop := a = e.1 ∨ a = e.2

lemma touches_edge {a b c : ℕ} : touches (edge a b) c ↔ c = a ∨ c = b := by
  simp only [touches, edge]
  omega

def steps (a : ℕ) : List ℕ → List Edge
  | [] => []
  | b :: l => edge a b :: steps b l

def trail (a : ℕ) (l : List ℕ) (b : ℕ) := steps a (l ++ [b])

def polygon : List ℕ → List Edge
  | [] => []
  | a :: l => trail a l a

def cost (w : Edge → ℕ) (p : List Edge) := (p.map w).sum

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
  {E F K : List (Arc V)} {e f g j : Arc V} {U W : List Edge}
  {P : List V} {x y : V} {a b c d : ℕ} {l : List ℕ}

def label (r : V → ℕ) (e : Arc V) := edge (r e.src) (r e.dst)

def Layout (S : Finset V) (E F : List (Arc V)) (U W : List Edge) : Prop :=
  ∃ r : V → ℕ, Set.InjOn r ↑S ∧ (E.map (label r)).Perm U ∧ (F.map (label r)).Perm W

lemma Layout.swap (h : Layout S E F U W) : Layout S F E W U := by
  obtain ⟨r, hi, he, hf⟩ := h
  exact ⟨r, hi, hf, he⟩

lemma tag_eq (q : Pool G S K) {r : V → ℕ} (hi : Set.InjOn r ↑S)
    (he : e ∈ K) (hf : f ∈ K) : label r e = label r f ↔ Parallel e f := by
  have h := q.sound _ he
  have k := q.sound _ hf
  rw [label, label, edge_eq]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact .inl ⟨hi h.1 k.1 ha, hi h.2.1 k.2.1 hb⟩
    · exact .inr ⟨hi h.1 k.2.1 ha, hi h.2.1 k.1 hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact .inl ⟨congrArg _ ha, congrArg _ hb⟩
    · exact .inr ⟨congrArg _ ha, congrArg _ hb⟩

-- One weight per undirected edge, even when both tours contain it.
structure Chart (G : SimpleGraph V) (S : Finset V) (L : ℕ)
    (E F : List (Arc V)) (U W : List Edge) where
  scene : Scene G S L E F
  num : V → ℕ
  read : ℕ → V
  w : Edge → ℕ
  inj : Set.InjOn num ↑S
  back : ∀ z ∈ S, read (num z) = z
  red : (E.map (label num)).Perm U
  blue : (F.map (label num)).Perm W
  pos : ∀ t, 0 < w t
  weight : ∀ i ∈ E ++ F, w (label num i) = i.len
  redND : (E.map (label num)).Nodup
  blueND : (F.map (label num)).Nodup

lemma make_chart (s : Scene G S L E F) (h : Layout S E F U W)
    (hu : U.Nodup) (hw : W.Nodup) : Nonempty (Chart G S L E F U W) := by
  classical
  obtain ⟨r, hi, hp, hq⟩ := h
  have he := hp.symm.nodup hu
  have hf := hq.symm.nodup hw
  have one : ∀ i ∈ E ++ F, ∀ j ∈ E ++ F, label r i = label r j → i.len = j.len := by
    intro i hi' j hj' htag
    have hh := (tag_eq s.both hi hi' hj').mp htag
    rcases List.mem_append.mp hi' with h | h <;> rcases List.mem_append.mp hj' with k | k
    · rw [List.inj_on_of_nodup_map he h k htag]
    · exact congrArg (· + 1) (s.left.parallel_eq s.right s.top s.apart h k hh)
    · exact congrArg (· + 1) (s.right.parallel_eq s.left s.top s.apart.symm h k hh)
    · rw [List.inj_on_of_nodup_map hf h k htag]
  have weights : ∀ t, ∃ m : ℕ, 0 < m ∧ ∀ i ∈ E ++ F, label r i = t → m = i.len := by
    intro t
    by_cases h : ∃ i ∈ E ++ F, label r i = t
    · obtain ⟨i, hi', rfl⟩ := h
      exact ⟨i.len, Nat.succ_pos _, fun j hj eq => one _ hi' _ hj eq.symm⟩
    · exact ⟨1, Nat.one_pos, fun i hi' eq => (h ⟨i, hi', eq⟩).elim⟩
  choose w hw' using weights
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card from lt_of_lt_of_le (by decide) s.two)
  let : Nonempty V := ⟨a⟩
  exact ⟨s, r, Function.invFunOn r ↑S, w, hi, fun _ hz => hi.leftInvOn_invFunOn hz,
    hp, hq, fun t => (hw' t).1, fun i hi' => (hw' _).2 _ hi' rfl, he, hf⟩

variable (T : Chart G S L E F U W)

lemma Chart.tag (he : e ∈ E ++ F) (hf : f ∈ E ++ F) :
    label T.num e = label T.num f ↔ Parallel e f := tag_eq T.scene.both T.inj he hf

lemma Chart.mem_left {t : Edge} :
    t ∈ U ↔ ∃ i ∈ E, label T.num i = t := T.red.mem_iff.symm.trans List.mem_map

lemma Chart.mem_right {t : Edge} :
    t ∈ W ↔ ∃ i ∈ F, label T.num i = t := T.blue.mem_iff.symm.trans List.mem_map

lemma Chart.mem {t : Edge} :
    t ∈ U ++ W ↔ ∃ i ∈ E ++ F, label T.num i = t := by
  have h : ((E ++ F).map (label T.num)).Perm (U ++ W) := by
    rw [List.map_append]
    exact T.red.append T.blue
  exact h.mem_iff.symm.trans List.mem_map

lemma Chart.red_only (he : e ∈ E) (hm : Unmatched F e) :
    label T.num e ∈ U ∧ label T.num e ∉ W := by
  refine ⟨T.mem_left.mpr ⟨e, he, rfl⟩, ?_⟩
  intro hw
  obtain ⟨f, hf, ht⟩ := T.mem_right.mp hw
  exact hm _ hf ((T.tag (List.mem_append_left _ he) (List.mem_append_right _ hf)).mp ht.symm)

lemma Chart.blue_only (hf : f ∈ F) (hm : Unmatched E f) :
    label T.num f ∈ W ∧ label T.num f ∉ U := by
  refine ⟨T.mem_right.mpr ⟨f, hf, rfl⟩, ?_⟩
  intro hu
  obtain ⟨e, he, ht⟩ := T.mem_left.mp hu
  exact hm _ he ((T.tag (List.mem_append_right _ hf) (List.mem_append_left _ he)).mp ht.symm)

def UniqueEdge (U W : List Edge) (t : Edge) := (t ∈ U ∧ t ∉ W) ∨ (t ∈ W ∧ t ∉ U)

lemma Chart.single (he : e ∈ E ++ F) :
    UniqueEdge U W (label T.num e) ↔ Single E F e := by
  constructor
  · rintro (⟨hu, hw⟩ | ⟨hw, hu⟩)
    · have h := (List.mem_append.mp he).resolve_right
        (fun hh => hw (T.mem_right.mpr ⟨e, hh, rfl⟩))
      exact .inl ⟨h, fun i hi hp => hw (T.mem_right.mpr
        ⟨_, hi, ((T.tag he (List.mem_append_right _ hi)).mpr hp).symm⟩)⟩
    · have h := (List.mem_append.mp he).resolve_left
        (fun hh => hu (T.mem_left.mpr ⟨e, hh, rfl⟩))
      exact .inr ⟨h, fun i hi hp => hu (T.mem_left.mpr
        ⟨_, hi, ((T.tag he (List.mem_append_left _ hi)).mpr hp).symm⟩)⟩
  · rintro (⟨he, hm⟩ | ⟨he, hm⟩)
    · exact .inl (T.red_only he hm)
    · exact .inr (T.blue_only he hm)

lemma Chart.inject (he : Single E F e) (hf : f ∈ E ++ F)
    (h : label T.num e = label T.num f) : e = f := by
  have hp := (T.tag he.mem hf).mp h
  rcases he with ⟨he, hm⟩ | ⟨he, hm⟩ <;> rcases List.mem_append.mp hf with hf | hf
  · exact List.inj_on_of_nodup_map T.redND he hf h
  · exact (hm _ hf hp).elim
  · exact (hm _ hf hp).elim
  · exact List.inj_on_of_nodup_map T.blueND he hf h

lemma Chart.total {M : List (Arc V)} {A : List Edge} (hm : Tour G S L M)
    (hs : M ⊆ E ++ F) (hp : (M.map (label T.num)).Perm A) : cost T.w A = L := by
  unfold SevenIntersections.cost
  rw [← (hp.map T.w).sum_eq, List.map_map]
  refine Eq.trans ?_ hm.total
  have h : M.map (T.w ∘ label T.num) = M.map Arc.len :=
    List.map_congr_left (fun i hi => T.weight _ (hs hi))
  rw [h]
  clear h hp hm hs
  induction M with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]
    rfl

lemma Chart.at_vertex (he : e ∈ E ++ F) (ha : touches (label T.num e) a) :
    T.read a ∈ S ∧ T.num (T.read a) = a := by
  have h := T.scene.both.sound _ he
  rcases touches_edge.mp ha with rfl | rfl
  · rw [T.back _ h.1]
    exact ⟨h.1, rfl⟩
  · rw [T.back _ h.2.1]
    exact ⟨h.2.1, rfl⟩

lemma Chart.decode (he : e ∈ E ++ F) (hh : edge a b = label T.num e) :
    Same (T.read a) (T.read b) e.src e.dst := by
  have h := T.scene.both.sound _ he
  rcases edge_eq.mp hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨T.back _ h.1, T.back _ h.2.1⟩
  · exact .inr ⟨T.back _ h.2.1, T.back _ h.1⟩

lemma Chart.route (h : ∀ t ∈ trail a l b, ∃ i ∈ K, label T.num i = t ∧
    Clear P i ∧ i ∈ E ++ F) :
    Route (Link K P) (T.read a) (l.map T.read) (T.read b) (cost T.w (trail a l b)) ∧
    ∀ z ∈ a :: (l ++ [b]), T.num (T.read z) = z := by
  have localEdge : ∀ i j, (∃ q ∈ K, label T.num q = edge i j ∧ Clear P q ∧ q ∈ E ++ F) →
      Link K P (T.read i) (T.read j) (T.w (edge i j)) ∧
      T.num (T.read i) = i ∧ T.num (T.read j) = j := by
    rintro i j ⟨q, hq, hq', hc, hin⟩
    exact ⟨⟨q, hq, hc, T.decode hin hq'.symm, by rw [← hq', T.weight _ hin]⟩,
      (T.at_vertex hin (hq'.symm ▸ touches_edge.mpr (.inl rfl) : touches (label T.num q) i)).2,
      (T.at_vertex hin (hq'.symm ▸ touches_edge.mpr (.inr rfl) : touches (label T.num q) j)).2⟩
  induction l generalizing a with
  | nil =>
    obtain ⟨h₁, h₂, h₃⟩ := localEdge a b (h _ List.mem_cons_self)
    refine ⟨?_, by simp [h₂, h₃]⟩
    simpa [trail, steps, SevenIntersections.cost] using Route.one h₁
  | cons z l ih =>
    obtain ⟨h₁, h₂, _⟩ := localEdge a z (h _ List.mem_cons_self)
    have htail : ∀ t ∈ trail z l b, ∃ i ∈ K, label T.num i = t ∧ Clear P i ∧ i ∈ E ++ F :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨hr, hd⟩ := ih htail
    refine ⟨?_, ?_⟩
    · exact Route.more h₁ hr
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h₂
      · exact hd _ hi

lemma Chart.distinct (hn : (a :: (l ++ [b])).Nodup)
    (h : ∀ z ∈ a :: (l ++ [b]), T.num (T.read z) = z) :
    (T.read a :: (l.map T.read ++ [T.read b])).Nodup := by
  have hd : ((a :: (l ++ [b])).map T.read).Nodup :=
    hn.map_on (fun i hi j hj eq => (h i hi).symm.trans ((congrArg _ eq).trans (h j hj)))
  simpa only [List.map_cons, List.map_nil, List.map_append] using hd

end SevenIntersections

namespace SevenIntersections

-- The finite problem. The functions p and q give the lengths of the
-- two arms of each split edge, indexed by its endpoints.
def Parts (w : Edge → ℕ) (e : Edge) (p : ℕ → ℕ) : Prop :=
  p e.1 + p e.2 = w e ∧ 0 < p e.1 ∧ 0 < p e.2

def Usable (U W : List Edge) (e f i : Edge) : Prop :=
  i ∈ U ++ W ∧ ((i ≠ e ∧ i ≠ f) ∨ (i ∈ U ∧ i ∈ W))

def PathTest (U W : List Edge) (e f : Edge) (a : ℕ) (l : List ℕ) (b : ℕ) : Prop :=
  touches e a ∧ touches f b ∧ (a :: (l ++ [b])).Nodup ∧
  ∀ i ∈ trail a l b, Usable U W e f i

def Possible (U W : List Edge) (w : Edge → ℕ) (L : ℕ) (e f : Edge) : Prop :=
  ∃ p q, Parts w e p ∧ Parts w f q ∧
    ∀ {a l b}, PathTest U W e f a l b → p a + cost w (trail a l b) + q b < L

def Around (U W : List Edge) (a : ℕ) (l : List ℕ) (b : ℕ) : Prop :=
  (a :: (l ++ [b])).Nodup ∧ edge a b ∈ U ++ W ∧
    ∀ i ∈ trail a l b, i ∈ U ++ W ∧ i ≠ edge a b

def TwoTest (U W : List Edge) (e g j : Edge) (a b : ℕ) (l : List ℕ) (c : ℕ) : Prop :=
  touches e a ∧ touches g b ∧ touches j c ∧ (a :: b :: (l ++ [c])).Nodup ∧
    ∀ i ∈ trail b l c, i ∈ U ++ W ∧ i ≠ e ∧ i ≠ g ∧ i ≠ j

def Together (U W : List Edge) (w : Edge → ℕ) (L : ℕ) (e g j : Edge) : Prop :=
  ∃ p q r s, Parts w e p ∧ Parts w g q ∧ Parts w e r ∧ Parts w j s ∧
    ∀ {a b l c}, TwoTest U W e g j a b l c →
      p a + q b + r a + s c + cost w (trail b l c) < L

structure Rules (U W : List Edge) (w : Edge → ℕ) (L : ℕ) : Prop where
  pos : ∀ i, 0 < w i
  red : cost w U = L
  blue : cost w W = L
  cycle : ∀ {a l b}, Around U W a l b → cost w (trail a l b) + w (edge a b) ≤ L
  cross : ∃ e ∈ U, e ∉ W ∧ ∃ f ∈ W, f ∉ U ∧ Possible U W w L e f
  access : ∀ e ∈ U, e ∈ W → w e ≠ 1 → ∃ g, UniqueEdge U W g ∧ Possible U W w L e g
  twins : ∀ e ∈ U, e ∈ W → w e ≠ 1 →
    ∃ g ∈ U ++ W, g ≠ e ∧ Possible U W w L e g ∧
    ∃ j ∈ U ++ W, j ≠ e ∧ Possible U W w L e j ∧
    (UniqueEdge U W g → UniqueEdge U W j → g ≠ j ∧ Together U W w L e g j)

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
  {E F K : List (Arc V)} {e f g j : Arc V} {U W : List Edge}
  {P r : List V} {x y : V} {a b c d : ℕ} {l : List ℕ}

lemma Tour.distinct_ends (h : Tour G S L E) (h₂ : 2 ≤ S.card) (he : e ∈ E) :
    e.src ≠ e.dst := by
  obtain ⟨_, _, hf, _, _⟩ := h.rest (R := fun _ _ _ => True) h₂ he (by simp)
  exact hf.ends.2.2.symm

variable (T : Chart G S L E F U W)

lemma Chart.halves (he : e ∈ E ++ F) (hx : x ∈ e.mid) :
    ∃ p, Parts T.w (label T.num e) p ∧
      ∀ i, touches (label T.num e) i → Arm G e x (T.read i) (p i) := by
  have s := T.scene
  have h := s.both.sound _ he
  have ne : T.num e.src ≠ T.num e.dst := by
    intro eq
    have hh := T.inj h.1 h.2.1 eq
    exact (List.mem_append.mp he).elim (fun h => s.left.distinct_ends s.two h hh)
      (fun h => s.right.distinct_ends s.two h hh)
  obtain ⟨m, n, hu, hv, hs⟩ : ∃ m n, Arm G e x e.src m ∧ Arm G e x e.dst n ∧
      m + n = e.len := (List.mem_append.mp he).elim
        (fun h => arms s.left h hx) (fun h => arms s.right h hx)
  let p := fun i => if i = T.num e.src then m else n
  have h₁ : p (T.num e.src) = m := if_pos rfl
  have h₂ : p (T.num e.dst) = n := if_neg ne.symm
  refine ⟨p, ?_, ?_⟩
  · have hm : 0 < m := by obtain ⟨_, _, rfl, _⟩ := hu; exact Nat.succ_pos _
    have hn : 0 < n := by obtain ⟨_, _, rfl, _⟩ := hv; exact Nat.succ_pos _
    rw [Parts, T.weight _ he]
    rcases le_total (T.num e.src) (T.num e.dst) with hle | hle
    · simp only [label, edge, min_eq_left hle, max_eq_right hle, h₁, h₂]
      exact ⟨hs, hm, hn⟩
    · simp only [label, edge, min_eq_right hle, max_eq_left hle, h₁, h₂]
      exact ⟨(Nat.add_comm _ _).trans hs, hn, hm⟩
  · intro i hi
    rcases touches_edge.mp hi with rfl | rfl
    · rwa [T.back _ h.1, h₁]
    · rwa [T.back _ h.2.1, h₂]

lemma Chart.cycle (h : Around U W a l b) :
    cost T.w (trail a l b) + T.w (edge a b) ≤ L := by
  obtain ⟨hn, he, hw⟩ := h
  obtain ⟨e, he, ht⟩ := T.mem.mp he
  have hh : ∀ t ∈ trail a l b, ∃ i ∈ E ++ F, label T.num i = t ∧
      Clear e.mid i ∧ i ∈ E ++ F := by
    intro t h
    obtain ⟨hm, hne⟩ := hw _ h
    obtain ⟨i, hi, hi'⟩ := T.mem.mp hm
    refine ⟨_, hi, hi', ?_, hi⟩
    intro z hz hz'
    have eq := T.scene.both.unique _ hi _ he _ hz hz'
    exact hne (hi'.symm.trans ((congrArg _ eq).trans ht))
  obtain ⟨hr, hd⟩ := T.route hh
  rw [← ht, T.weight _ he]
  exact close_edge T.scene.top T.scene.both he (T.decode he ht.symm) hr (T.distinct hn hd)

lemma Chart.available (ho : OpenAt E F e f P) {t : Edge}
    (ht : Usable U W (label T.num e) (label T.num f) t) :
    ∃ i ∈ E ++ F, label T.num i = t ∧ Clear P i ∧ i ∈ E ++ F := by
  by_cases h : t ∈ U ∧ t ∈ W
  · obtain ⟨i, hi, hi'⟩ := T.mem_left.mp h.1
    obtain ⟨j, hj, hj'⟩ := T.mem_right.mp h.2
    have h₁ := List.mem_append_left F hi
    have h₂ := List.mem_append_right E hj
    rcases ho.spare i hi j hj ((T.tag h₁ h₂).mp (hi'.trans hj'.symm)) with hc | hc
    · exact ⟨_, h₁, hi', hc, h₁⟩
    · exact ⟨_, h₂, hj', hc, h₂⟩
  obtain ⟨i, hi, rfl⟩ := T.mem.mp ht.1
  have hs : Single E F i := by
    rw [← T.single hi, UniqueEdge]
    have hm := List.mem_append.mp ht.1
    tauto
  obtain ⟨h₁, h₂⟩ := ht.2.resolve_right h
  exact ⟨_, hi, rfl, ho.exposed _ hi hs (fun eq => h₁ (congrArg _ eq))
    (fun eq => h₂ (congrArg _ eq)), hi⟩

lemma Chart.possible (he : e ∈ E ++ F) (hf : f ∈ E ++ F) (h : Passage G S e f x r y)
    (ho : OpenAt E F e f (x :: (r ++ [y]))) :
    Possible U W T.w L (label T.num e) (label T.num f) := by
  obtain ⟨p, hp, h₁⟩ := T.halves he h.left
  obtain ⟨q, hq, h₂⟩ := T.halves hf h.right
  refine ⟨p, q, hp, hq, ?_⟩
  rintro a l b ⟨ha, hb, hn, hc⟩
  obtain ⟨hr, hd⟩ := T.route (fun t ht => T.available ho (hc t ht))
  exact h.bound T.scene.top T.scene.both he hf (h₁ _ ha) (h₂ _ hb) hr (T.distinct hn hd)

lemma Chart.diff (he : e ∈ E ++ F) (hf : f ∈ E ++ F) (h : Passage G S e f x r y)
    (ho : OpenAt E F e f (x :: (r ++ [y]))) : label T.num f ≠ label T.num e := by
  intro eq
  have hp := (T.tag hf he).mp eq
  have hh : ¬ Clear (x :: (r ++ [y])) e := fun hc => hc _ h.left List.mem_cons_self
  have hk : ¬ Clear (x :: (r ++ [y])) f := fun hc => hc _ h.right (by simp)
  rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp hf with hf | hf
  · exact h.ne (List.inj_on_of_nodup_map T.redND he hf eq.symm)
  · exact (ho.spare _ he _ hf hp.symm).elim hh hk
  · exact (ho.spare _ hf _ he hp).elim hk hh
  · exact h.ne (List.inj_on_of_nodup_map T.blueND he hf eq.symm)

end SevenIntersections

namespace SevenIntersections

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
  {E F : List (Arc V)} {e f g j : Arc V} {U W : List Edge}
  {r r' : List V} {x y x' y' : V} {t : Edge}

variable (T : Chart G S L E F U W)

lemma Chart.together (he : e ∈ E) (hf : f ∈ F) (hp : Parallel e f)
    (h : Passage G S e g x r y) (k : Passage G S f j x' r' y')
    (hd : Direct (E ++ F) e g (x :: (r ++ [y])))
    (kd : Direct (E ++ F) f j (x' :: (r' ++ [y']))) (hg : Single E F g) (hj : Single E F j) :
    label T.num g ≠ label T.num j ∧
      Together U W T.w L (label T.num e) (label T.num g) (label T.num j) := by
  let P := x :: (r ++ [y])
  let Q := x' :: (r' ++ [y'])
  have he' := List.mem_append_left F he
  have hf' := List.mem_append_right E hf
  have eq := (T.tag he' hf').mpr hp
  obtain ⟨hne, hdis⟩ := T.scene.separate he hf hp h k hd kd hg hj
  have hef : e ≠ f := fun hh => T.scene.apart _ he _ hf _ h.left (hh ▸ h.left)
  have hzone := fun z => disjoint_zones (z := z) T.scene.both he' hf' hg.mem hj.mem
    hef (hj.diff he hf hp).1.symm (hg.diff he hf hp).2 hne hd kd hdis
  obtain ⟨p, hp', h₁⟩ := T.halves he' h.left
  obtain ⟨q, hq, h₂⟩ := T.halves hg.mem h.right
  obtain ⟨u, hu, h₃⟩ := T.halves hf' k.left
  obtain ⟨v, hv, h₄⟩ := T.halves hj.mem k.right
  rw [← eq] at hu h₃
  refine ⟨fun hh => hne (T.inject hg hj.mem hh), p, q, u, v, hp', hq, hu, hv, ?_⟩
  rintro a b l c ⟨ha, hb, hc, hn, hw⟩
  have hr : ∀ t ∈ trail b l c, ∃ i ∈ E ++ F, label T.num i = t ∧
      Clear (P ++ Q) i ∧ i ∈ E ++ F := by
    intro t ht
    obtain ⟨hm, hne, hng, hnj⟩ := hw _ ht
    obtain ⟨i, hi, rfl⟩ := T.mem.mp hm
    have hP := hd _ hi (fun hh => hne (congrArg _ hh)) (fun hh => hng (congrArg _ hh))
    have hQ := kd _ hi (fun hh => hne ((congrArg _ hh).trans eq.symm))
      (fun hh => hnj (congrArg _ hh))
    exact ⟨_, hi, rfl, fun z hz hz' => (List.mem_append.mp hz').elim (hP _ hz) (hQ _ hz), hi⟩
  obtain ⟨hr', hdec⟩ := T.route hr
  have has := T.at_vertex he' ha
  have hn' : (T.read a :: T.read b :: (l.map T.read ++ [T.read c])).Nodup := by
    apply T.distinct (l := b :: l) hn
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact has.2
    exact hdec _ hz
  exact double_bound T.scene.top T.scene.both he' hf' hg.mem hj.mem h k hzone
    (h₁ _ ha) (h₂ _ hb) (h₃ _ ha) (h₄ _ hc) has.1 hr' hn'

lemma Chart.copies (hu : t ∈ U) (hw : t ∈ W) (hne : T.w t ≠ 1) :
    ∃ e ∈ E, ∃ f ∈ F, label T.num e = t ∧ label T.num f = t ∧ Parallel e f ∧
      e.mid ≠ [] ∧ f.mid ≠ [] := by
  obtain ⟨e, he, heq⟩ := T.mem_left.mp hu
  obtain ⟨f, hf, hfq⟩ := T.mem_right.mp hw
  have he' := List.mem_append_left F he
  have hf' := List.mem_append_right E hf
  refine ⟨_, he, _, hf, heq, hfq, (T.tag he' hf').mp (heq.trans hfq.symm), ?_, ?_⟩
  · intro h
    exact hne (by rw [← heq, T.weight _ he', Arc.len, h]; rfl)
  · intro h
    exact hne (by rw [← hfq, T.weight _ hf', Arc.len, h]; rfl)

lemma Chart.rules : Rules U W T.w L := by
  have s := T.scene
  refine ⟨T.pos, T.total s.left (fun _ h => List.mem_append_left _ h) T.red,
    T.total s.right (fun _ h => List.mem_append_right _ h) T.blue, fun h => T.cycle h,
    ?_, ?_, ?_⟩
  · obtain ⟨_, e, he, f, hf, hu, hv, x, r, y, h, ho⟩ := s.main_passage
    obtain ⟨he', he''⟩ := T.red_only he hu
    obtain ⟨hf', hf''⟩ := T.blue_only hf hv
    exact ⟨_, he', he'', _, hf', hf'', T.possible (List.mem_append_left _ he)
      (List.mem_append_right _ hf) h ho⟩
  · intro t hu hw hne
    obtain ⟨e, he, f, hf, rfl, _, hp, hn, _⟩ := T.copies hu hw hne
    have hh : Paired E F e := .inl ⟨he, f, hf, hp⟩
    obtain ⟨g, hg, hs, x, r, y, h, ho, _⟩ := s.access hh hn (Single E F) (fun _ h => h)
    exact ⟨_, (T.single hg).mpr hs, T.possible hh.mem hg h ho⟩
  · intro t hu hw hne
    obtain ⟨e, he, f, hf, rfl, hfq, hp, hn, hn'⟩ := T.copies hu hw hne
    have hh : Paired E F e := .inl ⟨he, f, hf, hp⟩
    have hk : Paired E F f := .inr ⟨hf, e, he, hp.symm⟩
    obtain ⟨g, hg, x, r, y, h, ho, hd⟩ := s.direct hh hn
    obtain ⟨j, hj, x', r', y', k, ko, kd⟩ := s.direct hk hn'
    have hdiff := T.diff hk.mem hj k ko
    have hposs := T.possible hk.mem hj k ko
    rw [hfq] at hdiff hposs
    exact ⟨_, T.mem.mpr ⟨_, hg, rfl⟩, T.diff hh.mem hg h ho, T.possible hh.mem hg h ho,
      _, T.mem.mpr ⟨_, hj, rfl⟩, hdiff, hposs,
      fun h₁ h₂ => T.together he hf hp h k hd kd ((T.single hg).mp h₁) ((T.single hj).mp h₂)⟩

-- The only finite conclusion needed for a given pair of orders.
def Excluded (U W : List Edge) : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {S : Finset V} {L : ℕ} {E F : List (Arc V)},
    Scene G S L E F → Layout S E F U W → False

lemma exclude {U W : List Edge} (hu : U.Nodup) (hw : W.Nodup)
    (h : ∀ w L, Rules U W w L → False) : Excluded U W := by
  intro V G S L E F s layout
  obtain ⟨T⟩ := make_chart s layout hu hw
  exact h _ _ T.rules

end SevenIntersections

namespace SevenIntersections

-- A certificate lists routes through a bridge and ordinary cycles.
-- It proves that their combined length exceeds the sum of the lengths
-- of a specified number of red and blue tours. Multiplicities are
-- represented by repeated entries.
structure Line where
  a : ℕ
  l : List ℕ
  b : ℕ

structure Cert where
  paths : List Line
  cycles : List Line
  red : ℕ
  blue : ℕ

def pair (s t : Line) : Cert := ⟨[s,t], [], 1, 1⟩

-- A token is either an arm (first coordinate 0 or 1) or a whole
-- edge (first coordinate shifted by two).
def whole (g : Edge) : Edge := (g.1 + 2, g.2)

def splitEdge (e f g : Edge) : List Edge :=
  if g == e then [(0,e.1),(0,e.2)] else
  if g == f then [(1,f.1),(1,f.2)] else [whole g]

def splitList (e f : Edge) (p : List Edge) := p.flatMap (splitEdge e f)

def along (e f : Edge) (s : Line) : List Edge :=
  (0,s.a) :: (1,s.b) :: splitList e f (trail s.a s.l s.b)

def around (e f : Edge) (s : Line) : List Edge :=
  splitList e f (edge s.a s.b :: trail s.a s.l s.b)

def copies (p : List Edge) : ℕ → List Edge
  | 0 => []
  | n+1 => p ++ copies p n

def Cert.used (C : Cert) (e f : Edge) :=
  C.paths.flatMap (along e f) ++ C.cycles.flatMap (around e f)

def Cert.need (C : Cert) (U W : List Edge) (e f : Edge) :=
  copies (splitList e f U) C.red ++ copies (splitList e f W) C.blue

-- Match the tokens that can have excess length over one. For unit
-- edges it suffices to check the total number of tokens at the end.
def covers (unit : List Edge) (paid : List Edge) : List Edge → Bool
  | [] => true
  | i :: rest =>
    if unit.contains i then covers unit paid rest
    else paid.contains i && covers unit (paid.erase i) rest

instance (e : Edge) (a : ℕ) : Decidable (touches e a) := by unfold touches; infer_instance
instance (U W : List Edge) (e f i : Edge) : Decidable (Usable U W e f i) := by
  unfold Usable
  infer_instance
instance (U W : List Edge) (e f : Edge) (a : ℕ) (l : List ℕ) (b : ℕ) :
    Decidable (PathTest U W e f a l b) := by unfold PathTest; infer_instance
instance (U W : List Edge) (a : ℕ) (l : List ℕ) (b : ℕ) :
    Decidable (Around U W a l b) := by unfold Around; infer_instance

def verify (U W short : List Edge) (e f : Edge) (C : Cert) : Bool :=
  let used := C.used e f
  let need := C.need U W e f
  C.paths.all (fun s => decide (PathTest U W e f s.a s.l s.b)) &&
  C.cycles.all (fun s => decide (Around U W s.a s.l s.b)) &&
  (C.paths.length + C.cycles.length == C.red + C.blue) &&
  (need.length < used.length + C.paths.length) &&
  covers (short.map whole) used need

variable {U W short : List Edge} {e f : Edge} {w : Edge → ℕ} {L : ℕ}
  {p q : ℕ → ℕ} {a : ℕ}

lemma cost_cons (g : Edge) (A : List Edge) :
    cost w (g :: A) = w g + cost w A := rfl

lemma cost_append (A B : List Edge) :
    cost w (A ++ B) = cost w A + cost w B := by simp [cost]

lemma cost_copies (A : List Edge) (n : ℕ) : cost w (copies A n) = n * cost w A := by
  induction n with
  | zero => simp [copies, cost]
  | succ n ih =>
    rw [copies, cost_append, ih, Nat.succ_mul, add_comm]

lemma cost_floor (hw : ∀ i, 0 < w i) (A : List Edge) : A.length ≤ cost w A := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons a A ih =>
    rw [List.length_cons, cost_cons]
    have := hw a
    omega

lemma covers_bound {unit used need : List Edge} (hw : ∀ i, 0 < w i)
    (hc : ∀ i ∈ unit, w i = 1) (h : covers unit used need = true) :
    cost w need + used.length ≤ cost w used + need.length := by
  induction need generalizing used with
  | nil => simpa [cost] using cost_floor hw used
  | cons a l ih =>
    rw [covers] at h
    rw [cost_cons, List.length_cons]
    split at h
    · rename_i hu
      have he := hc a (List.contains_iff_mem.mp hu)
      have hin := ih h
      omega
    · obtain ⟨hm, ht⟩ := Bool.and_eq_true_iff.mp h
      have hp := List.perm_cons_erase (List.contains_iff_mem.mp hm)
      have hlen := hp.length_eq
      have he : cost w used = cost w (a :: used.erase a) := (hp.map w).sum_eq
      rw [cost_cons] at he
      rw [List.length_cons] at hlen
      have hin := ih ht
      omega

def onEnd (e : Edge) (p : ℕ → ℕ) (i : ℕ) := if i = e.1 then p e.1 else p e.2

lemma onEnd_eq (h : touches e a) : onEnd e p a = p a := by
  unfold onEnd
  split <;> unfold touches at h <;> grind

def value (w : Edge → ℕ) (e f : Edge) (p q : ℕ → ℕ) : Edge → ℕ
  | (0, i) => onEnd e p i
  | (1, i) => onEnd f q i
  | (i+2, j) => w (i,j)

lemma value_pos (hw : ∀ i, 0 < w i) (hp : Parts w e p) (hq : Parts w f q) :
    ∀ i, 0 < value w e f p q i := by
  rintro ⟨_ | _ | i, j⟩
  · simp only [value, onEnd]
    split
    · exact hp.2.1
    · exact hp.2.2
  · simp only [value, onEnd]
    split
    · exact hq.2.1
    · exact hq.2.2
  · exact hw _

lemma cost_splitEdge (hp : Parts w e p) (hq : Parts w f q) (g : Edge) :
    cost (value w e f p q) (splitEdge e f g) = w g := by
  unfold splitEdge
  split
  · rename_i he
    rw [beq_iff_eq] at he
    subst g
    simp only [cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, value,
      onEnd_eq (show touches e e.1 from .inl rfl), onEnd_eq (show touches e e.2 from .inr rfl)]
    exact hp.1
  split
  · rename_i hf
    rw [beq_iff_eq] at hf
    subst g
    simp only [cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, value,
      onEnd_eq (show touches f f.1 from .inl rfl), onEnd_eq (show touches f f.2 from .inr rfl)]
    exact hq.1
  · simp [cost, whole, value]

lemma cost_split (hp : Parts w e p) (hq : Parts w f q) (A : List Edge) :
    cost (value w e f p q) (splitList e f A) = cost w A := by
  induction A with
  | nil => rfl
  | cons g A ih =>
    change cost _ (splitEdge e f g ++ splitList e f A) = _
    rw [cost_append, cost_splitEdge hp hq, ih, cost_cons]

lemma cost_lines {A : List Line} {b : Line → List Edge} {k : ℕ}
    (h : ∀ s ∈ A, cost w (b s) + k ≤ L) :
    cost w (A.flatMap b) + A.length * k ≤ A.length * L := by
  induction A with
  | nil => simp [cost]
  | cons s A ih =>
    have ht := ih (fun t hs => h t (List.mem_cons_of_mem _ hs))
    have hs := h s List.mem_cons_self
    rw [List.flatMap_cons, cost_append, List.length_cons, Nat.succ_mul, Nat.succ_mul]
    omega

lemma verify_sound (R : Rules U W w L) (hs : ∀ i ∈ short, w i = 1)
    {C : Cert} (h : verify U W short e f C = true) : ¬ Possible U W w L e f := by
  rintro ⟨p, q, hp, hq, hpath⟩
  simp only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hpaths, hcycles⟩, hnum⟩, hlen⟩, hcov⟩ := h
  let v := value w e f p q
  have ha : cost v (C.paths.flatMap (along e f)) + C.paths.length * 1 ≤ C.paths.length * L := by
    apply cost_lines
    intro s hs'
    have hh := hpaths _ hs'
    have h := hpath hh
    unfold along v
    rw [cost_cons, cost_cons, cost_split hp hq, value, value, onEnd_eq hh.1, onEnd_eq hh.2.1]
    omega
  have hb : cost v (C.cycles.flatMap (around e f)) + C.cycles.length * 0 ≤ C.cycles.length * L := by
    apply cost_lines
    intro s hs'
    have h := R.cycle (hcycles _ hs')
    unfold around v
    rw [cost_split hp hq, cost_cons]
    omega
  have hc : cost v (C.need U W e f) = (C.red + C.blue) * L := by
    unfold Cert.need v
    rw [cost_append, cost_copies, cost_copies, cost_split hp hq, cost_split hp hq,
      R.red, R.blue, Nat.add_mul]
  have hd : cost v (C.used e f) + C.paths.length ≤ (C.red + C.blue) * L := by
    rw [← hnum, Nat.add_mul, Cert.used, cost_append]
    omega
  have H := covers_bound (value_pos R.pos hp hq) (by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact hs j hj) hcov
  change cost v (C.need U W e f) + (C.used e f).length ≤
    cost v (C.used e f) + (C.need U W e f).length at H
  omega

end SevenIntersections

namespace SevenIntersections

-- Lists of certificates are matched in order against the entire
-- Cartesian product of the required sets of edges.
def exclusive (U W : List Edge) := U.filter (fun i => !(W.contains i))
def singleEdges (U W : List Edge) := exclusive U W ++ exclusive W U
def pairs (A B : List Edge) := A.flatMap (fun e => B.map (fun f => (e,f)))

def checkList (U W short : List Edge) : List (Edge × Edge) → List Cert → Bool
  | [], [] => true
  | (e,f) :: rest, c :: cs => verify U W short e f c && checkList U W short rest cs
  | _, _ => false

variable {U W short seed add : List Edge} {e f g j : Edge} {w : Edge → ℕ} {L : ℕ}
  {A B : List Edge} {K : List (Edge × Edge)} {cs : List Cert}

lemma mem_exclusive : e ∈ exclusive U W ↔ e ∈ U ∧ e ∉ W := by
  simp [exclusive]

lemma mem_singleEdges : e ∈ singleEdges U W ↔ UniqueEdge U W e := by
  rw [singleEdges, List.mem_append, mem_exclusive, mem_exclusive]
  rfl

lemma mem_pairs (he : e ∈ A) (hf : f ∈ B) : (e,f) ∈ pairs A B :=
  List.mem_flatMap.mpr ⟨_, he, List.mem_map.mpr ⟨_, hf, rfl⟩⟩

def UnitEdges (w : Edge → ℕ) (short : List Edge) : Prop := ∀ i ∈ short, w i = 1

lemma checkList_sound (R : Rules U W w L) (hs : UnitEdges w short)
    (h : checkList U W short K cs = true) (hm : (e,f) ∈ K) : ¬ Possible U W w L e f := by
  induction K generalizing cs with
  | nil => simp at hm
  | cons k t ih =>
    obtain ⟨i, j⟩ := k
    cases cs with
    | nil => simp [checkList] at h
    | cons c cs =>
      rw [checkList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with he | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact verify_sound R hs h.1
      · exact ih h.2 hm

def tabulate (U W seed add : List Edge) (aux main : List Cert) : Bool :=
  decide U.Nodup && decide W.Nodup &&
  add.all (fun e => U.contains e && W.contains e) &&
  checkList U W seed (pairs add (singleEdges U W)) aux &&
  checkList U W (seed ++ add) (pairs (exclusive U W) (exclusive W U)) main

lemma table_sound {aux main : List Cert} (initial : ∀ w L, Rules U W w L → UnitEdges w seed)
    (h : tabulate U W seed add aux main = true) : Excluded U W := by
  simp only [tabulate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hu, hw⟩, ha⟩, hx⟩, hy⟩ := h
  apply exclude hu hw
  intro w L R
  have hs := initial _ _ R
  have ht : UnitEdges w (seed ++ add) := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hs _ hi
    by_contra hn
    obtain ⟨g, hg, hp⟩ := R.access i (ha _ hi).1 (ha _ hi).2 hn
    exact checkList_sound R hs hx (mem_pairs hi (mem_singleEdges.mpr hg)) hp
  obtain ⟨e, he, he', f, hf, hf', hp⟩ := R.cross
  exact checkList_sound R ht hy (mem_pairs (mem_exclusive.mpr ⟨he, he'⟩)
    (mem_exclusive.mpr ⟨hf, hf'⟩)) hp

lemma empty_start : ∀ w L, Rules U W w L → UnitEdges w [] := by
  simp [UnitEdges]

-- Only one seven-vertex order needs simultaneous passages.
structure Turn where
  a : ℕ
  b : ℕ
  l : List ℕ
  c : ℕ

instance (U W : List Edge) (e g j : Edge) (a b : ℕ) (l : List ℕ) (c : ℕ) :
    Decidable (TwoTest U W e g j a b l c) := by unfold TwoTest; infer_instance

def turns (U W : List Edge) (e g j : Edge) (s t : Turn) : Bool :=
  decide (TwoTest U W e g j s.a s.b s.l s.c) &&
  decide (TwoTest U W e g j t.a t.b t.l t.c) &&
  (edge s.a t.a == e) && (edge s.b t.b == g) && (edge s.c t.c == j) &&
  decide ((e :: e :: g :: j :: (trail s.b s.l s.c ++ trail t.b t.l t.c)).Perm (U ++ W))

lemma Parts.sum {p : ℕ → ℕ} (h : Parts w e p) {a b : ℕ} (he : edge a b = e) :
    p a + p b = w e := by
  subst e
  have hh := h.1
  rcases le_total a b with hle | hle
  · simpa only [edge, min_eq_left hle, max_eq_right hle] using hh
  · rw [add_comm]
    simpa only [edge, min_eq_right hle, max_eq_left hle] using hh

lemma turns_sound (R : Rules U W w L) {s t : Turn} (h : turns U W e g j s t = true) :
    ¬ Together U W w L e g j := by
  rintro ⟨p, q, u, v, hp, hq, hu, hv, ht⟩
  simp only [turns, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, hk⟩, he⟩, hg⟩, hj⟩, hm⟩ := h
  have sum : cost w (e :: e :: g :: j :: (trail s.b s.l s.c ++ trail t.b t.l t.c)) =
      cost w (U ++ W) := (hm.map w).sum_eq
  rw [cost_cons, cost_cons, cost_cons, cost_cons, cost_append, cost_append, R.red, R.blue] at sum
  have h₁ := ht hs
  have h₂ := ht hk
  have h₃ := hp.sum he
  have h₄ := hu.sum he
  have h₅ := hq.sum hg
  have h₆ := hv.sum hj
  omega

def others (U W : List Edge) (e g j : Edge) :=
  (U ++ W).filter (fun i => !(i == e || i == g || i == j))

def twinCheck (U W : List Edge) (e g j : Edge) (cs : List Cert) (s t s' t' : Turn) : Bool :=
  U.contains e && W.contains e && (singleEdges U W).contains g &&
  (singleEdges U W).contains j && checkList U W [] (pairs [e] (others U W e g j)) cs &&
  turns U W e g j s t && turns U W e j g s' t'

lemma twin_sound (R : Rules U W w L) {s t s' t' : Turn}
    (h : twinCheck U W e g j cs s t s' t' = true) : w e = 1 := by
  simp only [twinCheck, Bool.and_eq_true, List.contains_iff_mem, mem_singleEdges] at h
  obtain ⟨⟨⟨⟨⟨⟨he, hf⟩, hg⟩, hj⟩, ha⟩, hb⟩, hc⟩ := h
  have alt : ∀ i ∈ U ++ W, i ≠ e → Possible U W w L e i → i = g ∨ i = j := by
    intro i hi hne hp
    by_contra! hno
    have hm : i ∈ others U W e g j :=
      List.mem_filter.mpr ⟨hi, by simp [hne, hno.1, hno.2]⟩
    exact checkList_sound R (empty_start _ _ R) ha (mem_pairs List.mem_cons_self hm) hp
  by_contra hn
  obtain ⟨i, hi, hne, hp, k, hk, hne', hq, ht⟩ := R.twins e he hf hn
  rcases alt _ hi hne hp with rfl | rfl <;> rcases alt _ hk hne' hq with rfl | rfl
  · exact (ht hg hg).1 rfl
  · exact turns_sound R hb (ht hg hj).2
  · exact turns_sound R hc (ht hj hg).2
  · exact (ht hj hj).1 rfl

end SevenIntersections

namespace SevenIntersections

-- In each row the auxiliary list tests access from the indicated
-- common edges, in order, to every single edge. The main list tests
-- every red-only edge against every blue-only edge. Each line
-- records the two ends and the ordered list of intermediate vertices.
-- In the order 0132465 the two copies of 23 can reach only
-- 06 and 05 directly. The two simultaneous splices preclude this.
-- The second pair of certificates treats 56 in the same way.
def twins2 : List Cert := [
    pair ⟨2,[1,3,4,5,6],0⟩ ⟨3,[2,4,6,5,0],1⟩,
    pair ⟨2,[3,4,5,6,0],1⟩ ⟨3,[1,0,5,6,4],2⟩,
    pair ⟨2,[4,5,6,0,1],3⟩ ⟨3,[2,1,0,5,6],4⟩,
    pair ⟨2,[3,1,0,5,6],4⟩ ⟨3,[4,2,1,0,6],5⟩,
    pair ⟨2,[3,1,0,6,4],5⟩ ⟨3,[4,2,1,0,5],6⟩,
    pair ⟨2,[1,3,4,5,6],0⟩ ⟨3,[2,4,6,5,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[2,4,6,5,0],1⟩,
    pair ⟨2,[3,1,0,6,5],4⟩ ⟨3,[4,6,5,0,1],2⟩,
    pair ⟨2,[3,1,0,6,5],4⟩ ⟨3,[4,2,1,0,5],6⟩,
    pair ⟨2,[3,1,0,6,4],5⟩ ⟨3,[4,2,1,0,5],6⟩]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2048 in
lemma unit2 {w : Edge → ℕ} {L : ℕ}
    (R : Rules (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,2,4,6,5]) w L) :
    w (2,3) = 1 :=
  twin_sound (g := (0,6))
    (j := (0,5))
    (s := ⟨3,6,[5,4,2,1],0⟩)
    (t := ⟨2,0,[1,3,4,6],5⟩)
    (s' := ⟨3,0,[1,2,4,5],6⟩)
    (t' := ⟨2,5,[6,4,3,1],0⟩)
    (cs := twins2) R (by decide +kernel)

def twins5 : List Cert := [
    pair ⟨5,[6,4,3,2,1],0⟩ ⟨6,[0,5,4,2,3],1⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[5,0,1,3,4],2⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[5,0,1,3,2],4⟩,
    pair ⟨5,[6,0,1,2,3],4⟩ ⟨6,[4,2,3,1,0],5⟩,
    pair ⟨5,[0,1,2,3,4],6⟩ ⟨6,[5,4,2,3,1],0⟩,
    pair ⟨5,[6,4,3,2,1],0⟩ ⟨6,[0,5,4,2,3],1⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[5,0,1,3,4],2⟩,
    pair ⟨5,[4,6,0,1,3],2⟩ ⟨6,[5,0,1,2,3],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[5,0,1,3,2],4⟩,
    pair ⟨5,[6,4,3,2,1],0⟩ ⟨6,[0,1,3,2,4],5⟩]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2048 in
lemma unit5 {w : Edge → ℕ} {L : ℕ}
    (R : Rules (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,2,4,6,5]) w L) :
    w (5,6) = 1 :=
  twin_sound (g := (1,2))
    (j := (1,3))
    (s := ⟨5,1,[0,6,4,2],3⟩)
    (t := ⟨6,2,[3,4,5,0],1⟩)
    (s' := ⟨5,1,[0,6,4,3],2⟩)
    (t' := ⟨6,3,[2,4,5,0],1⟩)
    (cs := twins5) R (by decide +kernel)

lemma first_units : ∀ w L, Rules (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,2,4,6,5]) w L →
    UnitEdges w [(2,3),(5,6)] := by
  intro w L R i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact unit2 R
  · exact unit5 R

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row012345 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,1,2,3,4,5]) :=
  table_sound (add := []) (aux := []) (main := [])
    empty_start (by decide +kernel)

def cert012354 : List Cert := [
    pair ⟨3,[2,1,0,4],5⟩ ⟨4,[5,0,1,2],3⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[5,3,2,1],0⟩,
    pair ⟨5,[4,0,1,2],3⟩ ⟨0,[1,2,3,4],5⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[1,2,3,5],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row012354 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,1,2,3,5,4]) :=
  table_sound (add := []) (aux := []) (main := cert012354)
    empty_start (by decide +kernel)

def cert012453 : List Cert := [
    pair ⟨2,[1,0,3,5],4⟩ ⟨3,[4,5,0,1],2⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[0,1,2,4],5⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[5,4,2,1],0⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[5,3,0,1],2⟩,
    pair ⟨3,[0,1,2,4],5⟩ ⟨4,[5,0,1,2],3⟩,
    pair ⟨3,[5,4,2,1],0⟩ ⟨4,[5,0,1,2],3⟩,
    pair ⟨5,[4,3,0,1],2⟩ ⟨0,[1,2,3,5],4⟩,
    pair ⟨5,[4,2,1,0],3⟩ ⟨0,[1,2,3,4],5⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[1,2,4,5],3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row012453 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,1,2,4,5,3]) :=
  table_sound (add := []) (aux := []) (main := cert012453)
    empty_start (by decide +kernel)

def cert012543 : List Cert := [
    pair ⟨2,[1,0,3,4],5⟩ ⟨3,[4,5,0,1],2⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[4,5,2,1],0⟩,
    pair ⟨5,[4,3,0,1],2⟩ ⟨0,[1,2,3,4],5⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[1,2,5,4],3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row012543 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,1,2,5,4,3]) :=
  table_sound (add := []) (aux := []) (main := cert012543)
    empty_start (by decide +kernel)

def aux013254 : List Cert := [
    pair ⟨2,[3,4,5,0],1⟩ ⟨3,[1,0,4,5],2⟩,
    pair ⟨2,[5,4,0,1],3⟩ ⟨3,[2,1,0,5],4⟩,
    pair ⟨2,[3,1,0,4],5⟩ ⟨3,[4,5,2,1],0⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[2,5,4,0],1⟩,
    pair ⟨2,[3,1,0,4],5⟩ ⟨3,[4,5,0,1],2⟩,
    pair ⟨2,[3,1,0,5],4⟩ ⟨3,[4,5,2,1],0⟩,
    pair ⟨4,[3,2,5,0],1⟩ ⟨5,[4,0,1,3],2⟩,
    pair ⟨4,[5,0,1,2],3⟩ ⟨5,[2,3,1,0],4⟩,
    pair ⟨4,[0,1,3,2],5⟩ ⟨5,[4,3,2,1],0⟩,
    pair ⟨4,[3,2,5,0],1⟩ ⟨5,[4,0,1,2],3⟩,
    pair ⟨4,[3,2,1,0],5⟩ ⟨5,[4,0,1,3],2⟩,
    pair ⟨4,[5,2,3,1],0⟩ ⟨5,[0,1,2,3],4⟩]

def cert013254 : List Cert := [
    pair ⟨1,[0,4,5,2],3⟩ ⟨2,[3,4,5,0],1⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[3,1,0,4],5⟩,
    ⟨[⟨1,[0,5,2,3],4⟩,⟨2,[5,4,3,1],0⟩],[],1,1⟩,
    pair ⟨3,[2,5,4,0],1⟩ ⟨4,[5,0,1,2],3⟩,
    pair ⟨3,[2,1,0,4],5⟩ ⟨4,[5,0,1,3],2⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[5,2,3,1],0⟩,
    ⟨[⟨5,[2,3,4,0],1⟩,⟨0,[1,2,5,4],3⟩],[],1,1⟩,
    pair ⟨5,[4,0,1,3],2⟩ ⟨0,[1,2,3,4],5⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[1,3,2,5],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row013254 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,1,3,2,5,4]) :=
  table_sound (add := [(2,3),(4,5)]) (aux := aux013254) (main := cert013254)
    empty_start (by decide +kernel)

def cert013524 : List Cert := [
    pair ⟨1,[0,5,4,2],3⟩ ⟨2,[5,3,4,0],1⟩,
    pair ⟨1,[0,5,2,4],3⟩ ⟨2,[3,1,0,4],5⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[4,0,1,3],5⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[5,3,1,0],4⟩,
    pair ⟨1,[0,5,3,2],4⟩ ⟨2,[5,4,3,1],0⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[5,2,4,0],1⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[1,0,4,2],5⟩,
    pair ⟨2,[1,0,4,3],5⟩ ⟨3,[1,0,5,4],2⟩,
    pair ⟨2,[1,0,5,3],4⟩ ⟨3,[1,0,4,5],2⟩,
    pair ⟨2,[5,4,3,1],0⟩ ⟨3,[5,0,1,2],4⟩,
    pair ⟨3,[2,5,4,0],1⟩ ⟨4,[2,1,0,5],3⟩,
    pair ⟨3,[2,1,0,4],5⟩ ⟨4,[2,5,0,1],3⟩,
    pair ⟨3,[1,0,5,4],2⟩ ⟨4,[0,1,2,3],5⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[0,1,3,5],2⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[2,5,3,1],0⟩,
    pair ⟨4,[2,1,0,5],3⟩ ⟨5,[2,3,4,0],1⟩,
    pair ⟨4,[3,2,1,0],5⟩ ⟨5,[2,4,0,1],3⟩,
    pair ⟨4,[3,2,1,0],5⟩ ⟨5,[3,1,0,4],2⟩,
    pair ⟨4,[3,1,0,5],2⟩ ⟨5,[3,2,1,0],4⟩,
    pair ⟨4,[3,5,2,1],0⟩ ⟨5,[0,1,3,2],4⟩,
    pair ⟨5,[3,2,4,0],1⟩ ⟨0,[1,2,5,4],3⟩,
    pair ⟨5,[4,0,1,2],3⟩ ⟨0,[1,3,4,2],5⟩,
    pair ⟨5,[4,0,1,3],2⟩ ⟨0,[1,2,4,3],5⟩,
    pair ⟨5,[4,0,1,3],2⟩ ⟨0,[1,2,5,3],4⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[1,3,5,2],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row013524 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,1,3,5,2,4]) :=
  table_sound (add := []) (aux := []) (main := cert013524)
    empty_start (by decide +kernel)

def cert013542 : List Cert := [
    pair ⟨1,[0,2,4,5],3⟩ ⟨2,[3,4,5,0],1⟩,
    pair ⟨1,[0,5,4,2],3⟩ ⟨2,[0,1,3,4],5⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[0,1,3,5],4⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[4,5,3,1],0⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[5,4,2,0],1⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[1,0,2,4],5⟩,
    pair ⟨2,[0,1,3,5],4⟩ ⟨3,[4,5,0,1],2⟩,
    pair ⟨2,[4,5,3,1],0⟩ ⟨3,[4,5,0,1],2⟩,
    pair ⟨3,[5,4,2,0],1⟩ ⟨4,[5,0,1,2],3⟩,
    pair ⟨3,[1,0,2,4],5⟩ ⟨4,[5,0,1,2],3⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[5,3,1,0],2⟩,
    pair ⟨3,[1,0,5,4],2⟩ ⟨4,[5,3,2,1],0⟩,
    pair ⟨5,[4,3,2,0],1⟩ ⟨0,[1,2,4,5],3⟩,
    pair ⟨5,[4,2,0,1],3⟩ ⟨0,[1,2,3,4],5⟩,
    pair ⟨5,[4,3,1,0],2⟩ ⟨0,[1,2,3,5],4⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[1,3,5,4],2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row013542 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,1,3,5,4,2]) :=
  table_sound (add := []) (aux := []) (main := cert013542)
    empty_start (by decide +kernel)

def aux014523 : List Cert := [
    pair ⟨0,[3,2,5,4],1⟩ ⟨1,[0,5,4,3],2⟩,
    pair ⟨0,[5,4,1,2],3⟩ ⟨1,[0,3,2,5],4⟩,
    pair ⟨0,[1,2,3,4],5⟩ ⟨1,[4,5,2,3],0⟩,
    pair ⟨0,[5,4,3,2],1⟩ ⟨1,[0,3,2,5],4⟩,
    pair ⟨0,[1,2,3,4],5⟩ ⟨1,[4,5,0,3],2⟩,
    pair ⟨0,[1,4,5,2],3⟩ ⟨1,[2,3,4,5],0⟩,
    pair ⟨2,[3,4,5,0],1⟩ ⟨3,[0,1,4,5],2⟩,
    pair ⟨2,[5,4,1,0],3⟩ ⟨3,[2,1,0,5],4⟩,
    pair ⟨2,[1,0,3,4],5⟩ ⟨3,[2,5,4,1],0⟩,
    pair ⟨2,[5,4,3,0],1⟩ ⟨3,[2,1,0,5],4⟩,
    pair ⟨2,[3,0,1,4],5⟩ ⟨3,[4,5,0,1],2⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[2,5,4,1],0⟩,
    pair ⟨4,[3,2,5,0],1⟩ ⟨5,[4,1,0,3],2⟩,
    pair ⟨4,[5,0,1,2],3⟩ ⟨5,[2,3,0,1],4⟩,
    pair ⟨4,[1,0,3,2],5⟩ ⟨5,[4,3,2,1],0⟩,
    pair ⟨4,[5,2,3,0],1⟩ ⟨5,[0,1,2,3],4⟩,
    pair ⟨4,[3,2,1,0],5⟩ ⟨5,[4,1,0,3],2⟩,
    pair ⟨4,[1,0,5,2],3⟩ ⟨5,[4,3,2,1],0⟩]

def cert014523 : List Cert := [
    pair ⟨1,[0,3,2,5],4⟩ ⟨2,[3,4,5,0],1⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[3,0,1,4],5⟩,
    ⟨[],[⟨0,[3,4,1,2],5⟩],1,0⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[5,2,3,0],1⟩,
    ⟨[],[⟨0,[3,4,1,2],5⟩],1,0⟩,
    pair ⟨3,[2,5,4,1],0⟩ ⟨4,[5,0,1,2],3⟩,
    ⟨[],[⟨0,[3,4,1,2],5⟩],1,0⟩,
    pair ⟨5,[4,1,0,3],2⟩ ⟨0,[1,2,3,4],5⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[1,4,5,2],3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row014523 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,1,4,5,2,3]) :=
  table_sound (add := [(0,1),(2,3),(4,5)]) (aux := aux014523) (main := cert014523)
    empty_start (by decide +kernel)

def aux015342 : List Cert := [
    pair ⟨0,[2,3,4,5],1⟩ ⟨1,[0,5,3,4],2⟩,
    pair ⟨0,[1,5,3,4],2⟩ ⟨1,[2,0,5,4],3⟩,
    pair ⟨0,[5,1,2,3],4⟩ ⟨1,[0,2,4,3],5⟩,
    pair ⟨0,[1,2,3,4],5⟩ ⟨1,[5,3,4,2],0⟩,
    pair ⟨0,[5,4,3,2],1⟩ ⟨1,[0,2,4,3],5⟩,
    pair ⟨0,[5,1,2,4],3⟩ ⟨1,[0,2,3,4],5⟩,
    pair ⟨0,[1,5,4,3],2⟩ ⟨1,[2,0,5,3],4⟩,
    pair ⟨0,[1,5,4,3],2⟩ ⟨1,[2,4,3,5],0⟩,
    pair ⟨3,[2,4,5,0],1⟩ ⟨4,[3,5,1,0],2⟩,
    pair ⟨3,[4,5,0,1],2⟩ ⟨4,[2,0,1,5],3⟩,
    pair ⟨3,[5,0,1,2],4⟩ ⟨4,[3,2,0,1],5⟩,
    pair ⟨3,[5,4,2,1],0⟩ ⟨4,[3,2,0,1],5⟩,
    pair ⟨3,[5,4,2,0],1⟩ ⟨4,[3,2,1,0],5⟩,
    pair ⟨3,[4,2,1,0],5⟩ ⟨4,[5,1,0,2],3⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[3,5,1,0],2⟩,
    pair ⟨3,[2,4,5,1],0⟩ ⟨4,[3,5,0,1],2⟩]

def cert015342 : List Cert := [
    pair ⟨1,[0,2,3,4],5⟩ ⟨2,[4,3,5,0],1⟩,
    ⟨[⟨1,[0,5,4,2],3⟩,⟨2,[0,1,5,4],3⟩],[⟨0,[1,2,3],5⟩],2,1⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[0,1,5,3],4⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[4,3,5,1],0⟩,
    ⟨[⟨2,[4,3,5,0],1⟩,⟨3,[4,5,0,2],1⟩],[⟨1,[5,4,3],2⟩],2,1⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[4,2,0,1],5⟩,
    pair ⟨2,[1,0,5,3],4⟩ ⟨3,[4,5,1,0],2⟩,
    pair ⟨2,[4,3,5,1],0⟩ ⟨3,[4,5,0,1],2⟩,
    pair ⟨4,[3,2,1,0],5⟩ ⟨5,[3,4,2,0],1⟩,
    pair ⟨4,[3,2,1,0],5⟩ ⟨5,[1,0,2,4],3⟩,
    pair ⟨4,[3,5,0,1],2⟩ ⟨5,[1,0,2,3],4⟩,
    ⟨[⟨4,[3,2,1,5],0⟩,⟨5,[3,4,2,1],0⟩],[⟨0,[2,3,4],5⟩],2,1⟩,
    pair ⟨5,[4,3,2,0],1⟩ ⟨0,[1,2,4,3],5⟩,
    pair ⟨5,[1,0,2,4],3⟩ ⟨0,[1,2,3,4],5⟩,
    ⟨[⟨5,[1,0,2,3],4⟩,⟨0,[1,2,3,5],4⟩],[⟨0,[5,4,2],1⟩],2,1⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[1,5,3,4],2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row015342 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,1,5,3,4,2]) :=
  table_sound (add := [(0,1),(3,4)]) (aux := aux015342) (main := cert015342)
    empty_start (by decide +kernel)

def cert024153 : List Cert := [
    pair ⟨0,[5,1,4,3],2⟩ ⟨1,[2,4,5,3],0⟩,
    pair ⟨0,[5,1,2,3],4⟩ ⟨1,[4,5,3,0],2⟩,
    pair ⟨0,[5,4,3,2],1⟩ ⟨1,[5,3,0,2],4⟩,
    pair ⟨0,[5,4,3,2],1⟩ ⟨1,[4,2,0,3],5⟩,
    pair ⟨0,[5,1,4,2],3⟩ ⟨1,[2,0,3,4],5⟩,
    pair ⟨0,[5,4,1,2],3⟩ ⟨1,[5,3,4,2],0⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[4,1,5,3],0⟩,
    pair ⟨1,[0,5,4,3],2⟩ ⟨2,[0,3,5,1],4⟩,
    pair ⟨1,[0,5,3,2],4⟩ ⟨2,[0,3,4,5],1⟩,
    pair ⟨1,[0,2,4,3],5⟩ ⟨2,[3,0,5,4],1⟩,
    pair ⟨1,[0,5,4,2],3⟩ ⟨2,[0,3,4,1],5⟩,
    pair ⟨1,[0,2,4,5],3⟩ ⟨2,[3,4,1,5],0⟩,
    pair ⟨2,[1,4,3,5],0⟩ ⟨3,[0,1,5,4],2⟩,
    pair ⟨2,[1,0,3,5],4⟩ ⟨3,[4,1,5,0],2⟩,
    pair ⟨2,[1,0,5,3],4⟩ ⟨3,[0,2,4,5],1⟩,
    pair ⟨2,[1,0,3,4],5⟩ ⟨3,[5,0,2,4],1⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[0,2,4,1],5⟩,
    pair ⟨2,[1,0,5,4],3⟩ ⟨3,[5,1,4,2],0⟩,
    pair ⟨3,[2,4,1,5],0⟩ ⟨4,[5,3,0,1],2⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[1,5,3,0],2⟩,
    pair ⟨3,[2,1,0,5],4⟩ ⟨4,[2,0,3,5],1⟩,
    pair ⟨3,[2,0,5,4],1⟩ ⟨4,[2,1,0,3],5⟩,
    pair ⟨3,[2,0,1,4],5⟩ ⟨4,[2,1,5,0],3⟩,
    pair ⟨3,[2,1,4,5],0⟩ ⟨4,[2,0,1,5],3⟩,
    pair ⟨4,[3,2,1,5],0⟩ ⟨5,[3,0,1,4],2⟩,
    pair ⟨4,[3,5,1,0],2⟩ ⟨5,[0,3,2,1],4⟩,
    pair ⟨4,[3,2,0,5],1⟩ ⟨5,[3,0,1,2],4⟩,
    pair ⟨4,[3,2,1,0],5⟩ ⟨5,[3,0,2,4],1⟩,
    pair ⟨4,[3,2,1,0],5⟩ ⟨5,[1,4,2,0],3⟩,
    pair ⟨4,[3,5,1,2],0⟩ ⟨5,[0,1,4,2],3⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[3,5,1,4],2⟩,
    pair ⟨5,[4,3,0,1],2⟩ ⟨0,[2,3,5,1],4⟩,
    pair ⟨5,[4,3,2,0],1⟩ ⟨0,[3,5,1,2],4⟩,
    pair ⟨5,[4,3,0,2],1⟩ ⟨0,[1,4,2,3],5⟩,
    pair ⟨5,[4,2,1,0],3⟩ ⟨0,[2,3,4,1],5⟩,
    pair ⟨5,[4,3,2,1],0⟩ ⟨0,[2,4,1,5],3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row024153 : Excluded (polygon [0,1,2,3,4,5]) (polygon [0,2,4,1,5,3]) :=
  table_sound (add := []) (aux := []) (main := cert024153)
    empty_start (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0123456 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,3,4,5,6]) :=
  table_sound (add := []) (aux := []) (main := [])
    empty_start (by decide +kernel)

def cert0123465 : List Cert := [
    pair ⟨4,[3,2,1,0,5],6⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,4,3,2,1],0⟩,
    pair ⟨6,[5,0,1,2,3],4⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,3,4,6],5⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0123465 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,3,4,6,5]) :=
  table_sound (add := []) (aux := []) (main := cert0123465)
    empty_start (by decide +kernel)

def cert0123564 : List Cert := [
    pair ⟨3,[2,1,0,4,6],5⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[0,1,2,3,5],6⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,5,3,2,1],0⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,4,0,1,2],3⟩,
    pair ⟨4,[0,1,2,3,5],6⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨4,[6,5,3,2,1],0⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨6,[5,4,0,1,2],3⟩ ⟨0,[1,2,3,4,6],5⟩,
    pair ⟨6,[5,3,2,1,0],4⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,3,5,6],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0123564 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,3,5,6,4]) :=
  table_sound (add := []) (aux := []) (main := cert0123564)
    empty_start (by decide +kernel)

def cert0123654 : List Cert := [
    pair ⟨3,[2,1,0,4,5],6⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[5,6,3,2,1],0⟩,
    pair ⟨6,[5,4,0,1,2],3⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,3,6,5],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0123654 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,3,6,5,4]) :=
  table_sound (add := []) (aux := []) (main := cert0123654)
    empty_start (by decide +kernel)

def aux0124365 : List Cert := [
    pair ⟨3,[4,5,6,0,1],2⟩ ⟨4,[2,1,0,5,6],3⟩,
    pair ⟨3,[6,5,0,1,2],4⟩ ⟨4,[3,2,1,0,6],5⟩,
    pair ⟨3,[4,2,1,0,5],6⟩ ⟨4,[5,6,3,2,1],0⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[3,6,5,0,1],2⟩,
    pair ⟨3,[4,2,1,0,5],6⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[4,2,1,0,6],5⟩ ⟨4,[5,6,3,2,1],0⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[5,0,1,2,4],3⟩,
    pair ⟨5,[6,0,1,2,3],4⟩ ⟨6,[3,4,2,1,0],5⟩,
    pair ⟨5,[0,1,2,4,3],6⟩ ⟨6,[5,4,3,2,1],0⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[5,0,1,2,3],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[5,0,1,2,4],3⟩,
    pair ⟨5,[6,3,4,2,1],0⟩ ⟨6,[0,1,2,3,4],5⟩]

def cert0124365 : List Cert := [
    pair ⟨2,[1,0,5,6,3],4⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[4,2,1,0,5],6⟩,
    ⟨[⟨2,[1,0,6,3,4],5⟩,⟨3,[6,5,4,2,1],0⟩],[],1,1⟩,
    pair ⟨4,[3,6,5,0,1],2⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨4,[3,2,1,0,5],6⟩ ⟨5,[6,0,1,2,4],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,3,4,2,1],0⟩,
    ⟨[⟨6,[3,4,5,0,1],2⟩,⟨0,[1,2,3,6,5],4⟩],[],1,1⟩,
    pair ⟨6,[5,0,1,2,4],3⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,4,3,6],5⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0124365 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,4,3,6,5]) :=
  table_sound (add := [(3,4),(5,6)]) (aux := aux0124365) (main := cert0124365)
    empty_start (by decide +kernel)

def cert0124563 : List Cert := [
    pair ⟨2,[1,0,3,6,5],4⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[0,1,2,4,5],6⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[6,5,4,2,1],0⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[5,6,3,0,1],2⟩,
    pair ⟨3,[0,1,2,4,5],6⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[6,5,4,2,1],0⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨6,[5,4,3,0,1],2⟩ ⟨0,[1,2,3,6,5],4⟩,
    pair ⟨6,[5,4,2,1,0],3⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,4,5,6],3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0124563 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,4,5,6,3]) :=
  table_sound (add := []) (aux := []) (main := cert0124563)
    empty_start (by decide +kernel)

def cert0124635 : List Cert := [
    pair ⟨2,[1,0,6,5,3],4⟩ ⟨3,[6,4,5,0,1],2⟩,
    pair ⟨2,[1,0,6,3,5],4⟩ ⟨3,[4,2,1,0,5],6⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,0,1,2,4],6⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[6,4,2,1,0],5⟩,
    pair ⟨2,[1,0,6,4,3],5⟩ ⟨3,[6,5,4,2,1],0⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,3,5,0,1],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[2,1,0,5,3],6⟩,
    pair ⟨3,[2,1,0,5,4],6⟩ ⟨4,[2,1,0,6,5],3⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[2,1,0,5,6],3⟩,
    pair ⟨3,[6,5,4,2,1],0⟩ ⟨4,[6,0,1,2,3],5⟩,
    pair ⟨4,[3,6,5,0,1],2⟩ ⟨5,[3,2,1,0,6],4⟩,
    pair ⟨4,[3,2,1,0,5],6⟩ ⟨5,[3,6,0,1,2],4⟩,
    pair ⟨4,[2,1,0,6,5],3⟩ ⟨5,[0,1,2,3,4],6⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[0,1,2,4,6],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[3,6,4,2,1],0⟩,
    pair ⟨5,[3,2,1,0,6],4⟩ ⟨6,[3,4,5,0,1],2⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[3,5,0,1,2],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,2,1,0,5],3⟩,
    pair ⟨5,[4,2,1,0,6],3⟩ ⟨6,[4,3,2,1,0],5⟩,
    pair ⟨5,[4,6,3,2,1],0⟩ ⟨6,[0,1,2,4,3],5⟩,
    pair ⟨6,[4,3,5,0,1],2⟩ ⟨0,[1,2,3,6,5],4⟩,
    pair ⟨6,[5,0,1,2,3],4⟩ ⟨0,[1,2,4,5,3],6⟩,
    pair ⟨6,[5,0,1,2,4],3⟩ ⟨0,[1,2,3,5,4],6⟩,
    pair ⟨6,[5,0,1,2,4],3⟩ ⟨0,[1,2,3,6,4],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,4,6,3],5⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0124635 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,4,6,3,5]) :=
  table_sound (add := []) (aux := []) (main := cert0124635)
    empty_start (by decide +kernel)

def cert0124653 : List Cert := [
    pair ⟨2,[1,0,3,5,6],4⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨2,[1,0,6,5,3],4⟩ ⟨3,[0,1,2,4,5],6⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[0,1,2,4,6],5⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,6,4,2,1],0⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,5,3,0,1],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[2,1,0,3,5],6⟩,
    pair ⟨3,[0,1,2,4,6],5⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[5,6,4,2,1],0⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨4,[6,5,3,0,1],2⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨4,[2,1,0,3,5],6⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,4,2,1,0],3⟩,
    pair ⟨4,[2,1,0,6,5],3⟩ ⟨5,[6,4,3,2,1],0⟩,
    pair ⟨6,[5,4,3,0,1],2⟩ ⟨0,[1,2,3,5,6],4⟩,
    pair ⟨6,[5,3,0,1,2],4⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,2,1,0],3⟩ ⟨0,[1,2,3,4,6],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,4,6,5],3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0124653 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,4,6,5,3]) :=
  table_sound (add := []) (aux := []) (main := cert0124653)
    empty_start (by decide +kernel)

def aux0125634 : List Cert := [
    pair ⟨3,[4,5,6,0,1],2⟩ ⟨4,[0,1,2,5,6],3⟩,
    pair ⟨3,[6,5,2,1,0],4⟩ ⟨4,[3,2,1,0,6],5⟩,
    pair ⟨3,[2,1,0,4,5],6⟩ ⟨4,[3,6,5,2,1],0⟩,
    pair ⟨3,[6,5,4,0,1],2⟩ ⟨4,[3,2,1,0,6],5⟩,
    pair ⟨3,[4,0,1,2,5],6⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[3,6,5,2,1],0⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[5,2,1,0,4],3⟩,
    pair ⟨5,[6,0,1,2,3],4⟩ ⟨6,[3,4,0,1,2],5⟩,
    pair ⟨5,[2,1,0,4,3],6⟩ ⟨6,[5,4,3,2,1],0⟩,
    pair ⟨5,[6,3,4,0,1],2⟩ ⟨6,[0,1,2,3,4],5⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[5,2,1,0,4],3⟩,
    pair ⟨5,[2,1,0,6,3],4⟩ ⟨6,[5,4,3,2,1],0⟩]

def cert0125634 : List Cert := [
    pair ⟨2,[1,0,4,3,6],5⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[4,0,1,2,5],6⟩,
    ⟨[⟨3,[6,0,1,2,5],4⟩],[⟨0,[4,5,6,3,2],1⟩],1,1⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,3,4,0,1],2⟩,
    ⟨[],[⟨0,[6,3,4,5,2],1⟩,⟨0,[4,5,6,3,2],1⟩],1,1⟩,
    pair ⟨4,[3,6,5,2,1],0⟩ ⟨5,[6,0,1,2,3],4⟩,
    ⟨[⟨6,[3,2,1,0,4],5⟩],[⟨0,[1,2,5,4,3],6⟩],1,1⟩,
    pair ⟨6,[5,2,1,0,4],3⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,5,6,3],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0125634 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,5,6,3,4]) :=
  table_sound (add := [(3,4),(5,6)]) (aux := aux0125634) (main := cert0125634)
    empty_start (by decide +kernel)

def aux0125643 : List Cert := [
    pair ⟨5,[2,1,0,6,4],3⟩ ⟨6,[5,4,3,0,1],2⟩,
    pair ⟨5,[6,0,1,2,3],4⟩ ⟨6,[4,3,0,1,2],5⟩,
    pair ⟨5,[2,1,0,3,4],6⟩ ⟨6,[5,4,3,2,1],0⟩,
    pair ⟨5,[6,4,3,0,1],2⟩ ⟨6,[0,1,2,3,4],5⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[5,2,1,0,3],4⟩,
    pair ⟨5,[2,1,0,6,4],3⟩ ⟨6,[5,4,3,2,1],0⟩]

def cert0125643 : List Cert := [
    pair ⟨2,[1,0,3,4,6],5⟩ ⟨3,[4,5,6,0,1],2⟩,
    ⟨[⟨2,[1,0,3,4,5],6⟩,⟨3,[4,5,2,1,0],6⟩],[⟨0,[6,4,3,2],1⟩],2,1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[4,6,5,2,1],0⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,4,3,0,1],2⟩,
    pair ⟨4,[3,0,1,2,5],6⟩ ⟨5,[6,0,1,2,3],4⟩,
    ⟨[⟨5,[2,1,0,6,4],3⟩,⟨5,[6,4,3,2,1],0⟩],[⟨0,[3,4,5,2],1⟩],1,2⟩,
    pair ⟨6,[5,4,3,0,1],2⟩ ⟨0,[1,2,3,4,6],5⟩,
    pair ⟨6,[5,2,1,0,3],4⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,5,6,4],3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0125643 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,5,6,4,3]) :=
  table_sound (add := [(5,6)]) (aux := aux0125643) (main := cert0125643)
    empty_start (by decide +kernel)

def aux0126453 : List Cert := [
    pair ⟨4,[3,5,6,0,1],2⟩ ⟨5,[4,6,2,1,0],3⟩,
    pair ⟨4,[5,6,0,1,2],3⟩ ⟨5,[3,0,1,2,6],4⟩,
    pair ⟨4,[6,0,1,2,3],5⟩ ⟨5,[4,3,0,1,2],6⟩,
    pair ⟨4,[6,5,3,2,1],0⟩ ⟨5,[4,3,0,1,2],6⟩,
    pair ⟨4,[6,5,3,0,1],2⟩ ⟨5,[4,3,2,1,0],6⟩,
    pair ⟨4,[5,3,2,1,0],6⟩ ⟨5,[6,2,1,0,3],4⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[4,6,2,1,0],3⟩,
    pair ⟨4,[3,5,6,2,1],0⟩ ⟨5,[4,6,0,1,2],3⟩]

def cert0126453 : List Cert := [
    pair ⟨2,[1,0,3,4,5],6⟩ ⟨3,[5,4,6,0,1],2⟩,
    ⟨[⟨2,[1,0,6,5,3],4⟩,⟨3,[0,1,2,6,5],4⟩],[⟨0,[6,4,3,2],1⟩],2,1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[0,1,2,6,4],5⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,4,6,2,1],0⟩,
    ⟨[⟨4,[6,5,3,0,1],2⟩,⟨4,[5,3,2,1,0],6⟩],[⟨0,[3,4,6,2],1⟩],1,2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[5,3,0,1,2],6⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[5,6,2,1,0],3⟩,
    pair ⟨3,[5,4,6,2,1],0⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,5,3,0,1],2⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[2,1,0,3,5],4⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[2,1,0,3,4],5⟩,
    ⟨[⟨5,[4,6,0,1,2],3⟩,⟨5,[3,4,6,2,1],0⟩],[⟨0,[3,5,6,2],1⟩],1,2⟩,
    pair ⟨6,[5,4,3,0,1],2⟩ ⟨0,[1,2,3,5,4],6⟩,
    pair ⟨6,[2,1,0,3,5],4⟩ ⟨0,[1,2,3,4,5],6⟩,
    ⟨[⟨6,[2,1,0,3,4],5⟩,⟨0,[1,2,3,4,6],5⟩],[⟨0,[1,2,3,5],6⟩],2,1⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,2,6,4,5],3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0126453 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,2,6,4,5,3]) :=
  table_sound (add := [(4,5)]) (aux := aux0126453) (main := cert0126453)
    empty_start (by decide +kernel)

def aux0132465 : List Cert := [
    pair ⟨0,[6,5,4,2,3],1⟩ ⟨1,[0,5,6,4,3],2⟩,
    ⟨[⟨0,[5,6,4,2,1],3⟩,⟨1,[0,5,6,4,2],3⟩],[⟨0,[1,3,4,5],6⟩],1,2⟩,
    ⟨[⟨0,[1,3,2,4,6],5⟩,⟨1,[2,3,4,6,0],5⟩],[⟨0,[5,4,2,3],1⟩],1,2⟩,
    pair ⟨0,[1,2,3,4,5],6⟩ ⟨1,[3,2,4,6,5],0⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[0,5,6,4,2],3⟩,
    ⟨[⟨0,[6,5,4,3,1],2⟩,⟨1,[0,5,6,4,3],2⟩],[⟨0,[6,5,4,2],1⟩],2,1⟩,
    ⟨[⟨0,[1,3,2,4,5],6⟩,⟨1,[2,3,4,5,0],6⟩],[⟨0,[6,4,3,2],1⟩],2,1⟩,
    pair ⟨0,[1,2,3,4,6],5⟩ ⟨1,[3,2,4,5,6],0⟩]

def cert0132465 : List Cert := [
    pair ⟨1,[0,6,5,4,2],3⟩ ⟨2,[3,4,6,5,0],1⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[3,1,0,5,6],4⟩,
    ⟨[⟨1,[3,2,4,5,0],6⟩],[⟨0,[5,6,4,3,2],1⟩],1,1⟩,
    ⟨[⟨1,[3,2,4,5,6],0⟩],[⟨0,[5,6,4,3,2],1⟩],1,1⟩,
    pair ⟨3,[2,4,5,6,0],1⟩ ⟨4,[6,5,0,1,2],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,5,0,1,3],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[2,3,1,0,5],6⟩,
    ⟨[⟨3,[1,2,4,5,6],0⟩],[⟨0,[5,6,4,3,2],1⟩],1,1⟩,
    ⟨[⟨5,[0,6,4,3,2],1⟩],[⟨0,[1,3,2,4,5],6⟩],1,1⟩,
    pair ⟨4,[6,5,0,1,3],2⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨4,[3,2,1,0,5],6⟩ ⟨5,[6,0,1,3,2],4⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,4,2,3,1],0⟩,
    ⟨[⟨0,[5,6,4,3,2],1⟩],[⟨0,[1,3,2,4,5],6⟩],1,1⟩,
    ⟨[⟨0,[5,6,4,3,1],2⟩],[⟨0,[1,3,2,4,5],6⟩],1,1⟩,
    pair ⟨6,[5,0,1,2,3],4⟩ ⟨0,[1,3,2,4,5],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,2,4,6],5⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0132465 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,2,4,6,5]) :=
  table_sound (add := [(0,1)]) (aux := aux0132465) (main := cert0132465)
    first_units (by decide +kernel)

def aux0132564 : List Cert := [
    pair ⟨2,[3,4,5,6,0],1⟩ ⟨3,[1,0,4,6,5],2⟩,
    pair ⟨2,[5,6,4,0,1],3⟩ ⟨3,[2,1,0,6,5],4⟩,
    pair ⟨2,[5,6,0,1,3],4⟩ ⟨3,[2,1,0,4,6],5⟩,
    pair ⟨2,[3,1,0,4,5],6⟩ ⟨3,[4,6,5,2,1],0⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[2,5,6,4,0],1⟩,
    pair ⟨2,[3,1,0,4,6],5⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨2,[3,1,0,6,5],4⟩ ⟨3,[4,0,1,2,5],6⟩,
    pair ⟨2,[3,1,0,6,5],4⟩ ⟨3,[4,6,5,2,1],0⟩,
    pair ⟨5,[4,6,0,1,3],2⟩ ⟨6,[5,2,3,4,0],1⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[5,2,3,1,0],4⟩,
    pair ⟨5,[6,0,1,2,3],4⟩ ⟨6,[4,0,1,3,2],5⟩,
    pair ⟨5,[2,3,1,0,4],6⟩ ⟨6,[5,4,3,2,1],0⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[5,2,3,4,0],1⟩,
    pair ⟨5,[6,4,0,1,3],2⟩ ⟨6,[0,1,2,3,4],5⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[5,2,3,1,0],4⟩,
    pair ⟨5,[2,3,1,0,6],4⟩ ⟨6,[5,4,3,2,1],0⟩]

def cert0132564 : List Cert := [
    pair ⟨1,[0,4,6,5,2],3⟩ ⟨2,[3,4,5,6,0],1⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[3,1,0,4,6],5⟩,
    pair ⟨1,[0,6,5,2,3],4⟩ ⟨2,[3,1,0,4,5],6⟩,
    ⟨[⟨2,[3,1,0,6,5],4⟩,⟨2,[5,6,4,3,1],0⟩],[⟨0,[4,6,5,2],1⟩],1,2⟩,
    pair ⟨3,[2,5,6,4,0],1⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[2,1,0,4,6],5⟩ ⟨4,[5,6,0,1,3],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[0,1,3,2,5],6⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,5,2,3,1],0⟩,
    pair ⟨4,[3,2,5,6,0],1⟩ ⟨5,[6,4,0,1,2],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,4,0,1,3],2⟩,
    pair ⟨4,[0,1,3,2,5],6⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨4,[6,5,2,3,1],0⟩ ⟨5,[6,0,1,2,3],4⟩,
    ⟨[⟨6,[5,2,1,0,4],3⟩],[⟨0,[6,4,5,2,3],1⟩],1,1⟩,
    pair ⟨6,[5,4,0,1,3],2⟩ ⟨0,[1,2,3,4,6],5⟩,
    pair ⟨6,[5,2,3,1,0],4⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,2,5,6],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0132564 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,2,5,6,4]) :=
  table_sound (add := [(2,3),(5,6)]) (aux := aux0132564) (main := cert0132564)
    empty_start (by decide +kernel)

def cert0134625 : List Cert := [
    pair ⟨1,[0,6,2,5,4],3⟩ ⟨2,[3,4,6,5,0],1⟩,
    pair ⟨1,[0,5,4,3,2],6⟩ ⟨2,[5,6,0,1,3],4⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[5,0,1,3,4],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[6,4,3,1,0],5⟩,
    pair ⟨1,[0,6,4,3,2],5⟩ ⟨2,[6,5,4,3,1],0⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[4,6,2,5,0],1⟩,
    pair ⟨2,[6,5,0,1,3],4⟩ ⟨3,[4,5,2,1,0],6⟩,
    pair ⟨2,[5,4,3,1,0],6⟩ ⟨3,[4,6,5,0,1],2⟩,
    pair ⟨2,[6,0,1,3,4],5⟩ ⟨3,[4,6,5,0,1],2⟩,
    pair ⟨2,[6,5,4,3,1],0⟩ ⟨3,[4,6,0,1,2],5⟩,
    pair ⟨4,[3,2,6,5,0],1⟩ ⟨5,[2,1,0,6,4],3⟩,
    pair ⟨4,[3,2,1,0,5],6⟩ ⟨5,[2,6,0,1,3],4⟩,
    pair ⟨4,[3,1,0,6,5],2⟩ ⟨5,[0,1,2,3,4],6⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[0,1,3,4,6],2⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[2,6,4,3,1],0⟩,
    pair ⟨5,[2,1,0,6,4],3⟩ ⟨6,[2,3,4,5,0],1⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[2,5,0,1,3],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,3,1,0,5],2⟩,
    pair ⟨5,[4,3,1,0,6],2⟩ ⟨6,[4,3,2,1,0],5⟩,
    pair ⟨5,[2,6,4,3,1],0⟩ ⟨6,[0,1,2,3,4],5⟩,
    pair ⟨6,[4,3,2,5,0],1⟩ ⟨0,[1,2,6,5,4],3⟩,
    pair ⟨6,[5,0,1,2,3],4⟩ ⟨0,[1,3,4,5,2],6⟩,
    pair ⟨6,[4,3,1,0,5],2⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[4,3,2,1,0],5⟩ ⟨0,[1,3,4,5,6],2⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,4,6,2],5⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0134625 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,4,6,2,5]) :=
  table_sound (add := []) (aux := []) (main := cert0134625)
    empty_start (by decide +kernel)

def cert0135264 : List Cert := [
    pair ⟨1,[0,6,2,5,4],3⟩ ⟨2,[3,5,6,4,0],1⟩,
    pair ⟨1,[0,6,2,3,4],5⟩ ⟨2,[5,6,4,0,1],3⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[6,4,0,1,3],5⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[5,3,1,0,4],6⟩,
    pair ⟨1,[0,6,2,5,3],4⟩ ⟨2,[3,1,0,4,5],6⟩,
    pair ⟨1,[0,6,5,2,3],4⟩ ⟨2,[6,4,5,3,1],0⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,2,6,4,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[1,0,4,6,2],5⟩,
    pair ⟨2,[1,0,6,4,3],5⟩ ⟨3,[1,0,4,5,6],2⟩,
    pair ⟨2,[1,0,4,3,5],6⟩ ⟨3,[1,0,6,4,5],2⟩,
    pair ⟨2,[1,0,6,5,3],4⟩ ⟨3,[1,0,4,5,2],6⟩,
    pair ⟨2,[5,6,0,1,3],4⟩ ⟨3,[5,4,6,2,1],0⟩,
    pair ⟨3,[2,5,4,6,0],1⟩ ⟨4,[0,1,2,6,5],3⟩,
    pair ⟨3,[2,1,0,4,6],5⟩ ⟨4,[5,2,6,0,1],3⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[0,1,3,5,6],2⟩,
    pair ⟨3,[2,1,0,4,5],6⟩ ⟨4,[6,0,1,3,5],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[0,1,3,5,2],6⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,2,5,3,1],0⟩,
    pair ⟨4,[3,5,2,6,0],1⟩ ⟨5,[6,4,0,1,2],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[2,6,4,0,1],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[3,1,0,4,6],2⟩,
    pair ⟨4,[3,1,0,6,5],2⟩ ⟨5,[3,2,1,0,4],6⟩,
    pair ⟨4,[3,5,2,1,0],6⟩ ⟨5,[6,2,3,1,0],4⟩,
    pair ⟨4,[3,5,6,2,1],0⟩ ⟨5,[2,3,1,0,6],4⟩,
    pair ⟨5,[4,3,2,6,0],1⟩ ⟨6,[4,0,1,2,5],3⟩,
    pair ⟨5,[2,1,0,6,4],3⟩ ⟨6,[2,3,1,0,4],5⟩,
    pair ⟨5,[4,3,1,0,6],2⟩ ⟨6,[4,0,1,2,3],5⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,0,1,3,5],2⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[2,5,3,1,0],4⟩,
    pair ⟨5,[4,6,2,3,1],0⟩ ⟨6,[0,1,2,5,3],4⟩,
    pair ⟨6,[5,2,3,4,0],1⟩ ⟨0,[1,2,6,4,5],3⟩,
    pair ⟨6,[5,4,0,1,2],3⟩ ⟨0,[1,3,4,6,2],5⟩,
    pair ⟨6,[5,4,0,1,3],2⟩ ⟨0,[1,2,6,4,3],5⟩,
    pair ⟨6,[5,4,0,1,3],2⟩ ⟨0,[1,2,5,3,4],6⟩,
    pair ⟨6,[5,3,2,1,0],4⟩ ⟨0,[1,3,4,5,2],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,5,2,6],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0135264 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,5,2,6,4]) :=
  table_sound (add := []) (aux := []) (main := cert0135264)
    empty_start (by decide +kernel)

def aux0135462 : List Cert := [
    pair ⟨0,[2,6,5,4,3],1⟩ ⟨1,[0,6,4,5,3],2⟩,
    pair ⟨0,[6,5,4,3,1],2⟩ ⟨1,[0,2,6,4,5],3⟩,
    pair ⟨0,[1,2,6,4,5],3⟩ ⟨1,[3,2,0,6,5],4⟩,
    pair ⟨0,[6,2,1,3,4],5⟩ ⟨1,[0,2,3,5,4],6⟩,
    pair ⟨0,[1,2,3,4,5],6⟩ ⟨1,[3,5,4,6,2],0⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[0,2,6,4,5],3⟩,
    pair ⟨0,[1,2,6,5,4],3⟩ ⟨1,[3,2,0,6,4],5⟩,
    pair ⟨0,[6,2,1,3,5],4⟩ ⟨1,[0,2,3,4,5],6⟩,
    pair ⟨0,[6,5,4,3,1],2⟩ ⟨1,[0,2,3,5,4],6⟩,
    pair ⟨0,[1,3,4,5,6],2⟩ ⟨1,[2,3,5,4,6],0⟩,
    pair ⟨4,[3,5,6,2,0],1⟩ ⟨5,[4,6,0,1,3],2⟩,
    pair ⟨4,[3,5,6,0,1],2⟩ ⟨5,[4,6,2,0,1],3⟩,
    pair ⟨4,[5,6,0,1,2],3⟩ ⟨5,[3,1,0,2,6],4⟩,
    pair ⟨4,[6,0,1,2,3],5⟩ ⟨5,[4,3,1,0,2],6⟩,
    pair ⟨4,[5,3,1,0,2],6⟩ ⟨5,[6,4,3,2,1],0⟩,
    pair ⟨4,[3,5,6,2,0],1⟩ ⟨5,[4,6,0,1,2],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[4,6,2,0,1],3⟩,
    pair ⟨4,[5,3,2,1,0],6⟩ ⟨5,[6,2,0,1,3],4⟩,
    pair ⟨4,[5,3,2,1,0],6⟩ ⟨5,[6,4,3,1,0],2⟩,
    pair ⟨4,[3,5,6,0,1],2⟩ ⟨5,[4,6,2,3,1],0⟩]

def cert0135462 : List Cert := [
    pair ⟨1,[0,2,6,5,4],3⟩ ⟨2,[3,5,4,6,0],1⟩,
    pair ⟨1,[0,2,6,5,4],3⟩ ⟨2,[3,1,0,6,4],5⟩,
    pair ⟨1,[0,6,2,3,5],4⟩ ⟨2,[0,1,3,4,5],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[0,1,3,5,4],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[6,4,5,3,1],0⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,4,6,2,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[1,0,2,6,4],5⟩,
    ⟨[⟨2,[1,0,6,5,3],4⟩,⟨3,[1,0,2,6,5],4⟩],[⟨0,[6,4,3,2],1⟩],2,1⟩,
    pair ⟨2,[0,1,3,4,5],6⟩ ⟨3,[5,4,6,0,1],2⟩,
    pair ⟨2,[6,5,4,3,1],0⟩ ⟨3,[5,4,6,0,1],2⟩,
    pair ⟨3,[5,4,6,2,0],1⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[5,6,2,0,1],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[5,3,1,0,2],6⟩,
    ⟨[⟨4,[5,3,2,1,0],6⟩,⟨4,[6,5,3,1,0],2⟩],[⟨0,[2,6,4,3],1⟩],1,2⟩,
    pair ⟨3,[5,4,6,0,1],2⟩ ⟨4,[5,6,2,3,1],0⟩,
    ⟨[⟨5,[4,3,2,6,0],1⟩,⟨6,[4,5,3,2],1⟩],[⟨0,[2,1,3,4,5],6⟩],2,1⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[2,0,1,3,4],5⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[2,0,1,3,5],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,5,3,1,0],2⟩,
    pair ⟨5,[4,3,1,0,6],2⟩ ⟨6,[4,5,3,2,1],0⟩,
    pair ⟨6,[5,4,3,2,0],1⟩ ⟨0,[1,2,6,4,5],3⟩,
    ⟨[⟨6,[2,0,1,3,4],5⟩,⟨0,[1,2,3,4,6],5⟩],[⟨0,[6,5,3,2],1⟩],2,1⟩,
    pair ⟨6,[2,0,1,3,5],4⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,1,0],2⟩ ⟨0,[1,2,3,5,4],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,5,4,6],2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0135462 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,5,4,6,2]) :=
  table_sound (add := [(0,1),(4,5)]) (aux := aux0135462) (main := cert0135462)
    empty_start (by decide +kernel)

def cert0135624 : List Cert := [
    pair ⟨1,[0,6,5,4,2],3⟩ ⟨2,[6,5,3,4,0],1⟩,
    pair ⟨1,[0,4,3,2,6],5⟩ ⟨2,[4,5,6,0,1],3⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[4,0,1,3,5],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[6,5,3,1,0],4⟩,
    pair ⟨1,[0,6,5,3,2],4⟩ ⟨2,[6,5,4,3,1],0⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,6,2,4,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[1,0,4,2,6],5⟩,
    pair ⟨2,[1,0,4,3,5],6⟩ ⟨3,[1,0,6,5,4],2⟩,
    pair ⟨2,[1,0,6,5,3],4⟩ ⟨3,[1,0,4,5,6],2⟩,
    pair ⟨2,[6,5,4,3,1],0⟩ ⟨3,[5,6,0,1,2],4⟩,
    pair ⟨3,[2,6,5,4,0],1⟩ ⟨4,[2,1,0,6,5],3⟩,
    pair ⟨3,[1,0,4,2,6],5⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[1,0,6,5,4],2⟩ ⟨4,[0,1,2,3,5],6⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[0,1,3,5,6],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[2,6,5,3,1],0⟩,
    pair ⟨4,[2,1,0,6,5],3⟩ ⟨5,[6,2,3,4,0],1⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,2,4,0,1],3⟩,
    pair ⟨4,[0,1,2,3,5],6⟩ ⟨5,[6,0,1,3,4],2⟩,
    pair ⟨4,[3,5,6,0,1],2⟩ ⟨5,[6,2,3,1,0],4⟩,
    pair ⟨4,[3,5,6,2,1],0⟩ ⟨5,[6,0,1,3,2],4⟩,
    pair ⟨6,[5,3,2,4,0],1⟩ ⟨0,[1,2,6,5,4],3⟩,
    pair ⟨6,[5,4,0,1,2],3⟩ ⟨0,[1,3,4,2,6],5⟩,
    pair ⟨6,[5,4,0,1,3],2⟩ ⟨0,[1,2,4,3,5],6⟩,
    pair ⟨6,[5,4,0,1,3],2⟩ ⟨0,[1,2,6,5,3],4⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,5,6,2],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0135624 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,5,6,2,4]) :=
  table_sound (add := []) (aux := []) (main := cert0135624)
    empty_start (by decide +kernel)

def cert0135642 : List Cert := [
    pair ⟨1,[0,2,4,6,5],3⟩ ⟨2,[3,4,5,6,0],1⟩,
    pair ⟨1,[0,6,5,4,2],3⟩ ⟨2,[0,1,3,4,6],5⟩,
    pair ⟨1,[0,6,5,3,2],4⟩ ⟨2,[0,1,3,4,5],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[0,1,3,5,6],4⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[4,6,5,3,1],0⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,6,4,2,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[1,0,2,4,6],5⟩,
    pair ⟨2,[1,0,6,5,3],4⟩ ⟨3,[1,0,2,4,5],6⟩,
    pair ⟨2,[0,1,3,5,6],4⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨2,[4,6,5,3,1],0⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨3,[5,6,4,2,0],1⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[1,0,2,4,6],5⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[2,0,1,3,5],6⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,5,3,1,0],2⟩,
    pair ⟨3,[1,0,6,5,4],2⟩ ⟨4,[6,5,3,2,1],0⟩,
    pair ⟨4,[6,5,3,2,0],1⟩ ⟨5,[6,0,1,2,4],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,4,2,0,1],3⟩,
    pair ⟨4,[2,0,1,3,5],6⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨4,[6,5,3,1,0],2⟩ ⟨5,[6,0,1,2,3],4⟩,
    pair ⟨4,[3,5,6,0,1],2⟩ ⟨5,[6,4,2,3,1],0⟩,
    pair ⟨6,[5,4,3,2,0],1⟩ ⟨0,[1,2,4,6,5],3⟩,
    pair ⟨6,[5,4,2,0,1],3⟩ ⟨0,[1,2,3,4,6],5⟩,
    pair ⟨6,[5,3,1,0,2],4⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,1,0],2⟩ ⟨0,[1,2,3,5,6],4⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,5,6,4],2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0135642 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,5,6,4,2]) :=
  table_sound (add := []) (aux := []) (main := cert0135642)
    empty_start (by decide +kernel)

def aux0136254 : List Cert := [
    pair ⟨0,[6,2,5,4,3],1⟩ ⟨1,[0,4,5,6,3],2⟩,
    pair ⟨0,[6,5,4,3,1],2⟩ ⟨1,[0,4,5,2,6],3⟩,
    pair ⟨0,[6,3,1,2,5],4⟩ ⟨1,[0,4,5,6,2],3⟩,
    pair ⟨0,[6,2,1,3,4],5⟩ ⟨1,[0,4,5,2,3],6⟩,
    pair ⟨0,[1,2,3,4,5],6⟩ ⟨1,[3,6,2,5,4],0⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[0,4,5,2,6],3⟩,
    pair ⟨0,[1,2,6,5,4],3⟩ ⟨1,[3,2,5,4,0],6⟩,
    pair ⟨0,[6,5,4,3,1],2⟩ ⟨1,[0,4,5,2,3],6⟩,
    pair ⟨0,[6,2,1,3,4],5⟩ ⟨1,[0,4,5,6,3],2⟩,
    pair ⟨0,[1,2,3,6,5],4⟩ ⟨1,[3,4,5,2,6],0⟩,
    pair ⟨4,[3,2,5,6,0],1⟩ ⟨5,[4,0,1,3,6],2⟩,
    pair ⟨4,[3,1,0,6,5],2⟩ ⟨5,[4,0,1,2,6],3⟩,
    pair ⟨4,[5,6,0,1,2],3⟩ ⟨5,[2,6,3,1,0],4⟩,
    pair ⟨4,[3,1,0,6,2],5⟩ ⟨5,[4,0,1,2,3],6⟩,
    pair ⟨4,[3,6,5,2,1],0⟩ ⟨5,[4,0,1,3,2],6⟩,
    pair ⟨4,[3,2,5,6,0],1⟩ ⟨5,[4,0,1,2,6],3⟩,
    pair ⟨4,[5,2,3,1,0],6⟩ ⟨5,[6,2,1,0,4],3⟩,
    pair ⟨4,[3,1,0,6,5],2⟩ ⟨5,[4,0,1,2,3],6⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[4,0,1,3,6],2⟩,
    pair ⟨4,[5,6,3,2,1],0⟩ ⟨5,[2,6,0,1,3],4⟩]

def cert0136254 : List Cert := [
    pair ⟨1,[0,6,2,5,4],3⟩ ⟨2,[3,6,5,4,0],1⟩,
    pair ⟨1,[0,6,2,5,4],3⟩ ⟨2,[3,1,0,4,5],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[5,4,0,1,3],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[6,3,1,0,4],5⟩,
    pair ⟨1,[0,6,3,2,5],4⟩ ⟨2,[6,5,4,3,1],0⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[6,2,5,4,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[1,0,4,5,2],6⟩,
    pair ⟨2,[5,4,3,1,0],6⟩ ⟨3,[6,5,4,0,1],2⟩,
    pair ⟨2,[1,0,6,3,4],5⟩ ⟨3,[1,0,4,5,6],2⟩,
    pair ⟨2,[6,5,4,3,1],0⟩ ⟨3,[6,0,1,2,5],4⟩,
    pair ⟨3,[2,6,5,4,0],1⟩ ⟨4,[5,2,1,0,6],3⟩,
    pair ⟨3,[2,1,0,4,5],6⟩ ⟨4,[5,2,6,0,1],3⟩,
    pair ⟨3,[6,5,4,0,1],2⟩ ⟨4,[5,2,3,1,0],6⟩,
    pair ⟨3,[6,2,1,0,4],5⟩ ⟨4,[5,6,0,1,3],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[5,2,6,3,1],0⟩,
    ⟨[⟨5,[4,3,2,6,0],1⟩,⟨6,[0,1,2,5,4],3⟩],[⟨0,[4,5,6,3,2],1⟩],2,1⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[2,5,4,0,1],3⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[3,1,0,4,5],2⟩,
    pair ⟨5,[4,3,1,0,6],2⟩ ⟨6,[3,2,1,0,4],5⟩,
    pair ⟨5,[4,3,6,2,1],0⟩ ⟨6,[0,1,3,2,5],4⟩,
    pair ⟨6,[3,2,5,4,0],1⟩ ⟨0,[1,2,6,5,4],3⟩,
    pair ⟨6,[5,4,0,1,2],3⟩ ⟨0,[1,3,4,5,2],6⟩,
    pair ⟨6,[5,4,0,1,3],2⟩ ⟨0,[1,2,5,4,3],6⟩,
    pair ⟨6,[5,4,0,1,3],2⟩ ⟨0,[1,2,6,3,4],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,6,2,5],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0136254 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,6,2,5,4]) :=
  table_sound (add := [(0,1),(4,5)]) (aux := aux0136254) (main := cert0136254)
    empty_start (by decide +kernel)

def cert0136425 : List Cert := [
    pair ⟨1,[0,6,5,2,4],3⟩ ⟨2,[3,6,4,5,0],1⟩,
    pair ⟨1,[0,6,5,4,2],3⟩ ⟨2,[5,0,1,3,4],6⟩,
    pair ⟨1,[0,6,5,2,3],4⟩ ⟨2,[4,5,0,1,3],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[5,0,1,3,6],4⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[4,6,3,1,0],5⟩,
    pair ⟨1,[0,6,3,2,4],5⟩ ⟨2,[5,6,4,3,1],0⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[6,4,2,5,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[1,0,5,2,4],6⟩,
    pair ⟨2,[1,0,5,4,3],6⟩ ⟨3,[1,0,6,5,2],4⟩,
    pair ⟨2,[1,0,5,6,3],4⟩ ⟨3,[1,0,6,4,5],2⟩,
    pair ⟨2,[1,0,6,3,4],5⟩ ⟨3,[1,0,5,6,4],2⟩,
    pair ⟨2,[4,3,1,0,6],5⟩ ⟨3,[6,4,5,2,1],0⟩,
    pair ⟨3,[2,4,6,5,0],1⟩ ⟨4,[5,2,1,0,6],3⟩,
    pair ⟨3,[2,1,0,5,4],6⟩ ⟨4,[2,5,6,0,1],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[2,5,0,1,3],6⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,3,1,0,5],2⟩,
    pair ⟨3,[1,0,6,5,4],2⟩ ⟨4,[6,3,2,1,0],5⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[2,5,6,3,1],0⟩,
    pair ⟨4,[3,2,5,6,0],1⟩ ⟨5,[0,1,2,4,6],3⟩,
    pair ⟨4,[3,2,1,0,5],6⟩ ⟨5,[2,4,6,0,1],3⟩,
    pair ⟨4,[2,3,1,0,5],6⟩ ⟨5,[2,1,0,6,3],4⟩,
    pair ⟨4,[3,1,0,6,5],2⟩ ⟨5,[0,1,2,3,6],4⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[0,1,3,6,4],2⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[2,4,6,3,1],0⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[3,4,2,5,0],1⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,2,5,0,1],3⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[3,1,0,5,2],4⟩,
    pair ⟨5,[2,1,0,6,3],4⟩ ⟨6,[4,5,0,1,3],2⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[4,2,3,1,0],5⟩,
    pair ⟨5,[4,6,3,2,1],0⟩ ⟨6,[0,1,3,4,2],5⟩,
    pair ⟨6,[3,2,4,5,0],1⟩ ⟨0,[1,2,5,6,4],3⟩,
    pair ⟨6,[5,0,1,2,4],3⟩ ⟨0,[1,3,2,5,4],6⟩,
    pair ⟨6,[5,0,1,3,2],4⟩ ⟨0,[1,2,5,4,3],6⟩,
    pair ⟨6,[5,0,1,2,3],4⟩ ⟨0,[1,3,6,4,5],2⟩,
    pair ⟨6,[5,0,1,3,4],2⟩ ⟨0,[1,2,3,6,4],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,6,4,2],5⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0136425 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,6,4,2,5]) :=
  table_sound (add := []) (aux := []) (main := cert0136425)
    empty_start (by decide +kernel)

def cert0136452 : List Cert := [
    pair ⟨1,[0,2,5,4,6],3⟩ ⟨2,[3,4,5,6,0],1⟩,
    pair ⟨1,[0,6,4,5,2],3⟩ ⟨2,[0,1,3,4,5],6⟩,
    pair ⟨1,[0,6,3,2,5],4⟩ ⟨2,[0,1,3,4,5],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[0,1,3,6,4],5⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[5,4,6,3,1],0⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[6,4,5,2,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[1,0,2,5,4],6⟩,
    pair ⟨2,[0,1,3,4,5],6⟩ ⟨3,[6,0,1,2,5],4⟩,
    pair ⟨2,[0,1,3,6,4],5⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨2,[5,4,6,3,1],0⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨3,[6,4,5,2,0],1⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[1,0,2,5,4],6⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[5,2,0,1,3],6⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[5,6,3,1,0],2⟩,
    pair ⟨3,[1,0,6,4,5],2⟩ ⟨4,[5,6,3,2,1],0⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[3,4,5,2,0],1⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,5,2,0,1],3⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[3,1,0,2,5],4⟩,
    pair ⟨5,[4,6,3,1,0],2⟩ ⟨6,[0,1,2,3,4],5⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[4,5,2,3,1],0⟩,
    pair ⟨6,[5,4,3,2,0],1⟩ ⟨0,[1,2,5,4,6],3⟩,
    pair ⟨6,[4,5,2,0,1],3⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[3,1,0,2,5],4⟩ ⟨0,[1,2,3,4,5],6⟩,
    pair ⟨6,[5,4,3,1,0],2⟩ ⟨0,[1,2,3,6,4],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,3,6,4,5],2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0136452 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,3,6,4,5,2]) :=
  table_sound (add := []) (aux := []) (main := cert0136452)
    empty_start (by decide +kernel)

def aux0143652 : List Cert := [
    pair ⟨0,[2,5,6,3,4],1⟩ ⟨1,[0,6,5,4,3],2⟩,
    pair ⟨0,[1,4,3,6,5],2⟩ ⟨1,[2,0,6,5,4],3⟩,
    pair ⟨0,[1,2,5,6,3],4⟩ ⟨1,[4,3,2,0,6],5⟩,
    pair ⟨0,[1,2,3,4,5],6⟩ ⟨1,[4,3,6,5,2],0⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[0,2,5,6,3],4⟩,
    pair ⟨0,[6,5,2,1,4],3⟩ ⟨1,[0,2,3,4,5],6⟩,
    pair ⟨0,[2,1,4,3,6],5⟩ ⟨1,[0,6,5,4,3],2⟩,
    pair ⟨0,[1,4,3,6,5],2⟩ ⟨1,[2,3,4,5,6],0⟩,
    pair ⟨3,[4,1,0,6,5],2⟩ ⟨4,[5,6,3,2,0],1⟩,
    pair ⟨3,[4,5,6,0,1],2⟩ ⟨4,[1,0,2,5,6],3⟩,
    pair ⟨3,[6,5,2,0,1],4⟩ ⟨4,[3,2,1,0,6],5⟩,
    pair ⟨3,[2,0,1,4,5],6⟩ ⟨4,[3,6,5,2,1],0⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[3,6,5,2,0],1⟩,
    pair ⟨3,[4,1,0,2,5],6⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[4,5,6,0,1],2⟩ ⟨4,[1,0,2,3,6],5⟩,
    pair ⟨3,[4,1,0,6,5],2⟩ ⟨4,[5,6,3,2,1],0⟩,
    pair ⟨5,[6,0,1,4,3],2⟩ ⟨6,[3,4,5,2,0],1⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[5,2,0,1,4],3⟩,
    pair ⟨5,[6,0,1,2,3],4⟩ ⟨6,[3,4,1,0,2],5⟩,
    pair ⟨5,[2,0,1,4,3],6⟩ ⟨6,[5,4,3,2,1],0⟩,
    pair ⟨5,[6,0,1,2,3],4⟩ ⟨6,[3,4,5,2,0],1⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[5,2,0,1,4],3⟩,
    pair ⟨5,[6,3,4,1,0],2⟩ ⟨6,[0,1,2,3,4],5⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[5,2,3,4,1],0⟩]

def cert0143652 : List Cert := [
    pair ⟨1,[0,2,5,6,3],4⟩ ⟨2,[3,4,5,6,0],1⟩,
    pair ⟨1,[0,2,3,4,5],6⟩ ⟨2,[5,6,0,1,4],3⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[0,1,4,3,6],5⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[5,6,3,4,1],0⟩,
    ⟨[⟨3,[4,5,6,0,2],1⟩],[⟨0,[1,4,5,2,3],6⟩],1,1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[4,1,0,2,5],6⟩,
    pair ⟨2,[0,1,4,3,6],5⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨2,[5,6,3,4,1],0⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨4,[3,6,5,2,0],1⟩ ⟨5,[6,0,1,2,3],4⟩,
    ⟨[⟨5,[6,0,2,1,4],3⟩],[⟨0,[1,4,5,2,3],6⟩],1,1⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,3,4,1,0],2⟩,
    pair ⟨4,[3,6,5,2,1],0⟩ ⟨5,[6,0,1,4,3],2⟩,
    pair ⟨6,[5,4,3,2,0],1⟩ ⟨0,[1,2,5,6,3],4⟩,
    pair ⟨6,[5,2,0,1,4],3⟩ ⟨0,[1,2,3,4,5],6⟩,
    ⟨[⟨0,[2,1,4,3,6],5⟩],[⟨0,[1,4,5,2,3],6⟩],1,1⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,4,3,6,5],2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0143652 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,4,3,6,5,2]) :=
  table_sound (add := [(0,1),(3,4),(5,6)]) (aux := aux0143652) (main := cert0143652)
    empty_start (by decide +kernel)

def cert0146253 : List Cert := [
    pair ⟨1,[0,6,5,2,3],4⟩ ⟨2,[6,4,5,3,0],1⟩,
    pair ⟨1,[0,6,2,5,3],4⟩ ⟨2,[3,0,1,4,5],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[5,3,0,1,4],6⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[6,4,1,0,3],5⟩,
    pair ⟨1,[0,6,4,3,2],5⟩ ⟨2,[6,5,4,1,0],3⟩,
    pair ⟨1,[0,6,4,5,2],3⟩ ⟨2,[6,5,3,4,1],0⟩,
    pair ⟨2,[1,0,3,5,6],4⟩ ⟨3,[4,5,2,6,0],1⟩,
    pair ⟨2,[1,0,6,5,3],4⟩ ⟨3,[0,1,4,5,2],6⟩,
    pair ⟨2,[1,0,3,5,4],6⟩ ⟨3,[4,1,0,6,5],2⟩,
    pair ⟨2,[1,0,6,4,3],5⟩ ⟨3,[0,1,4,5,6],2⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[0,1,4,6,2],5⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,2,6,4,1],0⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,2,5,3,0],1⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[1,0,3,5,2],6⟩,
    pair ⟨3,[2,5,4,1,0],6⟩ ⟨4,[6,5,3,0,1],2⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[1,0,3,5,6],2⟩,
    pair ⟨3,[2,6,0,1,4],5⟩ ⟨4,[6,5,2,1,0],3⟩,
    pair ⟨3,[2,6,5,4,1],0⟩ ⟨4,[6,0,1,2,5],3⟩,
    pair ⟨4,[3,2,5,6,0],1⟩ ⟨5,[3,0,1,2,6],4⟩,
    pair ⟨4,[3,5,2,1,0],6⟩ ⟨5,[6,2,3,0,1],4⟩,
    pair ⟨4,[3,5,6,0,1],2⟩ ⟨5,[2,3,0,1,4],6⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[3,0,1,4,6],2⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[2,6,4,1,0],3⟩,
    pair ⟨4,[1,0,6,5,2],3⟩ ⟨5,[3,4,6,2,1],0⟩,
    pair ⟨5,[4,6,2,3,0],1⟩ ⟨6,[0,1,2,5,3],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[2,5,3,0,1],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,1,0,3,5],2⟩,
    pair ⟨5,[3,4,6,0,1],2⟩ ⟨6,[2,3,0,1,4],5⟩,
    pair ⟨5,[4,1,0,6,2],3⟩ ⟨6,[4,3,0,1,2],5⟩,
    pair ⟨5,[4,1,0,6,2],3⟩ ⟨6,[4,3,5,2,1],0⟩,
    pair ⟨6,[4,5,2,3,0],1⟩ ⟨0,[1,2,6,5,3],4⟩,
    pair ⟨6,[5,2,1,0,3],4⟩ ⟨0,[1,4,5,3,2],6⟩,
    pair ⟨6,[5,4,1,0,3],2⟩ ⟨0,[1,2,5,3,4],6⟩,
    pair ⟨6,[5,4,3,0,1],2⟩ ⟨0,[1,4,6,2,3],5⟩,
    pair ⟨6,[4,3,0,1,2],5⟩ ⟨0,[1,4,5,6,2],3⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,4,6,2,5],3⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0146253 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,4,6,2,5,3]) :=
  table_sound (add := []) (aux := []) (main := cert0146253)
    empty_start (by decide +kernel)

def cert0146352 : List Cert := [
    pair ⟨1,[0,2,3,6,5],4⟩ ⟨2,[5,3,4,6,0],1⟩,
    pair ⟨1,[0,6,5,2,3],4⟩ ⟨2,[0,1,4,5,3],6⟩,
    pair ⟨1,[0,6,4,5,2],3⟩ ⟨2,[0,1,4,3,5],6⟩,
    pair ⟨1,[0,6,4,3,2],5⟩ ⟨2,[0,1,4,5,6],3⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[0,1,4,6,3],5⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[5,3,6,4,1],0⟩,
    pair ⟨2,[1,0,6,5,3],4⟩ ⟨3,[6,4,5,2,0],1⟩,
    pair ⟨2,[1,0,6,3,5],4⟩ ⟨3,[4,1,0,2,5],6⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,2,0,1,4],6⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[6,4,1,0,2],5⟩,
    pair ⟨2,[1,0,6,4,3],5⟩ ⟨3,[6,5,4,1,0],2⟩,
    pair ⟨2,[5,6,3,4,1],0⟩ ⟨3,[5,4,6,0,1],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,3,5,2,0],1⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[1,0,2,5,3],6⟩,
    pair ⟨3,[2,0,1,4,5],6⟩ ⟨4,[6,0,1,2,5],3⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[1,0,2,5,6],3⟩,
    pair ⟨3,[2,0,1,4,6],5⟩ ⟨4,[5,3,6,0,1],2⟩,
    pair ⟨3,[2,5,6,4,1],0⟩ ⟨4,[5,3,6,0,1],2⟩,
    pair ⟨4,[3,6,5,2,0],1⟩ ⟨5,[3,2,1,0,6],4⟩,
    pair ⟨4,[3,5,2,1,0],6⟩ ⟨5,[6,3,2,0,1],4⟩,
    pair ⟨4,[3,5,2,1,0],6⟩ ⟨5,[6,4,1,0,2],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[2,0,1,4,6],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[3,6,4,1,0],2⟩,
    pair ⟨4,[3,5,6,0,1],2⟩ ⟨5,[2,3,6,4,1],0⟩,
    pair ⟨5,[4,6,3,2,0],1⟩ ⟨6,[0,1,2,5,3],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[3,5,2,0,1],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,1,0,2,5],3⟩,
    pair ⟨5,[4,6,0,1,2],3⟩ ⟨6,[3,4,1,0,2],5⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[4,1,0,2,3],5⟩,
    pair ⟨5,[4,1,0,6,3],2⟩ ⟨6,[4,3,5,2,1],0⟩,
    pair ⟨6,[5,4,3,2,0],1⟩ ⟨0,[1,2,5,3,6],4⟩,
    pair ⟨6,[5,3,2,0,1],4⟩ ⟨0,[1,2,5,4,3],6⟩,
    pair ⟨6,[5,4,1,0,2],3⟩ ⟨0,[1,2,5,3,4],6⟩,
    pair ⟨6,[5,2,0,1,4],3⟩ ⟨0,[1,2,3,6,4],5⟩,
    pair ⟨6,[5,3,4,1,0],2⟩ ⟨0,[1,2,3,6,4],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,4,6,3,5],2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0146352 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,4,6,3,5,2]) :=
  table_sound (add := []) (aux := []) (main := cert0146352)
    empty_start (by decide +kernel)

def aux0156342 : List Cert := [
    pair ⟨0,[2,4,3,6,5],1⟩ ⟨1,[0,6,5,4,3],2⟩,
    pair ⟨0,[1,5,6,3,4],2⟩ ⟨1,[2,0,6,5,4],3⟩,
    pair ⟨0,[6,5,1,2,3],4⟩ ⟨1,[0,2,4,3,6],5⟩,
    pair ⟨0,[1,2,3,4,5],6⟩ ⟨1,[5,6,3,4,2],0⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[0,2,4,3,6],5⟩,
    pair ⟨0,[6,5,1,2,4],3⟩ ⟨1,[0,2,3,4,5],6⟩,
    pair ⟨0,[2,1,5,6,3],4⟩ ⟨1,[0,6,5,4,3],2⟩,
    pair ⟨0,[1,5,6,3,4],2⟩ ⟨1,[2,3,4,5,6],0⟩,
    pair ⟨3,[2,4,5,6,0],1⟩ ⟨4,[3,6,5,1,0],2⟩,
    pair ⟨3,[4,5,6,0,1],2⟩ ⟨4,[2,0,1,5,6],3⟩,
    pair ⟨3,[6,5,1,0,2],4⟩ ⟨4,[3,2,1,0,6],5⟩,
    pair ⟨3,[6,5,4,2,1],0⟩ ⟨4,[3,2,0,1,5],6⟩,
    pair ⟨3,[6,5,4,2,0],1⟩ ⟨4,[3,2,1,0,6],5⟩,
    pair ⟨3,[4,2,0,1,5],6⟩ ⟨4,[5,6,0,1,2],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[3,6,5,1,0],2⟩,
    pair ⟨3,[4,5,6,0,1],2⟩ ⟨4,[2,3,6,5,1],0⟩,
    pair ⟨5,[1,0,6,3,4],2⟩ ⟨6,[5,4,3,2,0],1⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[5,1,0,2,4],3⟩,
    pair ⟨5,[6,0,1,2,3],4⟩ ⟨6,[3,4,2,0,1],5⟩,
    pair ⟨5,[1,0,2,4,3],6⟩ ⟨6,[5,4,3,2,1],0⟩,
    pair ⟨5,[6,3,4,2,0],1⟩ ⟨6,[0,1,2,3,4],5⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[5,1,0,2,4],3⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[5,1,0,2,3],4⟩,
    pair ⟨5,[1,0,6,3,4],2⟩ ⟨6,[5,4,3,2,1],0⟩]

def cert0156342 : List Cert := [
    pair ⟨1,[0,2,4,3,6],5⟩ ⟨2,[3,4,5,6,0],1⟩,
    ⟨[⟨1,[5,6,0,2,4],3⟩,⟨2,[3,4,5,1,0],6⟩],[],1,1⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[0,1,5,6,3],4⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[4,3,6,5,1],0⟩,
    ⟨[⟨2,[1,0,6,3,4],5⟩,⟨3,[6,5,4,2,0],1⟩],[],1,1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[4,2,0,1,5],6⟩,
    pair ⟨2,[0,1,5,6,3],4⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨2,[4,3,6,5,1],0⟩ ⟨3,[4,5,6,0,1],2⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[6,3,4,2,0],1⟩,
    pair ⟨4,[3,2,0,1,5],6⟩ ⟨5,[6,0,1,2,4],3⟩,
    pair ⟨4,[3,6,5,1,0],2⟩ ⟨5,[6,0,1,2,3],4⟩,
    ⟨[⟨4,[3,2,1,5,6],0⟩,⟨5,[1,0,6,3,4],2⟩],[],1,1⟩,
    pair ⟨6,[5,4,3,2,0],1⟩ ⟨0,[1,2,4,3,6],5⟩,
    pair ⟨6,[5,1,0,2,4],3⟩ ⟨0,[1,2,3,4,5],6⟩,
    ⟨[⟨6,[3,4,5,1,0],2⟩,⟨0,[1,2,3,6,5],4⟩],[],1,1⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[1,5,6,3,4],2⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0156342 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,1,5,6,3,4,2]) :=
  table_sound (add := [(0,1),(3,4),(5,6)]) (aux := aux0156342) (main := cert0156342)
    empty_start (by decide +kernel)

def cert0241635 : List Cert := [
    pair ⟨0,[6,5,3,4,1],2⟩ ⟨1,[6,3,2,4,5],0⟩,
    pair ⟨0,[6,5,3,2,1],4⟩ ⟨1,[6,3,4,5,0],2⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[6,3,5,0,2],4⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[4,2,0,5,3],6⟩,
    pair ⟨0,[6,1,2,4,5],3⟩ ⟨1,[4,3,2,0,5],6⟩,
    pair ⟨0,[6,5,4,1,2],3⟩ ⟨1,[6,3,4,2,0],5⟩,
    pair ⟨0,[6,1,2,4,3],5⟩ ⟨1,[4,5,6,3,2],0⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[4,1,6,3,5],0⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[0,5,3,6,1],4⟩,
    pair ⟨1,[0,6,5,3,2],4⟩ ⟨2,[0,5,4,3,6],1⟩,
    pair ⟨1,[0,2,4,3,5],6⟩ ⟨2,[3,6,0,5,4],1⟩,
    pair ⟨1,[0,6,5,4,2],3⟩ ⟨2,[0,5,3,4,1],6⟩,
    pair ⟨1,[0,6,3,2,4],5⟩ ⟨2,[0,5,6,1,4],3⟩,
    pair ⟨1,[0,2,4,3,6],5⟩ ⟨2,[3,5,4,1,6],0⟩,
    pair ⟨2,[1,4,3,5,6],0⟩ ⟨3,[6,1,0,5,4],2⟩,
    pair ⟨2,[1,0,6,5,3],4⟩ ⟨3,[6,1,4,5,0],2⟩,
    pair ⟨2,[1,0,6,3,5],4⟩ ⟨3,[4,2,0,5,6],1⟩,
    pair ⟨2,[1,0,5,4,3],6⟩ ⟨3,[5,6,0,2,4],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,0,2,4,1],6⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[6,1,4,2,0],5⟩,
    pair ⟨2,[1,0,6,3,4],5⟩ ⟨3,[5,6,1,4,2],0⟩,
    pair ⟨3,[2,4,1,6,5],0⟩ ⟨4,[5,3,6,0,1],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[1,6,3,5,0],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[2,0,5,3,6],1⟩,
    pair ⟨3,[2,0,6,5,4],1⟩ ⟨4,[2,1,0,5,3],6⟩,
    pair ⟨3,[2,1,4,5,0],6⟩ ⟨4,[2,0,1,6,5],3⟩,
    pair ⟨3,[2,0,6,1,4],5⟩ ⟨4,[2,1,0,5,6],3⟩,
    pair ⟨3,[2,1,4,5,6],0⟩ ⟨4,[2,0,1,6,3],5⟩,
    pair ⟨4,[3,2,1,6,5],0⟩ ⟨5,[3,6,0,1,4],2⟩,
    pair ⟨4,[3,6,5,0,1],2⟩ ⟨5,[3,2,0,6,1],4⟩,
    pair ⟨4,[3,2,0,5,6],1⟩ ⟨5,[3,6,0,1,2],4⟩,
    pair ⟨4,[3,2,1,0,5],6⟩ ⟨5,[3,6,0,2,4],1⟩,
    pair ⟨4,[3,5,0,2,1],6⟩ ⟨5,[6,0,1,4,2],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[0,2,4,1,6],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[3,6,1,4,2],0⟩,
    pair ⟨5,[4,3,2,1,6],0⟩ ⟨6,[3,5,0,1,4],2⟩,
    pair ⟨5,[4,3,6,1,0],2⟩ ⟨6,[0,5,3,2,1],4⟩,
    pair ⟨5,[4,3,2,0,6],1⟩ ⟨6,[3,5,0,1,2],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[3,5,0,2,4],1⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[1,4,2,0,5],3⟩,
    pair ⟨5,[4,2,1,0,6],3⟩ ⟨6,[1,4,3,2,0],5⟩,
    pair ⟨5,[4,3,6,1,2],0⟩ ⟨6,[0,1,4,2,3],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[5,3,6,1,4],2⟩,
    pair ⟨6,[5,3,2,0,1],4⟩ ⟨0,[5,4,3,6,1],2⟩,
    pair ⟨6,[5,4,3,2,0],1⟩ ⟨0,[5,3,6,1,2],4⟩,
    pair ⟨6,[5,3,4,2,0],1⟩ ⟨0,[5,4,1,2,3],6⟩,
    pair ⟨6,[5,4,1,0,2],3⟩ ⟨0,[5,3,4,2,1],6⟩,
    pair ⟨6,[5,0,1,2,4],3⟩ ⟨0,[2,3,6,1,4],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[2,4,1,6,3],5⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0241635 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,2,4,1,6,3,5]) :=
  table_sound (add := []) (aux := []) (main := cert0241635)
    empty_start (by decide +kernel)

def cert0246135 : List Cert := [
    pair ⟨0,[6,5,4,3,1],2⟩ ⟨1,[6,4,2,3,5],0⟩,
    pair ⟨0,[6,4,5,3,1],2⟩ ⟨1,[6,5,0,2,3],4⟩,
    pair ⟨0,[6,1,2,3,5],4⟩ ⟨1,[3,4,2,0,5],6⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[3,5,0,2,4],6⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[6,4,2,0,5],3⟩,
    pair ⟨0,[6,5,4,2,1],3⟩ ⟨1,[6,4,3,2,0],5⟩,
    pair ⟨0,[6,4,2,1,3],5⟩ ⟨1,[6,5,4,3,2],0⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[4,6,1,3,5],0⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[0,5,3,1,6],4⟩,
    pair ⟨1,[0,6,5,3,2],4⟩ ⟨2,[0,5,4,3,1],6⟩,
    pair ⟨1,[0,2,3,4,5],6⟩ ⟨2,[4,6,0,5,3],1⟩,
    pair ⟨1,[0,6,5,4,2],3⟩ ⟨2,[0,5,3,4,6],1⟩,
    pair ⟨1,[0,2,3,4,6],5⟩ ⟨2,[4,5,0,6,1],3⟩,
    pair ⟨1,[0,2,3,4,6],5⟩ ⟨2,[4,5,3,1,6],0⟩,
    pair ⟨2,[1,6,4,3,5],0⟩ ⟨3,[1,0,6,5,4],2⟩,
    pair ⟨2,[1,0,6,5,3],4⟩ ⟨3,[1,6,4,5,0],2⟩,
    pair ⟨2,[1,6,0,5,3],4⟩ ⟨3,[1,0,2,4,5],6⟩,
    pair ⟨2,[1,3,4,5,0],6⟩ ⟨3,[5,6,4,2,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[5,0,2,4,6],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[1,6,4,2,0],5⟩,
    pair ⟨2,[1,0,6,4,3],5⟩ ⟨3,[1,6,5,4,2],0⟩,
    pair ⟨3,[2,4,5,6,1],0⟩ ⟨4,[6,0,5,3,1],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,1,3,5,0],2⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[2,0,5,3,1],6⟩,
    pair ⟨3,[2,1,0,5,4],6⟩ ⟨4,[2,0,6,5,3],1⟩,
    pair ⟨3,[2,0,5,4,6],1⟩ ⟨4,[2,1,0,6,5],3⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[2,0,5,6,1],3⟩,
    pair ⟨3,[2,0,1,6,4],5⟩ ⟨4,[2,1,3,5,6],0⟩,
    pair ⟨4,[3,2,1,6,5],0⟩ ⟨5,[3,1,0,6,4],2⟩,
    pair ⟨4,[3,1,6,5,0],2⟩ ⟨5,[3,2,1,0,6],4⟩,
    pair ⟨4,[3,2,1,0,5],6⟩ ⟨5,[3,1,6,0,2],4⟩,
    pair ⟨4,[3,1,2,0,5],6⟩ ⟨5,[3,2,4,6,0],1⟩,
    pair ⟨4,[3,5,6,0,2],1⟩ ⟨5,[0,1,6,4,2],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[0,2,4,6,1],3⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[3,1,6,4,2],0⟩,
    pair ⟨5,[4,2,3,1,6],0⟩ ⟨6,[4,3,5,0,1],2⟩,
    pair ⟨5,[4,6,0,1,3],2⟩ ⟨6,[1,2,0,5,3],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[1,3,5,0,2],4⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,2,0,5,3],1⟩,
    pair ⟨5,[4,3,2,0,6],1⟩ ⟨6,[4,2,1,0,5],3⟩,
    pair ⟨5,[4,2,0,6,1],3⟩ ⟨6,[4,3,2,1,0],5⟩,
    pair ⟨5,[4,3,2,1,6],0⟩ ⟨6,[4,2,0,1,3],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[5,3,1,6,4],2⟩,
    pair ⟨6,[5,4,3,1,0],2⟩ ⟨0,[5,3,2,1,6],4⟩,
    pair ⟨6,[5,3,1,0,2],4⟩ ⟨0,[5,4,3,2,1],6⟩,
    pair ⟨6,[5,4,3,2,0],1⟩ ⟨0,[5,3,1,2,4],6⟩,
    pair ⟨6,[5,3,4,2,0],1⟩ ⟨0,[5,4,6,1,2],3⟩,
    pair ⟨6,[5,0,1,2,4],3⟩ ⟨0,[2,3,1,6,4],5⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[2,4,6,1,3],5⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0246135 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,2,4,6,1,3,5]) :=
  table_sound (add := []) (aux := []) (main := cert0246135)
    empty_start (by decide +kernel)

def cert0251364 : List Cert := [
    pair ⟨0,[6,5,4,3,1],2⟩ ⟨1,[5,2,3,6,4],0⟩,
    pair ⟨0,[6,3,4,5,1],2⟩ ⟨1,[3,2,0,4,6],5⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[3,6,4,0,2],5⟩,
    pair ⟨0,[6,5,4,3,2],1⟩ ⟨1,[5,2,0,4,6],3⟩,
    pair ⟨0,[6,4,5,1,2],3⟩ ⟨1,[3,4,0,2,5],6⟩,
    pair ⟨0,[6,5,2,1,3],4⟩ ⟨1,[5,4,0,2,3],6⟩,
    pair ⟨0,[6,5,2,1,3],4⟩ ⟨1,[5,4,6,3,2],0⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[5,1,3,6,4],0⟩,
    pair ⟨1,[0,6,5,4,3],2⟩ ⟨2,[0,4,6,3,1],5⟩,
    pair ⟨1,[0,6,4,3,2],5⟩ ⟨2,[0,4,5,6,3],1⟩,
    pair ⟨1,[0,6,4,5,2],3⟩ ⟨2,[0,4,3,6,5],1⟩,
    pair ⟨1,[0,6,4,5,2],3⟩ ⟨2,[0,4,3,1,5],6⟩,
    pair ⟨1,[0,6,5,2,3],4⟩ ⟨2,[0,4,5,1,3],6⟩,
    pair ⟨1,[0,2,3,6,5],4⟩ ⟨2,[5,1,3,4,6],0⟩,
    pair ⟨2,[1,5,4,3,6],0⟩ ⟨3,[1,0,4,6,5],2⟩,
    pair ⟨2,[1,0,6,3,4],5⟩ ⟨3,[1,5,6,4,0],2⟩,
    pair ⟨2,[1,3,4,0,6],5⟩ ⟨3,[6,4,5,2,0],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[6,4,0,2,5],1⟩,
    pair ⟨2,[1,0,6,5,4],3⟩ ⟨3,[1,5,2,0,4],6⟩,
    pair ⟨2,[0,1,5,4,3],6⟩ ⟨3,[1,2,5,6,0],4⟩,
    pair ⟨2,[1,5,4,3,6],0⟩ ⟨3,[1,0,2,5,6],4⟩,
    pair ⟨3,[2,1,5,4,6],0⟩ ⟨4,[0,1,3,6,5],2⟩,
    pair ⟨3,[2,1,0,4,6],5⟩ ⟨4,[5,1,3,6,0],2⟩,
    pair ⟨3,[2,1,0,6,4],5⟩ ⟨4,[0,2,5,6,3],1⟩,
    pair ⟨3,[2,0,6,4,5],1⟩ ⟨4,[0,1,2,5,6],3⟩,
    pair ⟨3,[2,1,0,4,5],6⟩ ⟨4,[6,0,2,5,1],3⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[0,2,5,1,3],6⟩,
    pair ⟨3,[2,1,0,6,5],4⟩ ⟨4,[6,3,1,5,2],0⟩,
    pair ⟨4,[3,1,0,6,5],2⟩ ⟨5,[1,2,3,6,4],0⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[1,3,6,4,0],2⟩,
    pair ⟨4,[3,2,1,0,6],5⟩ ⟨5,[2,0,4,6,3],1⟩,
    pair ⟨4,[3,2,0,6,5],1⟩ ⟨5,[2,1,0,4,6],3⟩,
    pair ⟨4,[3,2,5,1,0],6⟩ ⟨5,[6,4,0,2,1],3⟩,
    pair ⟨4,[3,2,0,1,5],6⟩ ⟨5,[2,1,3,6,0],4⟩,
    pair ⟨4,[3,2,1,5,6],0⟩ ⟨5,[2,0,1,3,6],4⟩,
    pair ⟨5,[4,6,3,2,1],0⟩ ⟨6,[0,4,3,1,5],2⟩,
    pair ⟨5,[4,3,6,0,1],2⟩ ⟨6,[4,0,2,3,1],5⟩,
    pair ⟨5,[4,3,6,0,2],1⟩ ⟨6,[4,0,1,3,2],5⟩,
    pair ⟨5,[4,3,6,0,2],1⟩ ⟨6,[4,0,1,5,2],3⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[4,0,2,5,1],3⟩,
    pair ⟨5,[4,3,2,1,0],6⟩ ⟨6,[3,1,5,2,0],4⟩,
    pair ⟨5,[4,6,3,2,1],0⟩ ⟨6,[0,2,5,1,3],4⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[4,6,3,1,5],2⟩,
    pair ⟨6,[5,4,3,1,0],2⟩ ⟨0,[4,6,3,2,1],5⟩,
    pair ⟨6,[5,4,3,2,0],1⟩ ⟨0,[4,6,3,1,2],5⟩,
    pair ⟨6,[5,2,1,0,4],3⟩ ⟨0,[2,3,6,4,5],1⟩,
    pair ⟨6,[5,4,0,1,2],3⟩ ⟨0,[2,5,1,3,4],6⟩,
    pair ⟨6,[5,2,3,1,0],4⟩ ⟨0,[2,1,5,4,3],6⟩,
    pair ⟨6,[5,4,3,2,1],0⟩ ⟨0,[2,5,1,3,6],4⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
lemma row0251364 : Excluded (polygon [0,1,2,3,4,5,6]) (polygon [0,2,5,1,3,6,4]) :=
  table_sound (add := []) (aux := []) (main := cert0251364)
    empty_start (by decide +kernel)

end SevenIntersections

namespace SevenIntersections

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
  {E F : List (Arc V)} {a b : V} {p q : List ℕ}

-- Fix a common starting vertex and number the vertices along the first
-- tour. The second order is a permutation of the same list fixing zero.
lemma Follow.vertices (h : Follow a E b) : E.map Arc.src ++ [b] = a :: E.map Arc.dst := by
  induction h with
  | nil => rfl
  | cons _ ih => rw [List.map_cons, List.cons_append, ih]; rfl

lemma Follow.steps (h : Follow a E b) (r : V → ℕ) :
    E.map (label r) = SevenIntersections.steps (r a) ((E.map Arc.dst).map r) := by
  induction h with
  | nil => rfl
  | cons _ ih => rw [List.map_cons, ih]; rfl

lemma Tour.order (h : Tour G S L E) (ha : a ∈ S) :
    ∃ l, (a :: l).Nodup ∧ (∀ z, z ∈ a :: l ↔ z ∈ S) ∧
      ∀ r : V → ℕ, (E.map (label r)).Perm (polygon ((a :: l).map r)) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((h.starts _).mpr ha)
  obtain ⟨A, hA, hp⟩ := h.cut he
  refine ⟨A.map Arc.src, (hp.map Arc.src).nodup (starts_nodup h.simple),
    fun z => (hp.map Arc.src).mem_iff.symm.trans (h.starts z), ?_⟩
  intro r
  have heq : (A.map Arc.src).map r ++ [r e.src] = r e.dst :: (A.map Arc.dst).map r := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using congrArg (List.map r) hA.vertices
  apply (hp.map (label r)).trans
  rw [List.map_cons, List.map_cons, polygon, trail, heq, steps, hA.steps]
  exact List.Perm.refl _

def Numbered (S : Finset V) (E F : List (Arc V)) (p q : List ℕ) : Prop :=
  ∃ r : V → ℕ, Set.InjOn r ↑S ∧ (∀ z ∈ S, r z ∈ p) ∧
    (E.map (label r)).Perm (polygon p) ∧ (F.map (label r)).Perm (polygon q)

lemma Scene.number (s : Scene G S L E F) :
    ∃ n q, S.card = n + 1 ∧ q.Perm ((List.range n).map Nat.succ) ∧
      Numbered S E F (0 :: (List.range n).map Nat.succ) (0 :: q) := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card from lt_of_lt_of_le (by decide) s.two)
  obtain ⟨l, hl, hm, hE⟩ := s.left.order ha
  obtain ⟨t, ht, hk, hF⟩ := s.right.order ha
  let r := fun z => (a :: l).idxOf z
  have perm : (a :: t).Perm (a :: l) :=
    (List.perm_ext_iff_of_nodup ht hl).mpr (fun z => (hk z).trans (hm z).symm)
  have idx : (a :: l).map r = List.range (a :: l).length := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range]
    intro i hi hj
    rw [List.getElem_map, List.getElem_range]
    exact hl.idxOf_getElem i _
  have nd : ((a :: l).map r).Nodup := idx.symm ▸ List.nodup_range
  have hp : (a :: l).map r = 0 :: (List.range l.length).map Nat.succ := by
    rw [idx, List.length_cons, List.range_succ_eq_map]
  have hS : (a :: l).toFinset = S := by
    ext z
    rw [List.mem_toFinset, hm]
  have hz : r a = 0 := by simp [r]
  have hq := perm.map r
  rw [hp, List.map_cons, hz] at hq
  refine ⟨l.length, t.map r, ?_, List.Perm.cons_inv hq, r, ?_, ?_, ?_, ?_⟩
  · rw [← hS, List.toFinset_card_of_nodup hl, List.length_cons]
  · exact fun _ h _ k he => List.inj_on_of_nodup_map nd ((hm _).mpr h) ((hm _).mpr k) he
  · intro z h
    rw [← hp]
    exact List.mem_map.mpr ⟨_, (hm z).mpr h, rfl⟩
  · rw [← hp]
    exact hE r
  · simpa only [List.map_cons, hz] using hF r

def renameEdge (u : ℕ → ℕ) (e : Edge) : Edge := edge (u e.1) (u e.2)

lemma rename_label (u : ℕ → ℕ) (r : V → ℕ) :
    renameEdge u ∘ label r = label (u ∘ r) := by
  funext e
  rcases le_total (r e.src) (r e.dst) with h | h
  · simp [renameEdge, label, edge, min_eq_left h, max_eq_right h]
  · apply edge_eq.mpr
    simp [label, edge, Same, min_eq_right h, max_eq_left h]

lemma Numbered.rename (h : Numbered S E F p q) {u : ℕ → ℕ} {U W : List Edge}
    (hn : (p.map u).Nodup) (hp : ((polygon p).map (renameEdge u)).Perm U)
    (hq : ((polygon q).map (renameEdge u)).Perm W) : Layout S E F U W := by
  obtain ⟨r, hi, hm, hE, hF⟩ := h
  refine ⟨u ∘ r, ?_, ?_, ?_⟩
  · intro a ha b hb h
    exact hi ha hb (List.inj_on_of_nodup_map hn (hm _ ha) (hm _ hb) h)
  · simpa only [List.map_map, rename_label] using (hE.map (renameEdge u)).trans hp
  · simpa only [List.map_map, rename_label] using (hF.map (renameEdge u)).trans hq

-- The seven low decimal digits are images of vertices 0 through 6
-- in increasing order of place value. The remaining part is twice the
-- index of the representative, plus one if the tours are exchanged.
def imageOf (code i : ℕ) := code / (10 ^ i) % 10

def orbitTest (p : List ℕ) (reps : List (List ℕ)) (q : List ℕ) (code : ℕ) : Bool :=
  match reps[code / 20000000]? with
  | none => false
  | some r =>
    let u := imageOf code
    let flip := code / 10000000 % 2 == 1
    decide (p.map u).Nodup &&
    decide (((polygon p).map (renameEdge u)).Perm (if flip then polygon r else polygon p)) &&
    decide (((polygon q).map (renameEdge u)).Perm (if flip then polygon p else polygon r))

def Checked (p : List ℕ) (reps : List (List ℕ)) : Prop :=
  ∀ r ∈ reps, Excluded (polygon p) (polygon r)

def Impossible (p q : List ℕ) : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {S : Finset V} {L : ℕ} {E F : List (Arc V)},
    Scene G S L E F → Numbered S E F p q → False

variable {reps : List (List ℕ)} {code : ℕ}

lemma orbit_sound (hr : Checked p reps) (h : orbitTest p reps q code = true) :
    Impossible p q := by
  intro V G S L E F s hn
  unfold orbitTest at h
  split at h
  · contradiction
  · rename_i r he
    have hh : Excluded (polygon p) (polygon r) := hr r (List.mem_of_getElem? he)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hp⟩, hq⟩ := h
    have lay := hn.rename hd hp hq
    split at lay
    · exact hh s.swap lay.swap
    · exact hh s lay

def batch (p : List ℕ) (reps : List (List ℕ)) :
    List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | q :: tail, code :: cs => orbitTest p reps q code && batch p reps tail cs
  | _, _ => false

lemma batch_sound (hr : Checked p reps) {qs : List (List ℕ)} {cs : List ℕ}
    (h : batch p reps qs cs = true) (hq : q ∈ qs) : Impossible p q := by
  induction qs generalizing cs with
  | nil => simp at hq
  | cons r rs ih =>
    cases cs with
    | nil => simp [batch] at h
    | cons c cs =>
      rw [batch, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hm
      · exact orbit_sound hr h.1
      · exact ih h.2 hm

def rowTest (p : List ℕ) (reps : List (List ℕ)) (i : ℕ) (cs : List ℕ) : Bool :=
  batch (0 :: p) reps ((p.erase i).permutations'.map (fun l => 0 :: i :: l)) cs

lemma row_sound {i : ℕ} {cs : List ℕ} (hr : Checked (0 :: p) reps)
    (h : rowTest p reps i cs = true) (hq : (i :: q).Perm p) : Impossible (0 :: p) (0 :: i :: q) := by
  have hi : i ∈ p := hq.mem_iff.mp List.mem_cons_self
  have ht := List.Perm.cons_inv (hq.trans (List.perm_cons_erase hi))
  intro V G S L E F s hn
  exact batch_sound hr h (List.mem_map.mpr ⟨q, List.mem_permutations'.mpr ht, rfl⟩) s hn

end SevenIntersections

namespace SevenIntersections

-- For each possible second vertex, the entries follow the order of
-- List.permutations' on the remaining vertices. Each entry is checked
-- as a permutation of the vertex labels taking both edge lists to a
-- previously checked row, allowing an exchange of the two colours.

def reps6 : List (List ℕ) :=
  [[0,1,2,3,4,5],
   [0,1,2,3,5,4],
   [0,1,2,4,5,3],
   [0,1,2,5,4,3],
   [0,1,3,2,5,4],
   [0,1,3,5,2,4],
   [0,1,3,5,4,2],
   [0,1,4,5,2,3],
   [0,1,5,3,4,2],
   [0,2,4,1,5,3]]

def aliases6_1 : List ℕ :=
  [543210,20105432,40054321,40012345,20054321,40234501,60321054,130201354,
   40543210,110425310,140543210,80321054,20543210,80543210,100543210,120543210,
   40345012,40321054,120321054,160543210,60543210,130245310,80105432,20321054]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok6_1 : rowTest [1,2,3,4,5] reps6 1 aliases6_1 = true := by
  decide +kernel

def aliases6_2 : List ℕ :=
  [20210543,40105432,40501234,20321054,80054321,100054321,120054321,160543210,
   130102453,180543210,100105432,120543210,160432105,120105432,100321054,80321054,
   120210543,100210543,180432105,130354201,40210543,110401352,110013524,40012345]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok6_2 : rowTest [1,2,3,4,5] reps6 2 aliases6_2 = true := by
  decide +kernel

def aliases6_3 : List ℕ :=
  [40123450,60432105,130420135,80105432,110042531,140432105,80432105,130310245,
   110104253,110310425,40210543,60543210,130013542,40450123,110240135,140543210,
   180321054,100432105,110524013,110352401,100105432,180543210,130453102,40543210]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok6_3 : rowTest [1,2,3,4,5] reps6 3 aliases6_3 = true := by
  decide +kernel

def aliases6_4 : List ℕ :=
  [40432105,120432105,160321054,120321054,130024531,80210543,20432105,40321054,
   180432105,100210543,120210543,40345012,110253104,100432105,180321054,100543210,
   110531042,40450123,130542013,80543210,100321054,120105432,160432105,20543210]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok6_4 : rowTest [1,2,3,4,5] reps6 4 aliases6_4 = true := by
  decide +kernel

def aliases6_5 : List ℕ :=
  [20432105,80210543,130531024,60321054,160321054,120432105,40432105,40234501,
   120054321,100054321,80054321,20054321,80432105,140432105,110135240,40054321,
   130135420,60432105,40123450,20105432,40501234,40105432,20210543,543210]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok6_5 : rowTest [1,2,3,4,5] reps6 5 aliases6_5 = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma checked6 : Checked [0,1,2,3,4,5] reps6 := by
  intro r hr V G S L E F s hn
  simp only [reps6, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row012345 s hn
  · exact row012354 s hn
  · exact row012453 s hn
  · exact row012543 s hn
  · exact row013254 s hn
  · exact row013524 s hn
  · exact row013542 s hn
  · exact row014523 s hn
  · exact row015342 s hn
  · exact row024153 s hn

lemma classify6 {q : List ℕ} (hq : q.Perm [1,2,3,4,5]) : Impossible [0,1,2,3,4,5] (0 :: q) := by
  cases q with
  | nil => have hh := hq.length_eq; simp at hh
  | cons i q =>
    intro V G S L E F s hn
    have hi := hq.mem_iff.mp List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact row_sound checked6 ok6_1 hq s hn
    · exact row_sound checked6 ok6_2 hq s hn
    · exact row_sound checked6 ok6_3 hq s hn
    · exact row_sound checked6 ok6_4 hq s hn
    · exact row_sound checked6 ok6_5 hq s hn

def reps7 : List (List ℕ) :=
  [[0,1,2,3,4,5,6],
   [0,1,2,3,4,6,5],
   [0,1,2,3,5,6,4],
   [0,1,2,3,6,5,4],
   [0,1,2,4,3,6,5],
   [0,1,2,4,5,6,3],
   [0,1,2,4,6,3,5],
   [0,1,2,4,6,5,3],
   [0,1,2,5,6,3,4],
   [0,1,2,5,6,4,3],
   [0,1,2,6,4,5,3],
   [0,1,3,2,4,6,5],
   [0,1,3,2,5,6,4],
   [0,1,3,4,6,2,5],
   [0,1,3,5,2,6,4],
   [0,1,3,5,4,6,2],
   [0,1,3,5,6,2,4],
   [0,1,3,5,6,4,2],
   [0,1,3,6,2,5,4],
   [0,1,3,6,4,2,5],
   [0,1,3,6,4,5,2],
   [0,1,4,3,6,5,2],
   [0,1,4,6,2,5,3],
   [0,1,4,6,3,5,2],
   [0,1,5,6,3,4,2],
   [0,2,4,1,6,3,5],
   [0,2,4,6,1,3,5],
   [0,2,5,1,3,6,4]]

def aliases7_1 : List ℕ :=
  [6543210,22106543,41065432,100654321,40123456,21065432,42345601,61065432,
   152465301,240123456,40654321,130536421,160654321,180654321,353102465,106543210,
   271052643,333104265,162106543,180123456,20654321,80654321,120654321,140654321,
   306543210,43456012,104321065,142345601,200654321,403210654,60654321,150356421,
   182345601,64321065,153012465,154653012,395246310,366012345,422106543,244560123,
   46543210,246543210,286543210,326543210,346543210,135364210,275264310,373625401,
   442345601,474635201,166543210,334265310,164321065,424321065,486543210,186543210,
   363210654,425601234,484321065,84321065,26543210,226543210,253256401,266543210,
   252310465,86543210,242345601,185601234,362345601,426543210,126543210,282345601,
   324321065,372631045,466543210,146543210,374526310,446543210,420123456,255640132,
   44560123,254652310,262106543,386543210,406543210,103210654,44321065,254013256,
   402345601,203210654,143456012,302345601,344321065,144321065,303210654,206543210,
   406012345,472536410,482106543,224321065,66543210,182106543,366543210,370136254,
   140123456,153564210,244321065,422345601,462345601,306012345,183456012,352465310,
   184321065,251046523,221065432,63210654,154210356,241065432,82106543,24321065]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok7_1 : rowTest [1,2,3,4,5,6] reps7 1 aliases7_1 = true := by
  decide +kernel

def aliases7_2 : List ℕ :=
  [23210654,42106543,101065432,46012345,24321065,81065432,121065432,141065432,
   300654321,221065432,240654321,280654321,320654321,340654321,306012345,152103564,
   391052463,286012345,122106543,140123456,220654321,251325640,260654321,255231046,
   224321065,250465231,263210654,380654321,400654321,303210654,183210654,360654321,
   374013625,146012345,203210654,352013564,516350241,446012345,472014635,406543210,
   300123456,404560123,384321065,264321065,255640132,463456012,546543210,505432106,
   540654321,466543210,423456012,443210654,321065432,440123456,426543210,243210654,
   283210654,375401362,460123456,252310465,223210654,304560123,145601234,124321065,
   84321065,481065432,470146352,341065432,476410253,486543210,475364102,506543210,
   526543210,504321065,474635201,400123456,381065432,502106543,471025364,346543210,
   302106543,342106543,322106543,284560123,244560123,143210654,123210654,282106543,
   396310524,153012465,343210654,475201463,501065432,383210654,403210654,303456012,
   466012345,543210654,462106543,306543210,202106543,142106543,373104526,364560123,
   180123456,403456012,474102536,442106543,510241635,353564201,250132564,463210654,
   371045263,280123456,240123456,43210654,135012463,270134625,130124635,40123456]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok7_2 : rowTest [1,2,3,4,5,6] reps7 2 aliases7_2 = true := by
  decide +kernel

def aliases7_3 : List ℕ :=
  [41234560,62106543,151246530,246012345,82106543,131053642,161065432,181065432,
   355310246,241065432,273105264,335310426,163210654,186012345,154210356,132105364,
   274310526,134210536,43210654,63210654,241234560,184560123,361234560,420654321,
   482106543,281234560,325432106,375263104,460654321,472536410,370452631,440654321,
   426012345,252564013,406012345,462106543,543210654,466012345,303456012,206543210,
   351024653,155642103,394250136,361065432,420123456,515361420,443456012,283456012,
   511635024,446543210,441065432,544321065,261065432,360123456,374526310,471025364,
   502106543,381065432,400123456,146543210,305432106,205432106,401065432,473520146,
   484321065,461065432,421065432,256523104,465601234,425601234,542106543,445601234,
   323210654,376254013,363210654,460123456,375401362,283210654,243210654,186543210,
   402106543,144560123,372540136,444560123,422106543,382106543,265432106,362106543,
   514163502,366012345,500654321,541065432,445432106,285432106,393642501,472014635,
   446012345,511420536,354653102,154653012,150124653,102106543,275013462,330135624,
   162106543,395013642,363456012,334013562,532461350,333562401,281065432,515024163,
   365432106,335624013,273462501,122106543,286012345,390136425,152103564,106543210]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok7_3 : rowTest [1,2,3,4,5,6] reps7 3 aliases7_3 = true := by
  decide +kernel

def aliases7_4 : List ℕ :=
  [105432106,141234560,201065432,404321065,251046523,151035642,181234560,65432106,
   155301246,184321065,390524631,365601234,423210654,243456012,354201356,280123456,
   371045263,463210654,250132564,183456012,270526431,371362540,441234560,471463520,
   462345601,330426531,165432106,425432106,480654321,422345601,364321065,424560123,
   485432106,85432106,244321065,510536142,442106543,474102536,403456012,153564210,
   331042653,365432106,512053614,281065432,370136254,535316420,332653104,363456012,
   393105246,366543210,336531042,276431052,102106543,150124653,182106543,364560123,
   373104526,142106543,202106543,66543210,156530124,405432106,301065432,464321065,
   424321065,350135642,245601234,45601234,133501246,164321065,513502416,285601234,
   376310452,272501346,332401356,440123456,321065432,443210654,423456012,166543210,
   392463105,385432106,503210654,545432106,442345601,284321065,125432106,476352014,
   464560123,373625401,444321065,473641025,465432106,136350124,276250134,540654321,
   505432106,546543210,463456012,134635012,360123456,261065432,544321065,441065432,
   326543210,516142053,283456012,443456012,512416350,286543210,361065432,394631052,
   155642103,355642013,246543210,264321065,384321065,404560123,300123456,46543210]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok7_4 : rowTest [1,2,3,4,5,6] reps7 4 aliases7_4 = true := by
  decide +kernel

def aliases7_5 : List ℕ :=
  [45432106,256401325,401234560,204321065,144321065,301234560,345432106,145432106,
   304321065,344321065,405601234,470253641,483210654,225432106,302345601,383210654,
   501065432,475201463,343210654,143456012,245432106,421234560,461234560,305601234,
   402345601,350246531,185432106,253104652,222106543,254013256,156421035,242106543,
   83210654,25432106,44321065,392501364,282106543,123210654,143210654,103210654,
   285432106,445432106,541065432,500654321,386543210,513614205,362106543,265432106,
   382106543,262106543,444560123,372540136,144560123,402106543,254652310,284560123,
   322106543,342106543,302106543,44560123,133642105,465432106,473641025,444321065,
   372631045,464560123,476352014,125432106,284321065,324321065,545432106,503210654,
   385432106,396425013,282345601,504321065,526543210,506543210,475364102,126543210,
   272643105,376310452,285601234,514205361,362345601,136421053,45601234,245601234,
   356531024,185601234,464321065,301065432,405432106,156530124,242345601,476410253,
   341065432,470146352,481065432,86543210,376254013,323210654,445601234,542106543,
   266543210,465601234,256523104,421065432,461065432,253256401,473520146,401065432,
   205432106,305432106,226543210,124321065,145601234,304560123,223210654,26543210]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok7_5 : rowTest [1,2,3,4,5,6] reps7 5 aliases7_5 = true := by
  decide +kernel

def aliases7_6 : List ℕ :=
  [25432106,83210654,242106543,156421035,64321065,222106543,253104652,185432106,
   356420135,182345601,305601234,461234560,421234560,245432106,150356421,146012345,
   374013625,360654321,183210654,60654321,225432106,483210654,470253641,405601234,
   200654321,304321065,145432106,345432106,301234560,142345601,204321065,401234560,
   256401325,45432106,104321065,400654321,380654321,263210654,250465231,43456012,
   252564013,426012345,440654321,370452631,140654321,460654321,375263104,325432106,
   281234560,120654321,420654321,361234560,184560123,241234560,80654321,255231046,
   260654321,251325640,220654321,20654321,85432106,485432106,424560123,364321065,
   180654321,480654321,425432106,165432106,336240135,160654321,471463520,441234560,
   371362540,274625013,132463501,340654321,320654321,280654321,240654321,40654321,
   243456012,423210654,365601234,391364250,152465301,155301246,65432106,181234560,
   151035642,61065432,404321065,201065432,141234560,105432106,42345601,300654321,
   141065432,121065432,81065432,21065432,186012345,163210654,331356240,271346250,
   100654321,351356420,181065432,161065432,131246350,41065432,246012345,151246530,
   62106543,41234560,22106543,46012345,101065432,42106543,23210654,6543210]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma ok7_6 : rowTest [1,2,3,4,5,6] reps7 6 aliases7_6 = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma checked7 : Checked [0,1,2,3,4,5,6] reps7 := by
  intro r hr V G S L E F s hn
  simp only [reps7, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0123456 s hn
  · exact row0123465 s hn
  · exact row0123564 s hn
  · exact row0123654 s hn
  · exact row0124365 s hn
  · exact row0124563 s hn
  · exact row0124635 s hn
  · exact row0124653 s hn
  · exact row0125634 s hn
  · exact row0125643 s hn
  · exact row0126453 s hn
  · exact row0132465 s hn
  · exact row0132564 s hn
  · exact row0134625 s hn
  · exact row0135264 s hn
  · exact row0135462 s hn
  · exact row0135624 s hn
  · exact row0135642 s hn
  · exact row0136254 s hn
  · exact row0136425 s hn
  · exact row0136452 s hn
  · exact row0143652 s hn
  · exact row0146253 s hn
  · exact row0146352 s hn
  · exact row0156342 s hn
  · exact row0241635 s hn
  · exact row0246135 s hn
  · exact row0251364 s hn

lemma classify7 {q : List ℕ} (hq : q.Perm [1,2,3,4,5,6]) : Impossible [0,1,2,3,4,5,6] (0 :: q) := by
  cases q with
  | nil => have hh := hq.length_eq; simp at hh
  | cons i q =>
    intro V G S L E F s hn
    have hi := hq.mem_iff.mp List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_sound checked7 ok7_1 hq s hn
    · exact row_sound checked7 ok7_2 hq s hn
    · exact row_sound checked7 ok7_3 hq s hn
    · exact row_sound checked7 ok7_4 hq s hn
    · exact row_sound checked7 ok7_5 hq s hn
    · exact row_sound checked7 ok7_6 hq s hn

end SevenIntersections

namespace SevenIntersections

-- The small-intersection obstruction handles at most five common
-- vertices. The exhaustive order check supplies the last two sizes.
lemma Scene.impossible {V : Type} {G : SimpleGraph V} {S : Finset V}
    {L : ℕ} {E F : List (Arc V)} (s : Scene G S L E F) (h : S.card ≤ 7) : False := by
  have hl := s.cross.1
  obtain ⟨n, q, hn, hp, hs⟩ := s.number
  have hc : n = 5 ∨ n = 6 := by omega
  rcases hc with rfl | rfl
  · exact classify6 hp s hs
  · exact classify7 hp s hs

lemma intersection_bound {N k : ℕ} {H : SimpleGraph (Fin N)} {a b : Fin N}
    {p : H.Walk a a} {q : H.Walk b b} (hconn : IsKConnected H k)
    (hp : IsLongestCycle H p) (hq : IsLongestCycle H q)
    (heq : p.length = q.length) (hbig : k ≤ p.length)
    (hlo : 2 ≤ k) (hhi : k ≤ 8) :
    k ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
  let T := p.support.toFinset ∩ q.support.toFinset
  have htwo : 2 ≤ T.card := case_k_eq_two (isKConnected_mono hlo hconn) hp hq
  by_contra! hlt
  change T.card < k at hlt
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨C, hC, hCm⟩ := compress hp.1 hne (Finset.inter_subset_left)
  obtain ⟨D, hD, hDm⟩ := compress hq.1 hne (Finset.inter_subset_right)
  rw [← heq] at hD
  have ha : Apart C D := by
    intro e he f hf z hz hz'
    have hzC := (hCm z).mp (List.mem_flatMap.mpr ⟨_, he, List.mem_cons_of_mem _ hz⟩)
    have hzD := (hDm z).mp (List.mem_flatMap.mpr ⟨_, hf, List.mem_cons_of_mem _ hz'⟩)
    exact (hC.sound _ he).2.2.1 _ hz (Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr hzC, List.mem_toFinset.mpr hzD⟩)
  have ht := ceiling_of_longest hp
  have s : Scene H T p.length C D := by
    refine ⟨hC, hD, ht, ha, htwo, hlt.trans_le hbig, ?_⟩
    intro x hx y hy
    obtain ⟨_, u, hu, v, hv, r, _, _, hr⟩ := exists_walk_avoiding_finset hconn hlt
      (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)
      (Finset.disjoint_singleton_left.mpr hx) (Finset.disjoint_singleton_left.mpr hy)
    rw [Finset.mem_singleton] at hu hv
    subst u v
    exact ⟨r, hr⟩
  exact s.impossible (by omega)

end SevenIntersections

theorem OMA.solution : OMA.R_smith_longest_cycles_conjecture_R1_H1_R1.H2 := by
  classical
  intro n k hk hhi G hconn hdeg u v c d hc hd _ heq _
  exact SevenIntersections.intersection_bound hconn hc hd heq
    (SevenIntersections.circumference hc (by omega) hdeg) (by omega) hhi
