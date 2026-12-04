import OMAStatements.S_mo_501609

-- Problem: MathOverflow 501609 (Equivalence of type 2 and type 1 havens in finite graphs).
-- Upstream: statements/mo-501609.lean
-- Credit: @bdolan02 (Antigravity / Gemini)
-- Proof via Seymour-Thomas / Bellenbaum-Diestel treewidth-bramble duality and
-- Goring's inductive proof of vertex Menger's theorem:
--   (1) A bramble of order >= k induces a type 1 haven of order k.
--   (2) If G has no bramble of order >= k (k >= 1), G has a tree-decomposition
--       with all bags of size < k (Bellenbaum-Diestel, using vertex Menger).
--   (3) A tree-decomposition with all bags of size < k rules out any type 2 haven
--       of order k via an acyclic edge orientation and sink argument.

namespace OMA.P_mo_501609

open OMA.S_mo_501609 SimpleGraph Finset

section BasicLists

variable {V : Type*}

private def IsGWalk (G : SimpleGraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.IsChain G.Adj

private def IsGPath (G : SimpleGraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj

private lemma isGWalk_singleton (G : SimpleGraph V) (v : V) : IsGWalk G [v] :=
  ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩

private lemma isGPath_singleton (G : SimpleGraph V) (v : V) : IsGPath G [v] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩

private lemma isChain_append_iff {R : V → V → Prop} :
    ∀ {l₁ l₂ : List V}, (l₁ ++ l₂).IsChain R ↔
      l₁.IsChain R ∧ l₂.IsChain R ∧ ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, R a b := by
  intro l₁ l₂
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons y ys =>
        simp only [List.singleton_append, List.isChain_cons_cons, List.isChain_singleton,
          true_and, List.getLast?_singleton, List.head?_cons, Option.mem_def, Option.some.injEq]
        exact ⟨fun ⟨hxy, hys⟩ => ⟨hys, fun a ha b hb => ha ▸ hb ▸ hxy⟩,
               fun ⟨hys, h⟩ => ⟨h x rfl y rfl, hys⟩⟩
    | cons y ys =>
      simp only [List.cons_append, List.isChain_cons_cons]
      rw [show y :: (ys ++ l₂) = (y :: ys) ++ l₂ from rfl, ih]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, fun a ha b hb =>
          h4 a (by simpa [List.getLast?_cons_cons] using ha) b hb⟩,
        fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, fun a ha b hb =>
          h4 a (by simpa [List.getLast?_cons_cons] using ha) b hb⟩⟩

private lemma isChain_reverse_symm {R : V → V → Prop} (hsym : ∀ a b, R a b → R b a) :
    ∀ {l : List V}, l.IsChain R → l.reverse.IsChain R := by
  intro l h
  induction l with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have h1 := List.isChain_cons_cons.mp h
      rw [List.reverse_cons, isChain_append_iff]
      refine ⟨ih h1.2, List.isChain_singleton a, ?_⟩
      intro u hu v hv
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hv
      subst hv
      rw [List.getLast?_reverse] at hu
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
      subst hu
      exact hsym a b h1.1

private lemma isGWalk_reverse {G : SimpleGraph V} {p : List V} (h : IsGWalk G p) :
    IsGWalk G p.reverse :=
  ⟨by simp [h.1], isChain_reverse_symm (fun _ _ hadj => hadj.symm) h.2⟩

private lemma isGPath_reverse {G : SimpleGraph V} {p : List V} (h : IsGPath G p) :
    IsGPath G p.reverse :=
  ⟨by simp [h.1], List.nodup_reverse.mpr h.2.1,
    isChain_reverse_symm (fun _ _ hadj => hadj.symm) h.2.2⟩

private lemma isChain_append_overlap {R : V → V → Prop} {l₁ l₂ : List V} {x : V}
    (h₁ : (l₁ ++ [x]).IsChain R) (h₂ : (x :: l₂).IsChain R) :
    (l₁ ++ x :: l₂).IsChain R := by
  rw [show l₁ ++ x :: l₂ = (l₁ ++ [x]) ++ l₂ by simp, isChain_append_iff]
  refine ⟨h₁, ?_, ?_⟩
  · exact h₂.tail
  · intro a ha b hb
    have hlast : (l₁ ++ [x]).getLast? = some x := by
      rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil x [])]; rfl
    rw [hlast, Option.mem_def, Option.some.injEq] at ha
    subst ha
    cases l₂ with
    | nil => simp at hb
    | cons y ys =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      exact (List.isChain_cons_cons.mp h₂).1

private lemma isGWalk_append_of_last_eq_head {G : SimpleGraph V} {p q : List V} {x : V}
    (hp : IsGWalk G p) (hq : IsGWalk G q) (hpl : p.getLast? = some x) (hqh : q.head? = some x) :
    IsGWalk G (p ++ q.tail) := by
  cases q with
  | nil => exact absurd rfl hq.1
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at hqh
    subst hqh
    have hne : p ++ ys ≠ [] := by simp [hp.1]
    refine ⟨hne, ?_⟩
    rw [List.tail_cons, isChain_append_iff]
    refine ⟨hp.2, hq.2.tail, ?_⟩
    intro a ha b hb
    rw [hpl, Option.mem_def, Option.some.injEq] at ha
    subst ha
    cases ys with
    | nil => simp at hb
    | cons z zs =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      exact (List.isChain_cons_cons.mp hq.2).1

private lemma isGWalk_to_isGPath {G : SimpleGraph V} {p : List V} (hp : IsGWalk G p) :
    ∃ q : List V, IsGPath G q ∧ q.head? = p.head? ∧ q.getLast? = p.getLast? ∧
      ∀ v ∈ q, v ∈ p := by
  suffices h : ∀ n, ∀ p : List V, p.length ≤ n → IsGWalk G p →
      ∃ q : List V, IsGPath G q ∧ q.head? = p.head? ∧ q.getLast? = p.getLast? ∧
        ∀ v ∈ q, v ∈ p from h p.length p le_rfl hp
  intro n
  induction n with
  | zero =>
    intro p hlen hp
    have : p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact absurd this hp.1
  | succ n ih =>
    intro p hlen hp
    by_cases hnd : p.Nodup
    · exact ⟨p, ⟨hp.1, hnd, hp.2⟩, rfl, rfl, fun _ hv => hv⟩
    · -- Find a repeated element: split p = l₁ ++ x :: l₂ ++ x :: l₃
      have hdup : ∃ l₁ l₂ l₃ x, p = l₁ ++ x :: l₂ ++ x :: l₃ := by
        clear ih hlen hp
        induction p with
        | nil => exact absurd List.nodup_nil hnd
        | cons a as iha =>
          rw [List.nodup_cons] at hnd
          by_cases ha : a ∈ as
          · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem ha
            exact ⟨[], l₂, l₃, a, by simp⟩
          · have hnd' : ¬ as.Nodup := fun h => hnd ⟨ha, h⟩
            obtain ⟨l₁, l₂, l₃, x, rfl⟩ := iha hnd'
            exact ⟨a :: l₁, l₂, l₃, x, by simp⟩
      obtain ⟨l₁, l₂, l₃, x, rfl⟩ := hdup
      let p' := l₁ ++ x :: l₃
      have hchain1 : (l₁ ++ [x]).IsChain G.Adj := by
        have := (isChain_append_iff.mp (by simpa [List.append_assoc] using hp.2 :
          ((l₁ ++ [x]) ++ (l₂ ++ x :: l₃)).IsChain G.Adj)).1
        exact this
      have hchain2 : (x :: l₃).IsChain G.Adj := by
        have := (isChain_append_iff.mp (by simpa [List.append_assoc] using hp.2 :
          ((l₁ ++ x :: l₂) ++ (x :: l₃)).IsChain G.Adj)).2.1
        exact this
      have hp'walk : IsGWalk G p' := ⟨by simp [p'], isChain_append_overlap hchain1 hchain2⟩
      have hlen' : p'.length ≤ n := by
        have : p'.length < (l₁ ++ x :: l₂ ++ x :: l₃).length := by
          simp only [p', List.length_append, List.length_cons]
          omega
        omega
      obtain ⟨q, hqpath, hqhead, hqlast, hqsub⟩ := ih p' hlen' hp'walk
      refine ⟨q, hqpath, ?_, ?_, ?_⟩
      · rw [hqhead]
        cases l₁ <;> simp [p']
      · rw [hqlast]
        change (l₁ ++ x :: l₃).getLast? = ((l₁ ++ x :: l₂) ++ x :: l₃).getLast?
        rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil x l₃),
          List.getLast?_append_of_ne_nil (l₁ ++ x :: l₂) (List.cons_ne_nil x l₃)]
      · intro v hv
        have hv' := hqsub v hv
        simp only [p', List.mem_append, List.mem_cons] at hv' ⊢
        tauto

private lemma walk_support_isGWalk {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    IsGWalk G w.support ∧ w.support.head? = some u ∧ w.support.getLast? = some v := by
  induction w with
  | nil => exact ⟨isGWalk_singleton G _, rfl, rfl⟩
  | @cons a b c hadj w ih =>
    obtain ⟨⟨hne, hch⟩, hhead, hlast⟩ := ih
    refine ⟨⟨List.cons_ne_nil _ _, ?_⟩, rfl, ?_⟩
    · simp only [SimpleGraph.Walk.support_cons]
      cases hs : w.support with
      | nil => exact absurd hs hne
      | cons d ds =>
        rw [hs] at hhead hch
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact List.isChain_cons_cons.mpr ⟨hadj, hch⟩
    · simp only [SimpleGraph.Walk.support_cons, List.getLast?_cons_of_ne_nil hne, hlast]

private lemma isGWalk_to_reachable {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsGWalk G p) (hu : p.head? = some u) (hv : p.getLast? = some v) :
    G.Reachable u v := by
  induction p generalizing u with
  | nil => exact absurd rfl hp.1
  | cons a as ih =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hv
      exact SimpleGraph.Reachable.refl _
    | cons b bs =>
      have hch := List.isChain_cons_cons.mp hp.2
      have hreach : G.Reachable b v :=
        ih ⟨List.cons_ne_nil _ _, hch.2⟩ rfl (by simpa using hv)
      exact (SimpleGraph.Adj.reachable hch.1).trans hreach

private lemma reachable_induce_iff_isGWalk {G : SimpleGraph V} {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔
      ∃ p : List V, IsGWalk G p ∧ p.head? = some u ∧ p.getLast? = some v ∧ ∀ x ∈ p, x ∈ S := by
  constructor
  · rintro ⟨w⟩
    obtain ⟨⟨hne, hch⟩, hhead, hlast⟩ := walk_support_isGWalk w
    refine ⟨w.support.map Subtype.val, ⟨fun h => hne (List.map_eq_nil_iff.mp h), ?_⟩, ?_, ?_, ?_⟩
    · exact List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hch
    · rw [List.head?_map, hhead]; rfl
    · rw [List.getLast?_map, hlast]; rfl
    · intro x hx
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp hx
      exact hy
  · rintro ⟨p, hp, hhead, hlast, hsub⟩
    induction p generalizing u with
    | nil => exact absurd rfl hp.1
    | cons a as ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases as with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact SimpleGraph.Reachable.refl _
      | cons b bs =>
        have hch := List.isChain_cons_cons.mp hp.2
        have hbS : b ∈ S := hsub b (by simp)
        have hreach : (G.induce S).Reachable ⟨b, hbS⟩ ⟨v, hv⟩ :=
          ih hbS ⟨List.cons_ne_nil _ _, hch.2⟩ rfl (by simpa using hlast)
            (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        have hadj' : (G.induce S).Adj ⟨a, hu⟩ ⟨b, hbS⟩ := hch.1
        exact hadj'.reachable.trans hreach

private lemma isGWalk_prefix_first_hit {G : SimpleGraph V} [DecidableEq V]
    {p : List V} {S : Finset V} (hp : IsGWalk G p) (hhit : ∃ v ∈ p, v ∈ S) :
    ∃ q : List V, IsGWalk G q ∧ q.head? = p.head? ∧
      (∃ x ∈ S, q.getLast? = some x) ∧ (∀ v ∈ q, v ∈ p) ∧
      (∀ v ∈ q.dropLast, v ∉ S) := by
  induction p with
  | nil => exact absurd rfl hp.1
  | cons a as ih =>
    by_cases ha : a ∈ S
    · exact ⟨[a], isGWalk_singleton G a, rfl, ⟨a, ha, rfl⟩,
        fun v hv => by simp at hv; subst hv; exact List.mem_cons_self,
        fun v hv => by simp at hv⟩
    · have hhit' : ∃ v ∈ as, v ∈ S := by
        obtain ⟨v, hv, hvS⟩ := hhit
        rcases List.mem_cons.mp hv with rfl | hvas
        · exact absurd hvS ha
        · exact ⟨v, hvas, hvS⟩
      cases as with
      | nil => obtain ⟨v, hv, _⟩ := hhit'; simp at hv
      | cons b bs =>
        have hch := List.isChain_cons_cons.mp hp.2
        obtain ⟨q, hq, hqhead, ⟨x, hxS, hqlast⟩, hqsub, hqdrop⟩ :=
          ih ⟨List.cons_ne_nil _ _, hch.2⟩ hhit'
        cases q with
        | nil => exact absurd rfl hq.1
        | cons d ds =>
          simp only [List.head?_cons, Option.some.injEq] at hqhead
          have hdb : d = b := hqhead
          subst hdb
          refine ⟨a :: d :: ds, ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨hch.1, hq.2⟩⟩,
            rfl, ⟨x, hxS, by simpa using hqlast⟩, ?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hqsub v hv')
          · intro v hv
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil d ds), List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact ha
            · exact hqdrop v hv'

private lemma isGWalk_mem_of_head {p : List V} {u : V} (h : p.head? = some u) : u ∈ p := by
  cases p with
  | nil => simp at h
  | cons a as => simp at h; subst h; exact List.mem_cons_self

private lemma isGWalk_mem_of_last {p : List V} {v : V} (h : p.getLast? = some v) : v ∈ p := by
  have := List.mem_of_getLast? h
  exact this

private lemma isGWalk_mem_dropLast_or_last {p : List V} {v x : V}
    (hlast : p.getLast? = some x) (hv : v ∈ p) : v ∈ p.dropLast ∨ v = x := by
  have hne : p ≠ [] := by intro h; rw [h] at hlast; simp at hlast
  have hrec : p = p.dropLast ++ [x] := by
    have h1 := List.dropLast_append_getLast hne
    have h2 : p.getLast hne = x := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    rw [← h2, h1]
  rw [hrec] at hv
  simpa using hv

end BasicLists

section ComponentsAndBrambles

variable {V : Type*}

private def IsConnSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S),
    (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

private def IsBramble (G : SimpleGraph V) (ℬ : Finset (Finset V)) : Prop :=
  (∀ B ∈ ℬ, IsConnSet G B) ∧ ∀ A ∈ ℬ, ∀ B ∈ ℬ, Touch G (A : Set V) (B : Set V)

private def Covers [DecidableEq V] (ℬ : Finset (Finset V)) (X : Finset V) : Prop :=
  ∀ B ∈ ℬ, (X ∩ B).Nonempty

private def BrambleOrderGe [DecidableEq V] (_G : SimpleGraph V) (ℬ : Finset (Finset V)) (k : ℕ) : Prop :=
  ∀ X : Finset V, Covers ℬ X → k ≤ X.card

private lemma isComponentOf_disjoint {G : SimpleGraph V} {X : Finset V} {C : Set V}
    (hC : IsComponentOf G X C) : ∀ v ∈ C, v ∉ X := by
  obtain ⟨c, hc, rfl⟩ := hC
  rintro v ⟨hv, _⟩
  exact hv

private lemma isComponentOf_nonempty {G : SimpleGraph V} {X : Finset V} {C : Set V}
    (hC : IsComponentOf G X C) : C.Nonempty := by
  obtain ⟨c, hc, rfl⟩ := hC
  exact ⟨c, hc, SimpleGraph.Reachable.refl _⟩

private lemma isComponentOf_closed_adj {G : SimpleGraph V} {X : Finset V} {C : Set V}
    (hC : IsComponentOf G X C) {u v : V} (hu : u ∈ C) (hadj : G.Adj u v) (hv : v ∉ X) :
    v ∈ C := by
  obtain ⟨c, hc, rfl⟩ := hC
  obtain ⟨huX, hreach⟩ := hu
  exact ⟨hv, hreach.trans (SimpleGraph.Adj.reachable (G := G.induce {x | x ∉ X}) hadj)⟩

private lemma isComponentOf_finset_isConnSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X C : Finset V}
    (hC : IsComponentOf G X (C : Set V)) : IsConnSet G C := by
  obtain ⟨c, hc, hCeq⟩ := hC
  refine ⟨?_, ?_⟩
  · have hcC : c ∈ (C : Set V) := by rw [hCeq]; exact ⟨hc, SimpleGraph.Reachable.refl _⟩
    exact ⟨c, hcC⟩
  · intro u hu v hv
    have hu' : u ∈ {v | ∃ hv : v ∉ X, (G.induce {x | x ∉ X}).Reachable ⟨c, hc⟩ ⟨v, hv⟩} :=
      hCeq ▸ hu
    have hv' : v ∈ {v | ∃ hv : v ∉ X, (G.induce {x | x ∉ X}).Reachable ⟨c, hc⟩ ⟨v, hv⟩} :=
      hCeq ▸ hv
    have hreach : (G.induce {x | x ∉ X}).Reachable ⟨u, hu'.1⟩ ⟨v, hv'.1⟩ :=
      hu'.2.symm.trans hv'.2
    obtain ⟨p, hp, hhead, hlast, hsub⟩ :=
      (reachable_induce_iff_isGWalk hu'.1 hv'.1).mp hreach
    refine (reachable_induce_iff_isGWalk hu hv).mpr ⟨p, hp, hhead, hlast, ?_⟩
    intro x hx
    have hxX : x ∈ {x | x ∉ X} := hsub x hx
    have hux : (G.induce {x | x ∉ X}).Reachable ⟨u, hu'.1⟩ ⟨x, hxX⟩ := by
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
      have hpref_ne : l₁ ++ [x] ≠ [] := by simp
      have hpref_ch : (l₁ ++ [x]).IsChain G.Adj := by
        have := (isChain_append_iff.mp (by simpa [List.append_assoc] using hp.2 :
          ((l₁ ++ [x]) ++ l₂).IsChain G.Adj)).1
        exact this
      have hpref_head : (l₁ ++ [x]).head? = some u := by
        cases l₁ with
        | nil => simpa using hhead
        | cons a as => simpa using hhead
      have hpref_last : (l₁ ++ [x]).getLast? = some x := by
        rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil x [])]; rfl
      exact (reachable_induce_iff_isGWalk hu'.1 hxX).mpr
        ⟨l₁ ++ [x], ⟨hpref_ne, hpref_ch⟩, hpref_head, hpref_last,
          fun y hy => hsub y (by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto)⟩
    have hxC : x ∈ (C : Set V) := by rw [hCeq]; exact ⟨hxX, hu'.2.trans hux⟩
    exact hxC

private lemma bramble_to_haven1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ℬ : Finset (Finset V)} {k : ℕ}
    (hB : IsBramble G ℬ) (hord : BrambleOrderGe G ℬ k) :
    ∃ β, IsHaven1 G k β := by
  classical
  have hex : ∀ X : Finset V, X.card < k → ∃ B ∈ ℬ, Disjoint X B := by
    intro X hX
    by_contra h
    push Not at h
    have hcov : Covers ℬ X := by
      intro B hBmem
      have hnd := h B hBmem
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨v, hvX, hvB⟩ := hnd
      exact ⟨v, Finset.mem_inter.mpr ⟨hvX, hvB⟩⟩
    exact absurd (hord X hcov) (not_le.mpr hX)
  let chooseB : ∀ X : Finset V, X.card < k → {B // B ∈ ℬ ∧ Disjoint X B} :=
    fun X hX => ⟨(hex X hX).choose, (hex X hX).choose_spec⟩
  let β : Finset V → Set V := fun X =>
    if hX : X.card < k then
      let B := (chooseB X hX).1
      let hconn := hB.1 B (chooseB X hX).2.1
      let c := hconn.1.choose
      let hcB : c ∈ B := hconn.1.choose_spec
      let hcX : c ∉ X := Finset.disjoint_right.mp (chooseB X hX).2.2 hcB
      {v | ∃ hv : v ∉ X, (G.induce {x | x ∉ X}).Reachable ⟨c, hcX⟩ ⟨v, hv⟩}
    else ∅
  have hsub : ∀ X (hX : X.card < k), ((chooseB X hX).1 : Set V) ⊆ β X := by
    intro X hX v hv
    simp only [β, dif_pos hX, Set.mem_ofPred_eq]
    set B := (chooseB X hX).1
    have hBmem : B ∈ ℬ := (chooseB X hX).2.1
    have hdisj : Disjoint X B := (chooseB X hX).2.2
    have hconn := hB.1 B hBmem
    set c := hconn.1.choose
    have hcB : c ∈ B := hconn.1.choose_spec
    have hvB : v ∈ B := hv
    have hvX : v ∉ X := Finset.disjoint_right.mp hdisj hvB
    have hcX : c ∉ X := Finset.disjoint_right.mp hdisj hcB
    refine ⟨hvX, ?_⟩
    have hreachB := hconn.2 c hcB v hvB
    obtain ⟨p, hp, hhead, hlast, hpB⟩ := (reachable_induce_iff_isGWalk hcB hvB).mp hreachB
    exact (reachable_induce_iff_isGWalk hcX hvX).mpr
      ⟨p, hp, hhead, hlast, fun x hx => Finset.disjoint_right.mp hdisj (hpB x hx)⟩
  refine ⟨β, ?_, ?_⟩
  · intro X hX
    simp only [β, dif_pos hX]
    set B := (chooseB X hX).1
    have hconn := hB.1 B (chooseB X hX).2.1
    set c := hconn.1.choose
    have hcX : c ∉ X := Finset.disjoint_right.mp (chooseB X hX).2.2 hconn.1.choose_spec
    exact ⟨c, hcX, rfl⟩
  · intro X Y hX hY
    obtain ⟨a, ha, b, hb, hab⟩ := hB.2 (chooseB X hX).1 (chooseB X hX).2.1
      (chooseB Y hY).1 (chooseB Y hY).2.1
    exact ⟨a, hsub X hX ha, b, hsub Y hY hb, hab⟩

end ComponentsAndBrambles

section Menger

private def IsSep {V : Type*} (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ p : List V, IsGWalk G p → (∃ a ∈ A, p.head? = some a) → (∃ b ∈ B, p.getLast? = some b) →
    ∃ v ∈ p, v ∈ S

private def DisjointPaths {V : Type*} (G : SimpleGraph V) (A B : Finset V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i, IsGPath G (P i)) ∧
    (∀ i, ∃ a ∈ A, (P i).head? = some a) ∧
    (∀ i, ∃ b ∈ B, (P i).getLast? = some b) ∧
    (∀ i j, i ≠ j → ∀ v, v ∈ P i → v ∉ P j)

private def contractGraph {V : Type} (G : SimpleGraph V) (x y : V) :
    SimpleGraph {v : V // v ≠ y} where
  Adj u v := u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = x ∧ G.Adj y v.1) ∨ (v.1 = x ∧ G.Adj u.1 y))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, h | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨rfl, h.symm⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨rfl, h.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma contract_edge_card_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    let G' := contractGraph G x y
    haveI : DecidableRel G'.Adj := Classical.decRel _
    G'.edgeFinset.card < G.edgeFinset.card := by
  classical
  intro G'
  let f : Sym2 {v : V // v ≠ y} → Sym2 V := fun e =>
    if e ∈ G'.edgeFinset then
      Sym2.lift ⟨fun u v =>
        if G.Adj u.1 v.1 then s(u.1, v.1)
        else if u.1 = x then s(y, v.1)
        else if v.1 = x then s(u.1, y)
        else s(u.1, v.1),
      by
        intro u v
        dsimp only
        by_cases huv : G.Adj u.1 v.1
        · have hvu : G.Adj v.1 u.1 := huv.symm
          simp only [huv, hvu, ↓reduceIte, Sym2.eq_swap]
        · have hvu : ¬ G.Adj v.1 u.1 := fun h => huv h.symm
          simp only [huv, hvu, ↓reduceIte]
          by_cases hux : u.1 = x <;> by_cases hvx : v.1 = x
          · simp only [hux, hvx, ↓reduceIte]
          · simp only [hux, hvx, ↓reduceIte, Sym2.eq_swap]
          · simp only [hux, hvx, ↓reduceIte, Sym2.eq_swap]
          · simp only [hux, hvx, ↓reduceIte, Sym2.eq_swap]⟩ e
    else s(x, y)
  have hmaps : ∀ e ∈ G'.edgeFinset, f e ∈ G.edgeFinset.erase s(x, y) := by
    intro e he
    rw [Finset.mem_erase]
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G'.Adj u v := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he)
      have hf : f s(u, v) = if G.Adj u.1 v.1 then s(u.1, v.1)
          else if u.1 = x then s(y, v.1) else if v.1 = x then s(u.1, y) else s(u.1, v.1) := by
        dsimp only [f]; rw [if_pos he]; rfl
      rw [hf]
      by_cases huv : G.Adj u.1 v.1
      · rw [if_pos huv]
        refine ⟨?_, SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr huv)⟩
        intro heq
        have hy : y ∈ s(u.1, v.1) := by rw [heq]; simp
        simp only [Sym2.mem_iff] at hy
        rcases hy with hyu | hyv
        · exact u.2 hyu.symm
        · exact v.2 hyv.symm
      · rw [if_neg huv]
        rcases hadj.2 with h1 | ⟨hux, hyv⟩ | ⟨hvx, huy⟩
        · exact absurd h1 huv
        · rw [if_pos hux]
          refine ⟨?_, SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hyv)⟩
          intro heq
          have hx : x ∈ s(y, v.1) := by rw [heq]; simp
          simp only [Sym2.mem_iff] at hx
          rcases hx with hxy' | hvx'
          · exact hxy.ne hxy'
          · exact hadj.1 (Subtype.ext (hux.trans hvx'))
        · have hux : u.1 ≠ x := fun h => hadj.1 (Subtype.ext (h.trans hvx.symm))
          rw [if_neg hux, if_pos hvx]
          refine ⟨?_, SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr huy)⟩
          intro heq
          have hx : x ∈ s(u.1, y) := by rw [heq]; simp
          simp only [Sym2.mem_iff] at hx
          rcases hx with hux' | hxy'
          · exact hux hux'.symm
          · exact hxy.ne hxy'
  have hinj : Set.InjOn f (G'.edgeFinset : Set (Sym2 {v : V // v ≠ y})) := by
    intro e₁ he₁ e₂ he₂ heq
    have he₁' : e₁ ∈ G'.edgeFinset := he₁
    have he₂' : e₂ ∈ G'.edgeFinset := he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h1 : G'.Adj u₁ v₁ := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he₁')
        have h2 : G'.Adj u₂ v₂ := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he₂')
        simp only [f, if_pos he₁', if_pos he₂', Sym2.lift_mk] at heq
        by_cases ha1 : G.Adj u₁.1 v₁.1 <;> by_cases ha2 : G.Adj u₂.1 v₂.1
        · rw [if_pos ha1, if_pos ha2] at heq
          rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [Subtype.ext hu, Subtype.ext hv]
          · rw [Subtype.ext hu, Subtype.ext hv, Sym2.eq_swap]
        · rw [if_pos ha1, if_neg ha2] at heq
          exfalso
          rcases h2.2 with h2' | ⟨hu2x, _⟩ | ⟨hv2x, _⟩
          · exact ha2 h2'
          · rw [if_pos hu2x] at heq
            have : y ∈ s(u₁.1, v₁.1) := by rw [heq]; simp
            simp only [Sym2.mem_iff] at this
            rcases this with h | h
            · exact u₁.2 h.symm
            · exact v₁.2 h.symm
          · have hu2ne : u₂.1 ≠ x := fun h => h2.1 (Subtype.ext (h.trans hv2x.symm))
            rw [if_neg hu2ne, if_pos hv2x] at heq
            have : y ∈ s(u₁.1, v₁.1) := by rw [heq]; simp
            simp only [Sym2.mem_iff] at this
            rcases this with h | h
            · exact u₁.2 h.symm
            · exact v₁.2 h.symm
        · rw [if_neg ha1, if_pos ha2] at heq
          exfalso
          rcases h1.2 with h1' | ⟨hu1x, _⟩ | ⟨hv1x, _⟩
          · exact ha1 h1'
          · rw [if_pos hu1x] at heq
            have : y ∈ s(u₂.1, v₂.1) := by rw [← heq]; simp
            simp only [Sym2.mem_iff] at this
            rcases this with h | h
            · exact u₂.2 h.symm
            · exact v₂.2 h.symm
          · have hu1ne : u₁.1 ≠ x := fun h => h1.1 (Subtype.ext (h.trans hv1x.symm))
            rw [if_neg hu1ne, if_pos hv1x] at heq
            have : y ∈ s(u₂.1, v₂.1) := by rw [← heq]; simp
            simp only [Sym2.mem_iff] at this
            rcases this with h | h
            · exact u₂.2 h.symm
            · exact v₂.2 h.symm
        · rw [if_neg ha1, if_neg ha2] at heq
          rcases h1.2 with h1' | ⟨hu1x, _⟩ | ⟨hv1x, _⟩
          · exact absurd h1' ha1
          · rw [if_pos hu1x] at heq
            rcases h2.2 with h2' | ⟨hu2x, _⟩ | ⟨hv2x, _⟩
            · exact absurd h2' ha2
            · rw [if_pos hu2x] at heq
              rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨h12, _⟩
              · rw [Subtype.ext (hu1x.trans hu2x.symm), Subtype.ext hv]
              · exact absurd h12.symm v₂.2
            · have hu2ne : u₂.1 ≠ x := fun h => h2.1 (Subtype.ext (h.trans hv2x.symm))
              rw [if_neg hu2ne, if_pos hv2x] at heq
              rcases Sym2.eq_iff.mp heq with ⟨h12, _⟩ | ⟨_, hv⟩
              · exact absurd h12.symm u₂.2
              · rw [Subtype.ext (hu1x.trans hv2x.symm), Subtype.ext hv, Sym2.eq_swap]
          · have hu1ne : u₁.1 ≠ x := fun h => h1.1 (Subtype.ext (h.trans hv1x.symm))
            rw [if_neg hu1ne, if_pos hv1x] at heq
            rcases h2.2 with h2' | ⟨hu2x, _⟩ | ⟨hv2x, _⟩
            · exact absurd h2' ha2
            · rw [if_pos hu2x] at heq
              rcases Sym2.eq_iff.mp heq with ⟨h12, _⟩ | ⟨hu, _⟩
              · exact absurd h12 u₁.2
              · rw [Subtype.ext hu, Subtype.ext (hv1x.trans hu2x.symm), Sym2.eq_swap]
            · have hu2ne : u₂.1 ≠ x := fun h => h2.1 (Subtype.ext (h.trans hv2x.symm))
              rw [if_neg hu2ne, if_pos hv2x] at heq
              rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨_, h12⟩
              · rw [Subtype.ext hu, Subtype.ext (hv1x.trans hv2x.symm)]
              · exact absurd h12.symm u₂.2
  have hle : G'.edgeFinset.card ≤ (G.edgeFinset.erase s(x, y)).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hlt : (G.edgeFinset.erase s(x, y)).card < G.edgeFinset.card :=
    Finset.card_erase_lt_of_mem (SimpleGraph.mem_edgeFinset.mpr hxy)
  exact lt_of_le_of_lt hle hlt

private lemma uncontract_path {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {x y : V} (hxy : G.Adj x y) (A B : Finset V)
    {p : List {v : V // v ≠ y}}
    (hp : IsGPath (contractGraph G x y) p)
    (hhead : ∃ a, (a.1 ∈ A ∨ (a.1 = x ∧ y ∈ A)) ∧ p.head? = some a)
    (hlast : ∃ b, (b.1 ∈ B ∨ (b.1 = x ∧ y ∈ B)) ∧ p.getLast? = some b) :
    ∃ q : List V, IsGPath G q ∧ (∃ a ∈ A, q.head? = some a) ∧ (∃ b ∈ B, q.getLast? = some b) ∧
      ∀ v ∈ q, v = x ∨ v = y ∨ ∃ u ∈ p, u.1 = v := by
  let x' : {v : V // v ≠ y} := ⟨x, hxy.ne⟩
  let G' := contractGraph G x y
  have hp' : IsGPath G' p := hp
  have map_avoid_x : ∀ l : List {v : V // v ≠ y}, l.IsChain G'.Adj → x' ∉ l →
      (l.map Subtype.val).IsChain G.Adj := by
    intro l hch hnx
    induction l with
    | nil => simp
    | cons a as ihl =>
      cases as with
      | nil => simp
      | cons b bs =>
        have h1 := List.isChain_cons_cons.mp hch
        have hax : a.1 ≠ x := fun h => hnx (by
          have : a = x' := Subtype.ext h
          exact this ▸ List.mem_cons_self)
        have hbx : b.1 ≠ x := fun h => hnx (by
          have : b = x' := Subtype.ext h
          exact this ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hadj : G.Adj a.1 b.1 := by
          rcases h1.1.2 with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h hax
          · exact absurd h hbx
        exact List.isChain_cons_cons.mpr ⟨hadj, ihl h1.2 (fun h => hnx (List.mem_cons_of_mem _ h))⟩
  by_cases hxmem : x' ∈ p
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hxmem
    have hnd := hp'.2.1
    have hnx1 : x' ∉ l₁ := by
      intro h
      rw [List.nodup_append] at hnd
      exact hnd.2.2 x' h x' List.mem_cons_self rfl
    have hnx2 : x' ∉ l₂ := by
      intro h
      rw [List.nodup_append, List.nodup_cons] at hnd
      exact hnd.2.1.1 h
    have hch1 : l₁.IsChain G'.Adj := (isChain_append_iff.mp hp'.2.2).1
    have hch2 : l₂.IsChain G'.Adj := (isChain_append_iff.mp hp'.2.2).2.1.tail
    have hch1G : (l₁.map Subtype.val).IsChain G.Adj := map_avoid_x l₁ hch1 hnx1
    have hch2G : (l₂.map Subtype.val).IsChain G.Adj := map_avoid_x l₂ hch2 hnx2
    -- Choose left connection vertex u_in ∈ {x, y}
    have huin : ∃ u ∈ ({x, y} : Finset V),
        (l₁ = [] → u ∈ A) ∧ (∀ a, l₁.getLast? = some a → G.Adj a.1 u) := by
      cases hl1 : l₁ with
      | nil =>
        obtain ⟨a, ha, hha⟩ := hhead
        rw [hl1] at hha
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hha
        subst hha
        rcases ha with haA | ⟨_, hyA⟩
        · exact ⟨x, by simp, fun _ => haA, fun _ h => by simp at h⟩
        · exact ⟨y, by simp, fun _ => hyA, fun _ h => by simp at h⟩
      | cons d ds =>
        have hne1 : d :: ds ≠ [] := List.cons_ne_nil _ _
        let a := (d :: ds).getLast hne1
        have ha_last : (d :: ds).getLast? = some a := List.getLast?_eq_some_getLast hne1
        have hax' : G'.Adj a x' := by
          have hch_app : ((d :: ds) ++ x' :: l₂).IsChain G'.Adj := hl1 ▸ hp'.2.2
          exact (isChain_append_iff.mp hch_app).2.2 a (by rw [ha_last]; rfl) x' rfl
        have ha_ne_x : a.1 ≠ x := fun h => hnx1 (by
          rw [hl1]
          have : a = x' := Subtype.ext h
          exact this ▸ List.getLast_mem hne1)
        rcases hax'.2 with h1 | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨x, by simp, fun h => absurd h hne1, fun a' ha' => by
            rw [ha_last] at ha'; cases ha'; exact h1⟩
        · exact absurd h1 ha_ne_x
        · exact ⟨y, by simp, fun h => absurd h hne1, fun a' ha' => by
            rw [ha_last] at ha'; cases ha'; exact h2⟩
    -- Choose right connection vertex u_out ∈ {x, y}
    have huout : ∃ u ∈ ({x, y} : Finset V),
        (l₂ = [] → u ∈ B) ∧ (∀ b, l₂.head? = some b → G.Adj u b.1) := by
      cases hl2 : l₂ with
      | nil =>
        obtain ⟨b, hb, hlb⟩ := hlast
        rw [hl2, List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil x' []),
          List.getLast?_singleton, Option.some.injEq] at hlb
        subst hlb
        rcases hb with hbB | ⟨_, hyB⟩
        · exact ⟨x, by simp, fun _ => hbB, fun _ h => by simp at h⟩
        · exact ⟨y, by simp, fun _ => hyB, fun _ h => by simp at h⟩
      | cons b bs =>
        have hx'b : G'.Adj x' b := by
          have h2' := (isChain_append_iff.mp hp'.2.2).2.1
          rw [hl2] at h2'
          exact (List.isChain_cons_cons.mp h2').1
        have hb_ne_x : b.1 ≠ x := fun h => hnx2 (by
          rw [hl2]
          have : b = x' := Subtype.ext h
          exact this ▸ List.mem_cons_self)
        rcases hx'b.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
        · exact ⟨x, by simp, fun h => absurd h (List.cons_ne_nil _ _), fun b' hb' => by
            simp at hb'; subst hb'; exact h1⟩
        · exact ⟨y, by simp, fun h => absurd h (List.cons_ne_nil _ _), fun b' hb' => by
            simp at hb'; subst hb'; exact h2⟩
        · exact absurd h3 hb_ne_x
    obtain ⟨u₁, hu1xy, hu1A, hu1adj⟩ := huin
    obtain ⟨u₂, hu2xy, hu2B, hu2adj⟩ := huout
    let mid : List V := if u₁ = u₂ then [u₁] else [u₁, u₂]
    let w : List V := l₁.map Subtype.val ++ mid ++ l₂.map Subtype.val
    have hmid_ne : mid ≠ [] := by by_cases h : u₁ = u₂ <;> simp [mid, h]
    have hmid_head : mid.head? = some u₁ := by by_cases h : u₁ = u₂ <;> simp [mid, h]
    have hmid_last : mid.getLast? = some u₂ := by by_cases h : u₁ = u₂ <;> simp [mid, h]
    have hmid_ch : mid.IsChain G.Adj := by
      by_cases h : u₁ = u₂
      · simp [mid, h]
      · simp only [mid, if_neg h, List.isChain_cons_cons, List.isChain_singleton, and_true]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1xy hu2xy
        rcases hu1xy with rfl | rfl <;> rcases hu2xy with rfl | rfl
        · exact absurd rfl h
        · exact hxy
        · exact hxy.symm
        · exact absurd rfl h
    have hw_walk : IsGWalk G w := by
      refine ⟨by simp [w, hmid_ne], ?_⟩
      rw [show w = (l₁.map Subtype.val ++ mid) ++ l₂.map Subtype.val from rfl, isChain_append_iff]
      refine ⟨?_, hch2G, ?_⟩
      · rw [isChain_append_iff]
        refine ⟨hch1G, hmid_ch, ?_⟩
        intro a ha b hb
        rw [hmid_head] at hb
        have hbu : b = u₁ := by simpa using hb.symm
        subst hbu
        rw [List.getLast?_map] at ha
        cases hl1 : l₁.getLast? with
        | none => rw [hl1] at ha; simp at ha
        | some a' =>
          rw [hl1] at ha
          have hae : a = a'.1 := by simpa using ha.symm
          subst hae
          exact hu1adj a' hl1
      · intro a ha b hb
        rw [List.getLast?_append_of_ne_nil (l₁.map Subtype.val) hmid_ne, hmid_last] at ha
        have hau : a = u₂ := by simpa using ha.symm
        subst hau
        rw [List.head?_map] at hb
        cases hl2 : l₂.head? with
        | none => rw [hl2] at hb; simp at hb
        | some b' =>
          rw [hl2] at hb
          have hbe : b = b'.1 := by simpa using hb.symm
          subst hbe
          exact hu2adj b' hl2
    have hw_head : ∃ a ∈ A, w.head? = some a := by
      cases hl1 : l₁ with
      | nil =>
        refine ⟨u₁, hu1A hl1, ?_⟩
        simp only [w, hl1, List.map_nil, List.nil_append]
        rw [List.head?_append_of_ne_nil mid hmid_ne, hmid_head]
      | cons d ds =>
        obtain ⟨a, ha, hha⟩ := hhead
        rw [hl1] at hha
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hha
        subst hha
        have hdx : d.1 ≠ x := fun h => hnx1 (by
          rw [hl1]
          have : d = x' := Subtype.ext h
          exact this ▸ List.mem_cons_self)
        have hdA : d.1 ∈ A := by
          rcases ha with h | ⟨h, _⟩
          · exact h
          · exact absurd h hdx
        exact ⟨d.1, hdA, by simp [w, hl1]⟩
    have hw_last : ∃ b ∈ B, w.getLast? = some b := by
      cases hl2 : l₂ with
      | nil =>
        refine ⟨u₂, hu2B hl2, ?_⟩
        simp only [w, hl2, List.map_nil, List.append_nil]
        rw [List.getLast?_append_of_ne_nil (l₁.map Subtype.val) hmid_ne, hmid_last]
      | cons b bs =>
        obtain ⟨b', hb', hlb'⟩ := hlast
        rw [hl2] at hlb'
        have hne2 : b :: bs ≠ [] := List.cons_ne_nil _ _
        have hlast_eq : (l₁ ++ x' :: b :: bs).getLast? = (b :: bs).getLast? := by
          rw [show l₁ ++ x' :: b :: bs = (l₁ ++ [x']) ++ (b :: bs) by simp,
            List.getLast?_append_of_ne_nil (l₁ ++ [x']) hne2]
        rw [hlast_eq] at hlb'
        have hb'mem : b' ∈ b :: bs := isGWalk_mem_of_last hlb'
        have hbx : b'.1 ≠ x := fun h => hnx2 (by
          rw [hl2]
          have : b' = x' := Subtype.ext h
          exact this ▸ hb'mem)
        have hb'B : b'.1 ∈ B := by
          rcases hb' with h | ⟨h, _⟩
          · exact h
          · exact absurd h hbx
        refine ⟨b'.1, hb'B, ?_⟩
        simp only [w, hl2]
        rw [List.getLast?_append_of_ne_nil (l₁.map Subtype.val ++ mid)
          (fun h => hne2 (List.map_eq_nil_iff.mp h)), List.getLast?_map, hlb']
        rfl
    obtain ⟨q, hqpath, hqhead, hqlast, hqsub⟩ := isGWalk_to_isGPath hw_walk
    refine ⟨q, hqpath, ?_, ?_, ?_⟩
    · obtain ⟨a, haA, hha⟩ := hw_head; exact ⟨a, haA, hqhead.trans hha⟩
    · obtain ⟨b, hbB, hlb⟩ := hw_last; exact ⟨b, hbB, hqlast.trans hlb⟩
    · intro v hv
      have hvw := hqsub v hv
      simp only [w, List.mem_append, List.mem_map] at hvw
      rcases hvw with (⟨u, hu, rfl⟩ | hvmid) | ⟨u, hu, rfl⟩
      · exact Or.inr (Or.inr ⟨u, List.mem_append_left _ hu, rfl⟩)
      · have hxy' : v = x ∨ v = y := by
          by_cases h : u₁ = u₂
          · simp only [mid, if_pos h, List.mem_singleton] at hvmid
            subst hvmid
            simpa using hu1xy
          · simp only [mid, if_neg h, List.mem_cons, List.not_mem_nil, or_false] at hvmid
            rcases hvmid with rfl | rfl
            · simpa using hu1xy
            · simpa using hu2xy
        rcases hxy' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨u, List.mem_append_right _ (List.mem_cons_of_mem _ hu), rfl⟩)
  · -- x' ∉ p: direct lift via Subtype.val
    refine ⟨p.map Subtype.val, ⟨fun h => hp'.1 (List.map_eq_nil_iff.mp h),
      hp'.2.1.map Subtype.val_injective, map_avoid_x p hp'.2.2 hxmem⟩, ?_, ?_, ?_⟩
    · obtain ⟨a, ha, hha⟩ := hhead
      have hamem : a ∈ p := isGWalk_mem_of_head hha
      have hax : a.1 ≠ x := fun h => hxmem (by have : a = x' := Subtype.ext h; exact this ▸ hamem)
      have haA : a.1 ∈ A := by rcases ha with h | ⟨h, _⟩; exact h; exact absurd h hax
      exact ⟨a.1, haA, by rw [List.head?_map, hha]; rfl⟩
    · obtain ⟨b, hb, hlb⟩ := hlast
      have hbmem : b ∈ p := isGWalk_mem_of_last hlb
      have hbx : b.1 ≠ x := fun h => hxmem (by have : b = x' := Subtype.ext h; exact this ▸ hbmem)
      have hbB : b.1 ∈ B := by rcases hb with h | ⟨h, _⟩; exact h; exact absurd h hbx
      exact ⟨b.1, hbB, by rw [List.getLast?_map, hlb]; rfl⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact Or.inr (Or.inr ⟨u, hu, rfl⟩)

private lemma project_walk_contract {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {x y : V} (hxy : G.Adj x y) :
    let V' := {v : V // v ≠ y}
    let G' := contractGraph G x y
    let π : V → V' := fun v => if hv : v = y then ⟨x, hxy.ne⟩ else ⟨v, hv⟩
    ∀ p : List V, IsGWalk G p →
      ∃ q : List V', IsGWalk G' q ∧
        (∀ a, p.head? = some a → q.head? = some (π a)) ∧
        (∀ b, p.getLast? = some b → q.getLast? = some (π b)) ∧
        (∀ u ∈ q, ∃ v ∈ p, π v = u) := by
  intro V' G' π p hp
  induction p with
  | nil => exact absurd rfl hp.1
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨[π a], isGWalk_singleton G' (π a), ?_, ?_, ?_⟩
      · intro a' ha'; simp at ha'; subst ha'; rfl
      · intro b' hb'; simp at hb'; subst hb'; rfl
      · intro u hu; simp at hu; exact ⟨a, List.mem_cons_self, hu.symm⟩
    | cons b bs =>
      have hch := List.isChain_cons_cons.mp hp.2
      obtain ⟨q, hq, hqhead, hqlast, hqsub⟩ := ih ⟨List.cons_ne_nil _ _, hch.2⟩
      have hqb : q.head? = some (π b) := hqhead b rfl
      by_cases hab : π a = π b
      · refine ⟨q, hq, ?_, ?_, ?_⟩
        · intro a' ha'; simp at ha'; subst ha'; rw [hab]; exact hqb
        · intro b' hb'; exact hqlast b' (by simpa using hb')
        · intro u hu
          obtain ⟨v, hv, hvu⟩ := hqsub u hu
          exact ⟨v, List.mem_cons_of_mem _ hv, hvu⟩
      · have hadj' : G'.Adj (π a) (π b) := by
          refine ⟨hab, ?_⟩
          by_cases hay : a = y
          · by_cases hby : b = y
            · exact absurd (by simp [π, hay, hby]) hab
            · subst hay
              exact Or.inr (Or.inl ⟨by simp [π], by simpa [π, hby] using hch.1⟩)
          · by_cases hby : b = y
            · subst hby
              exact Or.inr (Or.inr ⟨by simp [π], by simpa [π, hay] using hch.1⟩)
            · exact Or.inl (by simpa [π, hay, hby] using hch.1)
        cases q with
        | nil => exact absurd rfl hq.1
        | cons d ds =>
          simp only [List.head?_cons, Option.some.injEq] at hqb
          subst hqb
          refine ⟨π a :: π b :: ds,
            ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨hadj', hq.2⟩⟩, ?_, ?_, ?_⟩
          · intro a' ha'; simp at ha'; subst ha'; rfl
          · intro b' hb'; simp only [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]
            exact hqlast b' (by simpa using hb')
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact ⟨a, List.mem_cons_self, rfl⟩
            · obtain ⟨v, hv, hvu⟩ := hqsub u hu'
              exact ⟨v, List.mem_cons_of_mem _ hv, hvu⟩

private theorem menger_vertex :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Finset V) (k : ℕ),
      G.edgeFinset.card ≤ n →
      (∀ S : Finset V, IsSep G A B S → k ≤ S.card) →
      DisjointPaths G A B k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    intro V _ _ G _ A B k hcard hsep
    by_cases hempty : G.edgeFinset = ∅
    · -- No edges: A ∩ B separates A from B
      have hABsep : IsSep G A B (A ∩ B) := by
        intro p hp ⟨a, haA, hha⟩ ⟨b, hbB, hlb⟩
        cases p with
        | nil => exact absurd rfl hp.1
        | cons u us =>
          cases us with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq] at hha
            simp only [List.getLast?_singleton, Option.some.injEq] at hlb
            rw [← hha] at haA
            rw [← hlb] at hbB
            exact ⟨u, List.mem_cons_self, Finset.mem_inter.mpr ⟨haA, hbB⟩⟩
          | cons v vs =>
            have hadj := (List.isChain_cons_cons.mp hp.2).1
            have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
            rw [hempty] at hmem
            exact absurd hmem (Finset.notMem_empty _)
      have hkle : k ≤ (A ∩ B).card := hsep (A ∩ B) hABsep
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hkle
      let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
      refine ⟨fun i => [(e i).1], fun i => isGPath_singleton G _, ?_, ?_, ?_⟩
      · intro i
        have hmem := hTsub (e i).2
        exact ⟨(e i).1, (Finset.mem_inter.mp hmem).1, rfl⟩
      · intro i
        have hmem := hTsub (e i).2
        exact ⟨(e i).1, (Finset.mem_inter.mp hmem).2, rfl⟩
      · intro i j hij v hvi hvj
        simp only [List.mem_singleton] at hvi hvj
        exact hij (e.injective (Subtype.ext (hvi.symm.trans hvj)))
    · -- Pick an edge x ~ y
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        let V' := {v : V // v ≠ y}
        let G' := contractGraph G x y
        have hcard' : G'.edgeFinset.card < n :=
          lt_of_lt_of_le (contract_edge_card_lt G hxy) hcard
        let A' : Finset V' := Finset.univ.filter (fun u => u.1 ∈ A ∨ (u.1 = x ∧ y ∈ A))
        let B' : Finset V' := Finset.univ.filter (fun u => u.1 ∈ B ∨ (u.1 = x ∧ y ∈ B))
        by_cases hsep' : ∀ S' : Finset V', IsSep G' A' B' S' → k ≤ S'.card
        · -- Case 1: G/e still has no separator < k
          obtain ⟨P', hP'path, hP'head, hP'last, hP'disj⟩ :=
            ih G'.edgeFinset.card hcard' V' G' A' B' k le_rfl hsep'
          have hlift : ∀ i : Fin k, ∃ q : List V, IsGPath G q ∧
              (∃ a ∈ A, q.head? = some a) ∧ (∃ b ∈ B, q.getLast? = some b) ∧
              (∀ v ∈ q, (v = x ∨ v = y → ⟨x, hxy.ne⟩ ∈ P' i) ∧
                (v ≠ x → v ≠ y → ∃ u ∈ P' i, u.1 = v)) := by
            intro i
            obtain ⟨a, haA', hha⟩ := hP'head i
            obtain ⟨b, hbB', hlb⟩ := hP'last i
            have ha' : a.1 ∈ A ∨ (a.1 = x ∧ y ∈ A) := (Finset.mem_filter.mp haA').2
            have hb' : b.1 ∈ B ∨ (b.1 = x ∧ y ∈ B) := (Finset.mem_filter.mp hbB').2
            by_cases hxin : (⟨x, hxy.ne⟩ : V') ∈ P' i
            · obtain ⟨q, hqpath, hqhead, hqlast, hqsub⟩ :=
                uncontract_path G hxy A B (hP'path i) ⟨a, ha', hha⟩ ⟨b, hb', hlb⟩
              refine ⟨q, hqpath, hqhead, hqlast, fun v hv => ⟨fun _ => hxin, fun hvx hvy => ?_⟩⟩
              rcases hqsub v hv with rfl | rfl | h
              · exact absurd rfl hvx
              · exact absurd rfl hvy
              · exact h
            · refine ⟨(P' i).map Subtype.val, ?_, ?_, ?_, ?_⟩
              · refine ⟨fun h => (hP'path i).1 (List.map_eq_nil_iff.mp h),
                  (hP'path i).2.1.map Subtype.val_injective, ?_⟩
                have hch := (hP'path i).2.2
                have hmap_ch : ∀ l : List V', (⟨x, hxy.ne⟩ : V') ∉ l → l.IsChain G'.Adj →
                    (l.map Subtype.val).IsChain G.Adj := by
                  intro l hnl hcl
                  induction l with
                  | nil => simp
                  | cons u us ihu =>
                    cases us with
                    | nil => simp
                    | cons w ws =>
                      have h1 := List.isChain_cons_cons.mp hcl
                      have hux : u.1 ≠ x := fun h => hnl (by
                        have : u = ⟨x, hxy.ne⟩ := Subtype.ext h
                        exact this ▸ List.mem_cons_self)
                      have hwx : w.1 ≠ x := fun h => hnl (by
                        have : w = ⟨x, hxy.ne⟩ := Subtype.ext h
                        exact this ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      have hadj : G.Adj u.1 w.1 := by
                        rcases h1.1.2 with h | ⟨h, _⟩ | ⟨h, _⟩
                        · exact h
                        · exact absurd h hux
                        · exact absurd h hwx
                      exact List.isChain_cons_cons.mpr
                        ⟨hadj, ihu (fun h => hnl (List.mem_cons_of_mem _ h)) h1.2⟩
                exact hmap_ch (P' i) hxin hch
              · have hamem : a ∈ P' i := isGWalk_mem_of_head hha
                have hax : a.1 ≠ x := fun h => hxin (by
                  have : a = ⟨x, hxy.ne⟩ := Subtype.ext h; exact this ▸ hamem)
                have haA : a.1 ∈ A := by rcases ha' with h | ⟨h, _⟩; exact h; exact absurd h hax
                exact ⟨a.1, haA, by rw [List.head?_map, hha]; rfl⟩
              · have hbmem : b ∈ P' i := isGWalk_mem_of_last hlb
                have hbx : b.1 ≠ x := fun h => hxin (by
                  have : b = ⟨x, hxy.ne⟩ := Subtype.ext h; exact this ▸ hbmem)
                have hbB : b.1 ∈ B := by rcases hb' with h | ⟨h, _⟩; exact h; exact absurd h hbx
                exact ⟨b.1, hbB, by rw [List.getLast?_map, hlb]; rfl⟩
              · intro v hv
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
                refine ⟨fun hxy' => ?_, fun _ _ => ⟨u, hu, rfl⟩⟩
                rcases hxy' with hux | huy
                · have : u = ⟨x, hxy.ne⟩ := Subtype.ext hux
                  exact absurd (this ▸ hu) hxin
                · exact absurd huy u.2
          refine ⟨fun i => (hlift i).choose,
            fun i => (hlift i).choose_spec.1,
            fun i => (hlift i).choose_spec.2.1,
            fun i => (hlift i).choose_spec.2.2.1, ?_⟩
          intro i j hij v hvi hvj
          have hi := (hlift i).choose_spec.2.2.2 v hvi
          have hj := (hlift j).choose_spec.2.2.2 v hvj
          by_cases hxy' : v = x ∨ v = y
          · exact hP'disj i j hij ⟨x, hxy.ne⟩ (hi.1 hxy') (hj.1 hxy')
          · push Not at hxy'
            obtain ⟨u₁, hu₁, heq₁⟩ := hi.2 hxy'.1 hxy'.2
            obtain ⟨u₂, hu₂, heq₂⟩ := hj.2 hxy'.1 hxy'.2
            have : u₁ = u₂ := Subtype.ext (heq₁.trans heq₂.symm)
            subst this
            exact hP'disj i j hij u₁ hu₁ hu₂
        · -- Case 2: G/e has a separator S' of size < k
          push Not at hsep'
          obtain ⟨S', hS'sep, hS'card⟩ := hsep'
          let X : Finset V := insert y (S'.image Subtype.val)
          have hXsep : IsSep G A B X := by
            intro p hp ⟨a, haA, hha⟩ ⟨b, hbB, hlb⟩
            let π : V → V' := fun v => if hv : v = y then ⟨x, hxy.ne⟩ else ⟨v, hv⟩
            obtain ⟨q, hq, hqhead, hqlast, hqsub⟩ := project_walk_contract G hxy p hp
            have hqa : ∃ a' ∈ A', q.head? = some a' := by
              refine ⟨π a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hqhead a hha⟩
              by_cases hay : a = y
              · exact Or.inr ⟨by simp [π, hay], hay ▸ haA⟩
              · exact Or.inl (by simpa [π, hay] using haA)
            have hqb : ∃ b' ∈ B', q.getLast? = some b' := by
              refine ⟨π b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hqlast b hlb⟩
              by_cases hby : b = y
              · exact Or.inr ⟨by simp [π, hby], hby ▸ hbB⟩
              · exact Or.inl (by simpa [π, hby] using hbB)
            obtain ⟨u, huq, huS'⟩ := hS'sep q hq hqa hqb
            obtain ⟨v, hvp, hvu⟩ := hqsub u huq
            refine ⟨v, hvp, ?_⟩
            by_cases hvy : v = y
            · exact hvy ▸ Finset.mem_insert_self y _
            · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huS', ?_⟩)
              rw [← hvu]; dsimp only [π]; rw [dif_neg hvy]
          have hXge : k ≤ X.card := hsep X hXsep
          have hXle : X.card ≤ S'.card + 1 := by
            calc X.card ≤ (S'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
              _ ≤ S'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          have hXcard : X.card = k := by omega
          have hx'S' : (⟨x, hxy.ne⟩ : V') ∈ S' := by
            by_contra hnx'
            -- Then S'.image Subtype.val already separates A from B in G!
            have hSimg_sep : IsSep G A B (S'.image Subtype.val) := by
              intro p hp ⟨a, haA, hha⟩ ⟨b, hbB, hlb⟩
              let π : V → V' := fun v => if hv : v = y then ⟨x, hxy.ne⟩ else ⟨v, hv⟩
              obtain ⟨q, hq, hqhead, hqlast, hqsub⟩ := project_walk_contract G hxy p hp
              have hqa : ∃ a' ∈ A', q.head? = some a' := by
                refine ⟨π a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hqhead a hha⟩
                by_cases hay : a = y
                · exact Or.inr ⟨by simp [π, hay], hay ▸ haA⟩
                · exact Or.inl (by simpa [π, hay] using haA)
              have hqb : ∃ b' ∈ B', q.getLast? = some b' := by
                refine ⟨π b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hqlast b hlb⟩
                by_cases hby : b = y
                · exact Or.inr ⟨by simp [π, hby], hby ▸ hbB⟩
                · exact Or.inl (by simpa [π, hby] using hbB)
              obtain ⟨u, huq, huS'⟩ := hS'sep q hq hqa hqb
              obtain ⟨v, hvp, hvu⟩ := hqsub u huq
              have hvy : v ≠ y := by
                intro h
                rw [h] at hvu
                have : u = ⟨x, hxy.ne⟩ := by simpa [π] using hvu.symm
                exact hnx' (this ▸ huS')
              refine ⟨v, hvp, Finset.mem_image.mpr ⟨u, huS', ?_⟩⟩
              rw [← hvu]; dsimp only [π]; rw [dif_neg hvy]
            have hle1 : k ≤ (S'.image Subtype.val).card := hsep _ hSimg_sep
            have hle2 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
            omega
          have hxX : x ∈ X := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨x, hxy.ne⟩, hx'S', rfl⟩)
          have hyX : y ∈ X := Finset.mem_insert_self y _
          -- Delete edge s(x, y)
          let Gdel : SimpleGraph V := G.deleteEdges {s(x, y)}
          have hdel_le : Gdel ≤ G := SimpleGraph.deleteEdges_le _
          have hdel_card : Gdel.edgeFinset.card < n := by
            have hsub : Gdel.edgeFinset ⊆ G.edgeFinset.erase s(x, y) := by
              intro e' he'
              rw [SimpleGraph.mem_edgeFinset] at he'
              rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
              have hdel_e : e' ∈ G.edgeSet \ ({s(x, y)} : Set (Sym2 V)) := by
                simpa [Gdel, SimpleGraph.edgeSet_deleteEdges] using he'
              exact ⟨by simpa using hdel_e.2, hdel_e.1⟩
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_erase_lt_of_mem
              (SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hxy))
            omega
          -- Every A-X separator in Gdel separates A from B in G
          have hsepAX : ∀ T : Finset V, IsSep Gdel A X T → k ≤ T.card := by
            intro T hT
            refine hsep T ?_
            intro p hp ⟨a, haA, hha⟩ ⟨b, hbB, hlb⟩
            have hhitX : ∃ v ∈ p, v ∈ X := hXsep p hp ⟨a, haA, hha⟩ ⟨b, hbB, hlb⟩
            obtain ⟨q, hq, hqhead, ⟨x0, hx0X, hqlast⟩, hqsub, hqdrop⟩ :=
              isGWalk_prefix_first_hit hp hhitX
            have hqdel : IsGWalk Gdel q := by
              refine ⟨hq.1, ?_⟩
              -- No edge of q can be s(x, y) because any edge of q starts in q.dropLast (disjoint from X)
              have hch := hq.2
              clear hqhead hqlast hqsub hT hp hhitX
              induction q with
              | nil => simp
              | cons u us ihq =>
                cases us with
                | nil => simp
                | cons w ws =>
                  have h1 := List.isChain_cons_cons.mp hch
                  have hu_drop : u ∈ (u :: w :: ws).dropLast := by simp
                  have huX : u ∉ X := hqdrop u hu_drop
                  have hne_e : s(u, w) ≠ s(x, y) := by
                    intro heq
                    have : u ∈ s(x, y) := by rw [← heq]; simp
                    simp only [Sym2.mem_iff] at this
                    rcases this with rfl | rfl
                    · exact huX hxX
                    · exact huX hyX
                  have hadj_del : Gdel.Adj u w := by
                    simp [Gdel, h1.1, hne_e]
                  refine List.isChain_cons_cons.mpr ⟨hadj_del, ihq ⟨List.cons_ne_nil _ _, h1.2⟩ ?_ h1.2⟩
                  intro z hz
                  exact hqdrop z (by simp [hz])
            obtain ⟨v, hvq, hvT⟩ := hT q hqdel ⟨a, haA, hqhead.trans hha⟩ ⟨x0, hx0X, hqlast⟩
            exact ⟨v, hqsub v hvq, hvT⟩
          -- Symmetrically, every X-B separator in Gdel separates A from B in G
          have hsepXB : ∀ T : Finset V, IsSep Gdel X B T → k ≤ T.card := by
            intro T hT
            refine hsep T ?_
            intro p hp ⟨a, haA, hha⟩ ⟨b, hbB, hlb⟩
            -- Reverse p, take first hit in X, reverse back
            have hpr := isGWalk_reverse hp
            have hpr_head : p.reverse.head? = some b := by rw [List.head?_reverse]; exact hlb
            have hpr_last : p.reverse.getLast? = some a := by rw [List.getLast?_reverse]; exact hha
            have hhitX : ∃ v ∈ p.reverse, v ∈ X := by
              obtain ⟨v, hvp, hvX⟩ := hXsep p hp ⟨a, haA, hha⟩ ⟨b, hbB, hlb⟩
              exact ⟨v, List.mem_reverse.mpr hvp, hvX⟩
            obtain ⟨q, hq, hqhead, ⟨x0, hx0X, hqlast⟩, hqsub, hqdrop⟩ :=
              isGWalk_prefix_first_hit hpr hhitX
            have hqdel : IsGWalk Gdel q := by
              refine ⟨hq.1, ?_⟩
              have hch := hq.2
              clear hqhead hqlast hqsub hT hp hhitX hpr hpr_head hpr_last
              induction q with
              | nil => simp
              | cons u us ihq =>
                cases us with
                | nil => simp
                | cons w ws =>
                  have h1 := List.isChain_cons_cons.mp hch
                  have huX : u ∉ X := hqdrop u (by simp)
                  have hne_e : s(u, w) ≠ s(x, y) := by
                    intro heq
                    have : u ∈ s(x, y) := by rw [← heq]; simp
                    simp only [Sym2.mem_iff] at this
                    rcases this with rfl | rfl
                    · exact huX hxX
                    · exact huX hyX
                  have hadj_del : Gdel.Adj u w := by simp [Gdel, h1.1, hne_e]
                  refine List.isChain_cons_cons.mpr ⟨hadj_del, ihq ⟨List.cons_ne_nil _ _, h1.2⟩ ?_ h1.2⟩
                  intro z hz
                  exact hqdrop z (by simp [hz])
            have hqr := isGWalk_reverse hqdel
            obtain ⟨v, hvqr, hvT⟩ := hT q.reverse hqr
              ⟨x0, hx0X, by rw [List.head?_reverse]; exact hqlast⟩
              ⟨b, hbB, by rw [List.getLast?_reverse]; exact hqhead.trans hpr_head⟩
            exact ⟨v, List.mem_reverse.mp (hqsub v (List.mem_reverse.mp hvqr)), hvT⟩
          -- Apply IH twice to Gdel
          obtain ⟨P, hPpath, hPhead, hPlast, hPdisj⟩ :=
            ih Gdel.edgeFinset.card hdel_card V Gdel A X k le_rfl hsepAX
          obtain ⟨Q, hQpath, hQhead, hQlast, hQdisj⟩ :=
            ih Gdel.edgeFinset.card hdel_card V Gdel X B k le_rfl hsepXB
          -- Endpoints of P and starts of Q biject with X (since |X| = k)
          let pEnd : Fin k → V := fun i => (hPlast i).choose
          have hpEnd_mem : ∀ i, pEnd i ∈ X := fun i => (hPlast i).choose_spec.1
          have hpEnd_last : ∀ i, (P i).getLast? = some (pEnd i) := fun i => (hPlast i).choose_spec.2
          have hpEnd_inj : Function.Injective pEnd := by
            intro i j hij
            by_contra hne
            exact hPdisj i j hne (pEnd i) (isGWalk_mem_of_last (hpEnd_last i))
              (hij ▸ isGWalk_mem_of_last (hpEnd_last j))
          let qStart : Fin k → V := fun j => (hQhead j).choose
          have hqStart_mem : ∀ j, qStart j ∈ X := fun j => (hQhead j).choose_spec.1
          have hqStart_head : ∀ j, (Q j).head? = some (qStart j) := fun j => (hQhead j).choose_spec.2
          have hqStart_inj : Function.Injective qStart := by
            intro i j hij
            by_contra hne
            exact hQdisj i j hne (qStart i) (isGWalk_mem_of_head (hqStart_head i))
              (hij ▸ isGWalk_mem_of_head (hqStart_head j))
          -- qStart : Fin k → X is surjective
          have hqStart_surj : ∀ z ∈ X, ∃ j : Fin k, qStart j = z := by
            let f : Fin k → X := fun j => ⟨qStart j, hqStart_mem j⟩
            have hfinj : Function.Injective f := fun i j h => hqStart_inj (congrArg Subtype.val h)
            have hcard_eq : Fintype.card (Fin k) = Fintype.card X := by simp [hXcard]
            have hfsurj := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩ |>.2
            intro z hz
            obtain ⟨j, hj⟩ := hfsurj ⟨z, hz⟩
            exact ⟨j, congrArg Subtype.val hj⟩
          have hpEnd_surj : ∀ z ∈ X, ∃ i : Fin k, pEnd i = z := by
            let f : Fin k → X := fun i => ⟨pEnd i, hpEnd_mem i⟩
            have hfinj : Function.Injective f := fun i j h => hpEnd_inj (congrArg Subtype.val h)
            have hcard_eq : Fintype.card (Fin k) = Fintype.card X := by simp [hXcard]
            have hfsurj := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩ |>.2
            intro z hz
            obtain ⟨i, hi⟩ := hfsurj ⟨z, hz⟩
            exact ⟨i, congrArg Subtype.val hi⟩
          -- Each P i meets X ONLY at pEnd i; each Q j meets X ONLY at qStart j
          have hP_only_end : ∀ i v, v ∈ P i → v ∈ X → v = pEnd i := by
            intro i v hv hvX
            obtain ⟨i', hi'⟩ := hpEnd_surj v hvX
            have : i = i' := by
              by_contra hne
              exact hPdisj i i' hne v hv (hi' ▸ isGWalk_mem_of_last (hpEnd_last i'))
            subst this; exact hi'.symm
          have hQ_only_start : ∀ j v, v ∈ Q j → v ∈ X → v = qStart j := by
            intro j v hv hvX
            obtain ⟨j', hj'⟩ := hqStart_surj v hvX
            have : j = j' := by
              by_contra hne
              exact hQdisj j j' hne v hv (hj' ▸ isGWalk_mem_of_head (hqStart_head j'))
            subst this; exact hj'.symm
          -- (P i \ X) and (Q j \ X) are disjoint!
          have hPQ_disj_outside : ∀ i j v, v ∈ P i → v ∈ Q j → v ∈ X := by
            intro i j v hvP hvQ
            by_contra hvX
            -- Split P i at v and Q j at v to get an A-B walk in G avoiding X!
            obtain ⟨l₁, l₂, hlP⟩ := List.append_of_mem hvP
            obtain ⟨m₁, m₂, hlQ⟩ := List.append_of_mem hvQ
            let w₁ := l₁ ++ [v]
            let w₂ := v :: m₂
            have hw1G : IsGWalk G w₁ := by
              refine ⟨by simp [w₁], ?_⟩
              have hch := (hPpath i).2.2
              rw [hlP] at hch
              have := (isChain_append_iff.mp (by simpa [List.append_assoc] using hch :
                ((l₁ ++ [v]) ++ l₂).IsChain Gdel.Adj)).1
              exact this.imp (fun _ _ h => hdel_le h)
            have hw2G : IsGWalk G w₂ := by
              refine ⟨List.cons_ne_nil _ _, ?_⟩
              have hch := (hQpath j).2.2
              rw [hlQ] at hch
              have := (isChain_append_iff.mp hch).2.1
              exact this.imp (fun _ _ h => hdel_le h)
            have hwG : IsGWalk G (w₁ ++ w₂.tail) :=
              isGWalk_append_of_last_eq_head hw1G hw2G
                (by rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil v [])]; rfl) rfl
            have hw_head : ∃ a ∈ A, (w₁ ++ w₂.tail).head? = some a := by
              obtain ⟨a, haA, hha⟩ := hPhead i
              refine ⟨a, haA, ?_⟩
              rw [List.head?_append_of_ne_nil w₁ hw1G.1]
              rw [hlP] at hha
              cases l₁ <;> simpa [w₁] using hha
            have hw_last : ∃ b ∈ B, (w₁ ++ w₂.tail).getLast? = some b := by
              obtain ⟨b, hbB, hlb⟩ := hQlast j
              refine ⟨b, hbB, ?_⟩
              rw [hlQ] at hlb
              cases m₂ with
              | nil =>
                simp only [w₂, List.tail_cons, List.append_nil, w₁]
                rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil v []), List.getLast?_singleton]
                rw [List.getLast?_append_of_ne_nil m₁ (List.cons_ne_nil v []),
                  List.getLast?_singleton] at hlb
                exact hlb
              | cons c cs =>
                simp only [w₂, List.tail_cons]
                rw [List.getLast?_append_of_ne_nil w₁ (List.cons_ne_nil c cs)]
                have hlb' : ((m₁ ++ [v]) ++ (c :: cs)).getLast? = some b := by
                  simpa [List.append_assoc] using hlb
                rw [List.getLast?_append_of_ne_nil (m₁ ++ [v]) (List.cons_ne_nil c cs)] at hlb'
                exact hlb'
            obtain ⟨z, hzw, hzX⟩ := hXsep (w₁ ++ w₂.tail) hwG hw_head hw_last
            simp only [List.mem_append, w₁, w₂, List.tail_cons, List.mem_singleton] at hzw
            rcases hzw with (hzl1 | rfl) | hzm2
            · have hzP : z ∈ P i := by rw [hlP]; exact List.mem_append_left _ hzl1
              have hzeq : z = pEnd i := hP_only_end i z hzP hzX
              have hnd := (hPpath i).2.1
              rw [hlP] at hnd
              have hlast_mem : pEnd i ∈ v :: l₂ := by
                have hlast_eq : (l₁ ++ v :: l₂).getLast? = (v :: l₂).getLast? :=
                  List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil v l₂)
                have hpl := hpEnd_last i
                rw [hlP, hlast_eq] at hpl
                exact isGWalk_mem_of_last hpl
              rw [List.nodup_append] at hnd
              exact hnd.2.2 z hzl1 (pEnd i) hlast_mem hzeq
            · exact hvX hzX
            · -- z ∈ m₂, so z = qStart j, contradicting Nodup of Q j!
              have hzQ : z ∈ Q j := by
                rw [hlQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hzm2)
              have hzeq : z = qStart j := hQ_only_start j z hzQ hzX
              have hnd := (hQpath j).2.1
              rw [hlQ] at hnd
              have hhead_mem : qStart j ∈ m₁ ++ [v] := by
                have hqh := hqStart_head j
                rw [hlQ] at hqh
                cases m₁ with
                | nil => simp at hqh; subst hqh; exact List.mem_cons_self
                | cons d ds => simp at hqh; subst hqh; simp
              have hnd' : ((m₁ ++ [v]) ++ m₂).Nodup := by simpa [List.append_assoc] using hnd
              rw [List.nodup_append] at hnd'
              exact hnd'.2.2 (qStart j) hhead_mem z hzm2 hzeq.symm
          -- Match each P i with the unique Q (σ i) starting at pEnd i
          let σ : Fin k → Fin k := fun i => (hqStart_surj (pEnd i) (hpEnd_mem i)).choose
          have hσ_eq : ∀ i, qStart (σ i) = pEnd i :=
            fun i => (hqStart_surj (pEnd i) (hpEnd_mem i)).choose_spec
          have hσ_inj : Function.Injective σ := by
            intro i₁ i₂ h
            have : pEnd i₁ = pEnd i₂ := by rw [← hσ_eq i₁, ← hσ_eq i₂, h]
            exact hpEnd_inj this
          let R : Fin k → List V := fun i => P i ++ (Q (σ i)).tail
          have hR_mem : ∀ i v, v ∈ R i ↔ v ∈ P i ∨ v ∈ Q (σ i) := by
            intro i v
            constructor
            · intro hv
              rcases List.mem_append.mp hv with h | h
              · exact Or.inl h
              · exact Or.inr (List.mem_of_mem_tail h)
            · intro hv
              rcases hv with h | h
              · exact List.mem_append_left _ h
              · cases hQ : Q (σ i) with
                | nil => exact absurd hQ (hQpath (σ i)).1
                | cons q0 qs =>
                  rw [hQ] at h
                  rcases List.mem_cons.mp h with hvq0 | hqs
                  · subst hvq0
                    have hq0 : v = pEnd i := by
                      have := hqStart_head (σ i)
                      rw [hQ] at this
                      simp only [List.head?_cons, Option.some.injEq] at this
                      exact this.trans (hσ_eq i)
                    rw [hq0]
                    exact List.mem_append_left _ (isGWalk_mem_of_last (hpEnd_last i))
                  · exact List.mem_append_right _ (by rw [hQ]; exact hqs)
          refine ⟨R, ?_, ?_, ?_, ?_⟩
          · intro i
            have hPG : IsGWalk G (P i) := ⟨(hPpath i).1, (hPpath i).2.2.imp (fun _ _ h => hdel_le h)⟩
            have hQG : IsGWalk G (Q (σ i)) :=
              ⟨(hQpath (σ i)).1, (hQpath (σ i)).2.2.imp (fun _ _ h => hdel_le h)⟩
            have hwalk := isGWalk_append_of_last_eq_head hPG hQG (hpEnd_last i)
              ((hqStart_head (σ i)).trans (congrArg some (hσ_eq i)))
            refine ⟨hwalk.1, ?_, hwalk.2⟩
            rw [List.nodup_append]
            refine ⟨(hPpath i).2.1, (hQpath (σ i)).2.1.tail, ?_⟩
            intro u huP w hwQt heq
            subst heq
            have huQ : u ∈ Q (σ i) := List.mem_of_mem_tail hwQt
            have huX : u ∈ X := hPQ_disj_outside i (σ i) u huP huQ
            have hueq : u = qStart (σ i) := hQ_only_start (σ i) u huQ huX
            cases hQ : Q (σ i) with
            | nil => exact absurd hQ (hQpath (σ i)).1
            | cons q0 qs =>
              rw [hQ] at hwQt
              have hq0 : q0 = qStart (σ i) := by
                have := hqStart_head (σ i); rw [hQ] at this; simpa using this
              have hndQ := (hQpath (σ i)).2.1
              rw [hQ, List.nodup_cons] at hndQ
              exact hndQ.1 (hq0 ▸ hueq ▸ hwQt)
          · intro i
            obtain ⟨a, haA, hha⟩ := hPhead i
            exact ⟨a, haA, by
              change (P i ++ (Q (σ i)).tail).head? = some a
              rw [List.head?_append_of_ne_nil (P i) (hPpath i).1]; exact hha⟩
          · intro i
            obtain ⟨b, hbB, hlb⟩ := hQlast (σ i)
            refine ⟨b, hbB, ?_⟩
            cases hQ : Q (σ i) with
            | nil => exact absurd hQ (hQpath (σ i)).1
            | cons q0 qs =>
              cases qs with
              | nil =>
                have hq0b : q0 = b := by rw [hQ] at hlb; simpa using hlb
                have hq0p : q0 = pEnd i := by
                  have := hqStart_head (σ i); rw [hQ] at this
                  exact (by simpa using this : q0 = qStart (σ i)).trans (hσ_eq i)
                simp only [R, hQ, List.tail_cons, List.append_nil, hpEnd_last i, ← hq0p, hq0b]
              | cons q1 qs' =>
                simp only [R, hQ, List.tail_cons]
                rw [List.getLast?_append_of_ne_nil (P i) (List.cons_ne_nil q1 qs')]
                rw [hQ] at hlb
                simpa using hlb
          · intro i j hij v hvi hvj
            rw [hR_mem] at hvi hvj
            rcases hvi with hiP | hiQ <;> rcases hvj with hjP | hjQ
            · exact hPdisj i j hij v hiP hjP
            · have hvX := hPQ_disj_outside i (σ j) v hiP hjQ
              have h1 := hP_only_end i v hiP hvX
              have h2 := hQ_only_start (σ j) v hjQ hvX
              have : pEnd i = pEnd j := h1.symm.trans (h2.trans (hσ_eq j))
              exact hij (hpEnd_inj this)
            · have hvX := hPQ_disj_outside j (σ i) v hjP hiQ
              have h1 := hP_only_end j v hjP hvX
              have h2 := hQ_only_start (σ i) v hiQ hvX
              have : pEnd j = pEnd i := h1.symm.trans (h2.trans (hσ_eq i))
              exact hij (hpEnd_inj this.symm)
            · exact hQdisj (σ i) (σ j) (fun h => hij (hσ_inj h)) v hiQ hjQ

end Menger

section TreeDecompAndBramble

variable {V : Type} [Fintype V] [DecidableEq V]

private structure TreeDecompOn (G : SimpleGraph V) (S : Finset V)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  T : SimpleGraph ι
  isTree : T.IsTree
  bag : ι → Finset V
  bag_sub : ∀ t, bag t ⊆ S
  cover_vert : ∀ v ∈ S, ∃ t, v ∈ bag t
  cover_edge : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  running : ∀ v : V, ∀ {t₁ t₂ t₃ : ι} (p : T.Walk t₁ t₃),
    p.IsPath → t₂ ∈ p.support → v ∈ bag t₁ → v ∈ bag t₃ → v ∈ bag t₂

private def IsBAdmissibleOn (G : SimpleGraph V) (k : ℕ) (ℬ : Finset (Finset V))
    {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset V} (td : TreeDecompOn G S ι) : Prop :=
  (∀ t : ι, k ≤ (td.bag t).card → ¬ Covers ℬ (td.bag t)) ∧
  (∀ t : ι, k ≤ (td.bag t).card → ∀ u v : ι, td.T.Adj t u → td.T.Adj t v → u = v)

private def TreeDecompOn.castSet {G : SimpleGraph V} {S S' : Finset V}
    {ι : Type} [Fintype ι] [DecidableEq ι] (h : S = S') (td : TreeDecompOn G S ι) :
    TreeDecompOn G S' ι where
  T := td.T
  isTree := td.isTree
  bag := td.bag
  bag_sub t := h ▸ td.bag_sub t
  cover_vert v hv := td.cover_vert v (h ▸ hv)
  cover_edge u hu v hv hadj := td.cover_edge u (h ▸ hu) v (h ▸ hv) hadj
  running v {_ _ _} p hp hm h1 h3 := td.running v p hp hm h1 h3

private lemma path_support_subset_union {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
    {t₁ t₂ t₃ t₄ : ι} (p : T.Walk t₁ t₃) (hp : p.IsPath)
    (p₁ : T.Walk t₁ t₄) (p₂ : T.Walk t₄ t₃) (hmem : t₂ ∈ p.support) :
    t₂ ∈ p₁.support ∨ t₂ ∈ p₂.support := by
  classical
  let w := p₁.append p₂
  let q := w.toPath
  have hpeq : p = q.1 := (hT.existsUnique_path t₁ t₃).unique hp q.2
  rw [hpeq] at hmem
  have hmemw : t₂ ∈ w.support := SimpleGraph.Walk.support_toPath_subset_support w hmem
  have hsupp : w.support ⊆ p₁.support ++ p₂.support := by
    intro x hx
    rw [SimpleGraph.Walk.support_append] at hx
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_tail h)
  simpa using hsupp hmemw

omit [Fintype V] [DecidableEq V] in
private lemma running_walk {G : SimpleGraph V} {S : Finset V}
    {ι : Type} [Fintype ι] [DecidableEq ι] (td : TreeDecompOn G S ι)
    {q : List V} (hq : IsGWalk G q) (hqS : ∀ x ∈ q, x ∈ S)
    {t₁ t₂ t₃ : ι} (p : td.T.Walk t₁ t₃) (hp : p.IsPath) (hmem : t₂ ∈ p.support)
    {u w : V} (hu : q.head? = some u) (hw : q.getLast? = some w)
    (hu1 : u ∈ td.bag t₁) (hw3 : w ∈ td.bag t₃) :
    ∃ x ∈ q, x ∈ td.bag t₂ := by
  induction q generalizing t₁ u with
  | nil => exact absurd rfl hq.1
  | cons a as ih =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hw
      exact ⟨a, List.mem_cons_self, td.running a p hp hmem hu1 hw3⟩
    | cons b bs =>
      have hch := List.isChain_cons_cons.mp hq.2
      have haS : a ∈ S := hqS a List.mem_cons_self
      have hbS : b ∈ S := hqS b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨t_e, hat_e, hbt_e⟩ := td.cover_edge a haS b hbS hch.1
      obtain ⟨p₁, hp₁, _⟩ := td.isTree.existsUnique_path t₁ t_e
      obtain ⟨p₂, hp₂, _⟩ := td.isTree.existsUnique_path t_e t₃
      rcases path_support_subset_union td.isTree p hp p₁ p₂ hmem with h1 | h2
      · exact ⟨a, List.mem_cons_self, td.running a p₁ hp₁ h1 hu1 hat_e⟩
      · obtain ⟨x, hx, hxt2⟩ := ih ⟨List.cons_ne_nil _ _, hch.2⟩
          (fun y hy => hqS y (List.mem_cons_of_mem _ hy)) p₂ hp₂ h2 rfl (by simpa using hw) hbt_e
        exact ⟨x, List.mem_cons_of_mem _ hx, hxt2⟩

omit [Fintype V] [DecidableEq V] in
private lemma running_list_path {G : SimpleGraph V} {S : Finset V}
    {ι : Type} [Fintype ι] [DecidableEq ι] (td : TreeDecompOn G S ι)
    {q : List V} (hq : IsGWalk G q) (hqS : ∀ x ∈ q, x ∈ S)
    {t₁ t₂ t₃ : ι} (p : td.T.Walk t₁ t₃) (hp : p.IsPath) (hmem : t₂ ∈ p.support)
    (h1 : ∃ x ∈ q, x ∈ td.bag t₁) (h3 : ∃ y ∈ q, y ∈ td.bag t₃) :
    ∃ z ∈ q, z ∈ td.bag t₂ := by
  obtain ⟨x, hxq, hxt1⟩ := h1
  obtain ⟨y, hyq, hyt3⟩ := h3
  obtain ⟨l₁, l₂, hq1⟩ := List.append_of_mem hxq
  have hy_cases : y ∈ l₁ ∨ y = x ∨ y ∈ l₂ := by
    rw [hq1] at hyq
    simp only [List.mem_append, List.mem_cons] at hyq
    tauto
  rcases hy_cases with hyl1 | hyx | hyl2
  · obtain ⟨m₁, m₂, hl1⟩ := List.append_of_mem hyl1
    let sub := y :: m₂ ++ [x]
    have hq_eq : q = m₁ ++ sub ++ l₂ := by
      rw [hq1, hl1]; simp [sub, List.append_assoc]
    have hsub_ch : sub.IsChain G.Adj := by
      have hch := hq.2
      rw [hq_eq] at hch
      exact (isChain_append_iff.mp (isChain_append_iff.mp hch).1).2.1
    have hsub_walk : IsGWalk G sub.reverse := isGWalk_reverse ⟨by simp [sub], hsub_ch⟩
    have hsub_mem : ∀ z ∈ sub.reverse, z ∈ q := by
      intro z hz
      rw [List.mem_reverse] at hz
      rw [hq_eq]
      exact List.mem_append_left _ (List.mem_append_right _ hz)
    have hhead : sub.reverse.head? = some x := by
      rw [List.head?_reverse]
      change ((y :: m₂) ++ [x]).getLast? = some x
      rw [List.getLast?_append_of_ne_nil (y :: m₂) (List.cons_ne_nil x [])]; rfl
    have hlast : sub.reverse.getLast? = some y := by
      rw [List.getLast?_reverse]; rfl
    obtain ⟨z, hz, hzt2⟩ := running_walk td hsub_walk (fun z hz => hqS z (hsub_mem z hz))
      p hp hmem hhead hlast hxt1 hyt3
    exact ⟨z, hsub_mem z hz, hzt2⟩
  · subst hyx
    exact ⟨y, hxq, td.running y p hp hmem hxt1 hyt3⟩
  · obtain ⟨m₁, m₂, hl2⟩ := List.append_of_mem hyl2
    let sub := x :: m₁ ++ [y]
    have hq_eq : q = l₁ ++ sub ++ m₂ := by
      rw [hq1, hl2]; simp [sub, List.append_assoc]
    have hsub_ch : sub.IsChain G.Adj := by
      have hch := hq.2
      rw [hq_eq] at hch
      exact (isChain_append_iff.mp (isChain_append_iff.mp hch).1).2.1
    have hsub_walk : IsGWalk G sub := ⟨by simp [sub], hsub_ch⟩
    have hsub_mem : ∀ z ∈ sub, z ∈ q := by
      intro z hz
      rw [hq_eq]
      exact List.mem_append_left _ (List.mem_append_right _ hz)
    have hhead : sub.head? = some x := rfl
    have hlast : sub.getLast? = some y := by
      change ((x :: m₁) ++ [y]).getLast? = some y
      rw [List.getLast?_append_of_ne_nil (x :: m₁) (List.cons_ne_nil y [])]; rfl
    obtain ⟨z, hz, hzt2⟩ := running_walk td hsub_walk (fun z hz => hqS z (hsub_mem z hz))
      p hp hmem hhead hlast hxt1 hyt3
    exact ⟨z, hsub_mem z hz, hzt2⟩

private lemma internal_path_two_neighbors {ι : Type*} {T : SimpleGraph ι}
    {t₁ t₂ t₃ : ι} (p : T.Walk t₁ t₃) (hp : p.IsPath)
    (hmem : t₂ ∈ p.support) (hne1 : t₂ ≠ t₁) (hne3 : t₂ ≠ t₃) :
    ∃ u v : ι, T.Adj t₂ u ∧ T.Adj t₂ v ∧ u ≠ v := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
    exact absurd hmem hne1
  | @cons a b c hadj w ih =>
    have hnd : (a :: w.support).Nodup := hp.support_nodup
    have hmem' : t₂ ∈ w.support := by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with rfl | h
      · exact absurd rfl hne1
      · exact h
    by_cases htb : t₂ = b
    · subst htb
      cases w with
      | nil => exact absurd rfl hne3
      | @cons _ d _ hbd w' =>
        refine ⟨a, d, hadj.symm, hbd, ?_⟩
        intro had
        subst had
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w'))
    · exact ih hp.of_cons hmem' htb hne3

omit [Fintype V] in
private lemma glue_td {G : SimpleGraph V} {k : ℕ} {ℬ : Finset (Finset V)}
    {S₁ S₂ X : Finset V}
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (td₁ : TreeDecompOn G S₁ ι₁) (td₂ : TreeDecompOn G S₂ ι₂)
    (r₁ : ι₁) (r₂ : ι₂) (hr₁ : td₁.bag r₁ = X) (hr₂ : td₂.bag r₂ = X)
    (hXcard : X.card < k)
    (hadm₁ : IsBAdmissibleOn G k ℬ td₁) (hadm₂ : IsBAdmissibleOn G k ℬ td₂)
    (hinter : S₁ ∩ S₂ = X)
    (hnoedge : ∀ u ∈ S₁ \ X, ∀ v ∈ S₂ \ X, ¬ G.Adj u v) :
    ∃ td : TreeDecompOn G (S₁ ∪ S₂) (ι₁ ⊕ ι₂),
      td.bag (Sum.inl r₁) = X ∧ IsBAdmissibleOn G k ℬ td := by
  classical
  let T : SimpleGraph (ι₁ ⊕ ι₂) :=
    { Adj := fun a b =>
        match a, b with
        | Sum.inl u, Sum.inl v => td₁.T.Adj u v
        | Sum.inr u, Sum.inr v => td₂.T.Adj u v
        | Sum.inl u, Sum.inr v => u = r₁ ∧ v = r₂
        | Sum.inr u, Sum.inl v => u = r₂ ∧ v = r₁
      symm := ⟨fun a b h => by
        rcases a with u | u <;> rcases b with v | v
        · exact h.symm
        · exact ⟨h.2, h.1⟩
        · exact ⟨h.2, h.1⟩
        · exact h.symm⟩
      loopless := ⟨fun a h => by
        rcases a with u | u
        · exact td₁.T.loopless.irrefl u h
        · exact td₂.T.loopless.irrefl u h⟩ }
  let emb₁ : td₁.T →g T := ⟨Sum.inl, fun h => h⟩
  let emb₂ : td₂.T →g T := ⟨Sum.inr, fun h => h⟩
  have hbridge : T.Adj (Sum.inl r₁) (Sum.inr r₂) := ⟨rfl, rfl⟩
  have hconn : T.Connected := by
    have hne : Nonempty (ι₁ ⊕ ι₂) := ⟨Sum.inl r₁⟩
    refine SimpleGraph.Connected.mk (fun a b => ?_)
    have h1 : ∀ u : ι₁, T.Reachable (Sum.inl u) (Sum.inl r₁) := fun u =>
      (td₁.isTree.connected u r₁).map emb₁
    have h2 : ∀ v : ι₂, T.Reachable (Sum.inr r₂) (Sum.inr v) := fun v =>
      (td₂.isTree.connected r₂ v).map emb₂
    have h12 : T.Reachable (Sum.inl r₁) (Sum.inr r₂) := hbridge.reachable
    rcases a with u | u <;> rcases b with v | v
    · exact (td₁.isTree.connected u v).map emb₁
    · exact ((h1 u).trans h12).trans (h2 v)
    · exact (((h2 u).symm).trans h12.symm).trans (h1 v).symm
    · exact (td₂.isTree.connected u v).map emb₂
  -- Prove T.IsTree via edge count: |E(T)| = |E(T₁)| + |E(T₂)| + 1 = |ι₁| + |ι₂| - 1
  have htree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp td₁.isTree).2
    have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp td₂.isTree).2
    have he1 : Nat.card td₁.T.edgeSet = td₁.T.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    have he2 : Nat.card td₂.T.edgeSet = td₂.T.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    have heT : Nat.card T.edgeSet = T.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    have hv1 : Nat.card ι₁ = Fintype.card ι₁ := Nat.card_eq_fintype_card
    have hv2 : Nat.card ι₂ = Fintype.card ι₂ := Nat.card_eq_fintype_card
    have hvT : Nat.card (ι₁ ⊕ ι₂) = Fintype.card ι₁ + Fintype.card ι₂ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sum]
    let e₁ : Sym2 ι₁ ↪ Sym2 (ι₁ ⊕ ι₂) := ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
    let e₂ : Sym2 ι₂ ↪ Sym2 (ι₁ ⊕ ι₂) := ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
    let S_1 := td₁.T.edgeFinset.map e₁
    let S_2 := td₂.T.edgeFinset.map e₂
    let b_e : Sym2 (ι₁ ⊕ ι₂) := s(Sum.inl r₁, Sum.inr r₂)
    have hpart : T.edgeFinset = insert b_e (S_1 ∪ S_2) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_union,
          Finset.mem_map, S_1, S_2, e₁, e₂, Function.Embedding.coeFn_mk, b_e]
        rcases a with u | u <;> rcases b with v | v
        · constructor
          · intro h
            have h1 : td₁.T.Adj u v := (SimpleGraph.mem_edgeSet _).mp h
            exact Or.inr (Or.inl ⟨s(u, v), (SimpleGraph.mem_edgeSet _).mpr h1, rfl⟩)
          · rintro (h | ⟨e', he', heq⟩ | ⟨e', _, heq⟩)
            · simp at h
            · induction e' using Sym2.ind with
              | _ u' v' =>
                simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inl.injEq] at heq
                have h' : td₁.T.Adj u' v' := (SimpleGraph.mem_edgeSet _).mp he'
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (SimpleGraph.mem_edgeSet _).mpr h'
                · exact (SimpleGraph.mem_edgeSet _).mpr h'.symm
            · induction e' using Sym2.ind with
              | _ u' v' => simp [Sym2.map_mk] at heq
        · constructor
          · rintro ⟨rfl, rfl⟩; exact Or.inl rfl
          · rintro (h | ⟨e', _, heq⟩ | ⟨e', _, heq⟩)
            · simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
                and_false, or_false] at h
              exact h
            · induction e' using Sym2.ind with
              | _ u' v' => simp [Sym2.map_mk] at heq
            · induction e' using Sym2.ind with
              | _ u' v' => simp [Sym2.map_mk] at heq
        · constructor
          · rintro ⟨rfl, rfl⟩; exact Or.inl Sym2.eq_swap
          · rintro (h | ⟨e', _, heq⟩ | ⟨e', _, heq⟩)
            · simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
                and_false, false_or] at h
              exact ⟨h.1, h.2⟩
            · induction e' using Sym2.ind with
              | _ u' v' => simp [Sym2.map_mk] at heq
            · induction e' using Sym2.ind with
              | _ u' v' => simp [Sym2.map_mk] at heq
        · constructor
          · intro h
            have h2 : td₂.T.Adj u v := (SimpleGraph.mem_edgeSet _).mp h
            exact Or.inr (Or.inr ⟨s(u, v), (SimpleGraph.mem_edgeSet _).mpr h2, rfl⟩)
          · rintro (h | ⟨e', _, heq⟩ | ⟨e', he', heq⟩)
            · simp at h
            · induction e' using Sym2.ind with
              | _ u' v' => simp [Sym2.map_mk] at heq
            · induction e' using Sym2.ind with
              | _ u' v' =>
                simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inr.injEq] at heq
                have h' : td₂.T.Adj u' v' := (SimpleGraph.mem_edgeSet _).mp he'
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (SimpleGraph.mem_edgeSet _).mpr h'
                · exact (SimpleGraph.mem_edgeSet _).mpr h'.symm
    have hdisj12 : Disjoint S_1 S_2 := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨e'', _, heq⟩ := Finset.mem_map.mp h2
      induction e' using Sym2.ind with
      | _ u v =>
        induction e'' using Sym2.ind with
        | _ u' v' => simp [e₁, e₂, Sym2.map_mk] at heq
    have hbnot : b_e ∉ S_1 ∪ S_2 := by
      simp only [Finset.mem_union, Finset.mem_map, S_1, S_2, e₁, e₂,
        Function.Embedding.coeFn_mk, b_e, not_or, not_exists, not_and]
      refine ⟨fun e' _ heq => ?_, fun e' _ heq => ?_⟩
      · induction e' using Sym2.ind with
        | _ u v => simp [Sym2.map_mk] at heq
      · induction e' using Sym2.ind with
        | _ u v => simp [Sym2.map_mk] at heq
    have hcardT : T.edgeFinset.card = td₁.T.edgeFinset.card + td₂.T.edgeFinset.card + 1 := by
      rw [hpart, Finset.card_insert_of_notMem hbnot, Finset.card_union_of_disjoint hdisj12,
        Finset.card_map, Finset.card_map]
    omega
  let bag : ι₁ ⊕ ι₂ → Finset V := Sum.elim td₁.bag td₂.bag
  let htd : TreeDecompOn G (S₁ ∪ S₂) (ι₁ ⊕ ι₂) :=
    { T := T
      isTree := htree
      bag := bag
      bag_sub := by
        rintro (u | u)
        · exact (td₁.bag_sub u).trans Finset.subset_union_left
        · exact (td₂.bag_sub u).trans Finset.subset_union_right
      cover_vert := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · obtain ⟨t, ht⟩ := td₁.cover_vert v h1; exact ⟨Sum.inl t, ht⟩
        · obtain ⟨t, ht⟩ := td₂.cover_vert v h2; exact ⟨Sum.inr t, ht⟩
      cover_edge := by
        intro u hu v hv hadj
        rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
        · obtain ⟨t, h1, h2⟩ := td₁.cover_edge u hu1 v hv1 hadj; exact ⟨Sum.inl t, h1, h2⟩
        · by_cases huX : u ∈ X
          · have hu2' : u ∈ S₂ := by rw [← hinter] at huX; exact (Finset.mem_inter.mp huX).2
            obtain ⟨t, h1, h2⟩ := td₂.cover_edge u hu2' v hv2 hadj; exact ⟨Sum.inr t, h1, h2⟩
          · by_cases hvX : v ∈ X
            · have hv1' : v ∈ S₁ := by rw [← hinter] at hvX; exact (Finset.mem_inter.mp hvX).1
              obtain ⟨t, h1, h2⟩ := td₁.cover_edge u hu1 v hv1' hadj; exact ⟨Sum.inl t, h1, h2⟩
            · exact absurd hadj (hnoedge u (Finset.mem_sdiff.mpr ⟨hu1, huX⟩)
                v (Finset.mem_sdiff.mpr ⟨hv2, hvX⟩))
        · by_cases huX : u ∈ X
          · have hu1' : u ∈ S₁ := by rw [← hinter] at huX; exact (Finset.mem_inter.mp huX).1
            obtain ⟨t, h1, h2⟩ := td₁.cover_edge u hu1' v hv1 hadj; exact ⟨Sum.inl t, h1, h2⟩
          · by_cases hvX : v ∈ X
            · have hv2' : v ∈ S₂ := by rw [← hinter] at hvX; exact (Finset.mem_inter.mp hvX).2
              obtain ⟨t, h1, h2⟩ := td₂.cover_edge u hu2 v hv2' hadj; exact ⟨Sum.inr t, h1, h2⟩
            · exact absurd hadj.symm (hnoedge v (Finset.mem_sdiff.mpr ⟨hv1, hvX⟩)
                u (Finset.mem_sdiff.mpr ⟨hu2, huX⟩))
        · obtain ⟨t, h1, h2⟩ := td₂.cover_edge u hu2 v hv2 hadj; exact ⟨Sum.inr t, h1, h2⟩
      running := by
        intro v t₁ t₂ t₃ p hp hmem hv1 hv3
        rcases t₁ with u₁ | u₁ <;> rcases t₃ with u₃ | u₃
        · obtain ⟨p₁, hp₁, _⟩ := td₁.isTree.existsUnique_path u₁ u₃
          have hp1T : (p₁.map emb₁).IsPath := hp₁.map Sum.inl_injective
          have hpeq : p = p₁.map emb₁ := (htree.existsUnique_path _ _).unique hp hp1T
          rw [hpeq, SimpleGraph.Walk.support_map] at hmem
          obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp hmem
          exact td₁.running v p₁ hp₁ hu₂ hv1 hv3
        · have hvS1 : v ∈ S₁ := td₁.bag_sub u₁ hv1
          have hvS2 : v ∈ S₂ := td₂.bag_sub u₃ hv3
          have hvX : v ∈ X := by rw [← hinter]; exact Finset.mem_inter.mpr ⟨hvS1, hvS2⟩
          obtain ⟨p₁, hp₁, _⟩ := td₁.isTree.existsUnique_path u₁ r₁
          obtain ⟨p₂, hp₂, _⟩ := td₂.isTree.existsUnique_path r₂ u₃
          let q : T.Walk (Sum.inl u₁) (Sum.inr u₃) :=
            (p₁.map emb₁).append (SimpleGraph.Walk.cons hbridge (p₂.map emb₂))
          have hqpath : q.IsPath := by
            refine SimpleGraph.Walk.IsPath.mk' ?_
            have hnd1 : (p₁.map emb₁).support.Nodup :=
              (hp₁.map Sum.inl_injective).support_nodup
            have hnd2 : (p₂.map emb₂).support.Nodup :=
              (hp₂.map Sum.inr_injective).support_nodup
            have hsupp : q.support = (p₁.map emb₁).support ++ (p₂.map emb₂).support := by
              simp [q, SimpleGraph.Walk.support_append]
            rw [hsupp, List.nodup_append]
            refine ⟨hnd1, hnd2, ?_⟩
            intro a ha b hb heq
            rw [SimpleGraph.Walk.support_map] at ha hb
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
            exact Sum.inl_ne_inr heq
          have hpeq : p = q := (htree.existsUnique_path _ _).unique hp hqpath
          rw [hpeq] at hmem
          have hsupp : q.support = (p₁.map emb₁).support ++ (p₂.map emb₂).support := by
            simp [q, SimpleGraph.Walk.support_append]
          rw [hsupp, List.mem_append, SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map] at hmem
          rcases hmem with h1 | h2
          · obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp h1
            exact td₁.running v p₁ hp₁ hu₂ hv1 (hr₁.symm ▸ hvX)
          · obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp h2
            exact td₂.running v p₂ hp₂ hu₂ (hr₂.symm ▸ hvX) hv3
        · have hvS2 : v ∈ S₂ := td₂.bag_sub u₁ hv1
          have hvS1 : v ∈ S₁ := td₁.bag_sub u₃ hv3
          have hvX : v ∈ X := by rw [← hinter]; exact Finset.mem_inter.mpr ⟨hvS1, hvS2⟩
          obtain ⟨p₂, hp₂, _⟩ := td₂.isTree.existsUnique_path u₁ r₂
          obtain ⟨p₁, hp₁, _⟩ := td₁.isTree.existsUnique_path r₁ u₃
          let q : T.Walk (Sum.inr u₁) (Sum.inl u₃) :=
            (p₂.map emb₂).append (SimpleGraph.Walk.cons hbridge.symm (p₁.map emb₁))
          have hqpath : q.IsPath := by
            refine SimpleGraph.Walk.IsPath.mk' ?_
            have hnd1 : (p₁.map emb₁).support.Nodup :=
              (hp₁.map Sum.inl_injective).support_nodup
            have hnd2 : (p₂.map emb₂).support.Nodup :=
              (hp₂.map Sum.inr_injective).support_nodup
            have hsupp : q.support = (p₂.map emb₂).support ++ (p₁.map emb₁).support := by
              simp [q, SimpleGraph.Walk.support_append]
            rw [hsupp, List.nodup_append]
            refine ⟨hnd2, hnd1, ?_⟩
            intro a ha b hb heq
            rw [SimpleGraph.Walk.support_map] at ha hb
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
            exact Sum.inr_ne_inl heq
          have hpeq : p = q := (htree.existsUnique_path _ _).unique hp hqpath
          rw [hpeq] at hmem
          have hsupp : q.support = (p₂.map emb₂).support ++ (p₁.map emb₁).support := by
            simp [q, SimpleGraph.Walk.support_append]
          rw [hsupp, List.mem_append, SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map] at hmem
          rcases hmem with h2 | h1
          · obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp h2
            exact td₂.running v p₂ hp₂ hu₂ hv1 (hr₂.symm ▸ hvX)
          · obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp h1
            exact td₁.running v p₁ hp₁ hu₂ (hr₁.symm ▸ hvX) hv3
        · obtain ⟨p₂, hp₂, _⟩ := td₂.isTree.existsUnique_path u₁ u₃
          have hp2T : (p₂.map emb₂).IsPath := hp₂.map Sum.inr_injective
          have hpeq : p = p₂.map emb₂ := (htree.existsUnique_path _ _).unique hp hp2T
          rw [hpeq, SimpleGraph.Walk.support_map] at hmem
          obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp hmem
          exact td₂.running v p₂ hp₂ hu₂ hv1 hv3 }
  refine ⟨htd, hr₁, ?_, ?_⟩
  · rintro (u | u) hcard
    · exact hadm₁.1 u hcard
    · exact hadm₂.1 u hcard
  · rintro (u | u) hcard a b ha hb
    · have hu_ne : u ≠ r₁ := by
        intro h; rw [h] at hcard; change k ≤ (td₁.bag r₁).card at hcard; rw [hr₁] at hcard; omega
      rcases a with a | a <;> rcases b with b | b
      · exact congrArg Sum.inl (hadm₁.2 u hcard a b ha hb)
      · exact absurd hb.1 hu_ne
      · exact absurd ha.1 hu_ne
      · exact absurd ha.1 hu_ne
    · have hu_ne : u ≠ r₂ := by
        intro h; rw [h] at hcard; change k ≤ (td₂.bag r₂).card at hcard; rw [hr₂] at hcard; omega
      rcases a with a | a <;> rcases b with b | b
      · exact absurd ha.1 hu_ne
      · exact absurd ha.1 hu_ne
      · exact absurd hb.1 hu_ne
      · exact congrArg Sum.inr (hadm₂.2 u hcard a b ha hb)

omit [Fintype V] in
private lemma td_base_singleton (G : SimpleGraph V) (k : ℕ) (ℬ : Finset (Finset V))
    (X : Finset V) (hX : X.card < k) :
    ∃ td : TreeDecompOn G X Unit, td.bag () = X ∧ IsBAdmissibleOn G k ℬ td := by
  let td : TreeDecompOn G X Unit :=
    { T := ⊥
      isTree := ⟨SimpleGraph.Connected.mk (fun u v => by cases u; cases v; exact .refl _),
        SimpleGraph.isAcyclic_bot⟩
      bag := fun _ => X
      bag_sub := fun _ => Finset.Subset.rfl
      cover_vert := fun _ hv => ⟨(), hv⟩
      cover_edge := fun _ hu _ hv _ => ⟨(), hu, hv⟩
      running := fun _ {_ _ _} _ _ _ h _ => h }
  refine ⟨td, rfl, fun _ h => absurd h (not_le.mpr hX), fun _ h => absurd h (not_le.mpr hX)⟩

omit [Fintype V] in
private lemma td_case1_component (G : SimpleGraph V) (k : ℕ) (ℬ : Finset (Finset V))
    (X C : Finset V) (hX : X.card < k) (_hC : IsComponentOf G X (C : Set V))
    (hnt : ∃ B ∈ ℬ, ¬ Touch G (C : Set V) (B : Set V)) :
    ∃ td : TreeDecompOn G (C ∪ X) Bool, td.bag false = X ∧ IsBAdmissibleOn G k ℬ td := by
  classical
  let N : Finset V := X.filter (fun x => ∃ c ∈ C, G.Adj x c)
  let W : Finset V := C ∪ N
  have hWsub : W ⊆ C ∪ X := Finset.union_subset_union_right (Finset.filter_subset _ _)
  let T : SimpleGraph Bool := ⊤
  have htree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · refine SimpleGraph.Connected.mk (fun a b => ?_)
      by_cases h : a = b
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h
    · have hcardE : Nat.card T.edgeSet = 1 := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
        change T.edgeFinset.card = 1
        have : T.edgeFinset = {s(false, true)} := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            cases a <;> cases b <;> simp [T]
        rw [this]; simp
      rw [hcardE, Nat.card_eq_fintype_card, Fintype.card_bool]
  let td : TreeDecompOn G (C ∪ X) Bool :=
    { T := T
      isTree := htree
      bag := fun b => if b then W else X
      bag_sub := by
        intro b; cases b
        · exact Finset.subset_union_right
        · exact hWsub
      cover_vert := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact ⟨true, Finset.mem_union_left _ h1⟩
        · exact ⟨false, h2⟩
      cover_edge := by
        intro u hu v hv hadj
        rcases Finset.mem_union.mp hu with huC | huX <;>
          rcases Finset.mem_union.mp hv with hvC | hvX
        · exact ⟨true, Finset.mem_union_left _ huC, Finset.mem_union_left _ hvC⟩
        · exact ⟨true, Finset.mem_union_left _ huC,
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvX, u, huC, hadj.symm⟩)⟩
        · exact ⟨true, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huX, v, hvC, hadj⟩),
            Finset.mem_union_left _ hvC⟩
        · exact ⟨false, huX, hvX⟩
      running := by
        intro v t₁ t₂ t₃ p hp hmem hv1 hv3
        cases t₁ <;> cases t₂ <;> cases t₃ <;> first | exact hv1 | exact hv3 | skip
        · exfalso
          have : p = SimpleGraph.Walk.nil := (htree.existsUnique_path false false).unique hp .nil
          rw [this] at hmem; simp at hmem
        · exfalso
          have : p = SimpleGraph.Walk.nil := (htree.existsUnique_path true true).unique hp .nil
          rw [this] at hmem; simp at hmem }
  refine ⟨td, rfl, ?_, ?_⟩
  · intro b hcard
    cases b
    · exact absurd hcard (not_le.mpr hX)
    · intro hcov
      obtain ⟨B, hBmem, hntB⟩ := hnt
      obtain ⟨v, hv⟩ := hcov B hBmem
      obtain ⟨hvW, hvB⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_union.mp hvW with hvC | hvN
      · exact hntB ⟨v, hvC, v, hvB, Or.inl rfl⟩
      · obtain ⟨_, c, hcC, hadj⟩ := Finset.mem_filter.mp hvN
        exact hntB ⟨c, hcC, v, hvB, Or.inr hadj.symm⟩
  · intro b _ u v hu hv
    cases b <;> cases u <;> cases v <;> simp [td, T] at hu hv ⊢

private lemma td_case2_retract (G : SimpleGraph V) (k : ℕ) (ℬ : Finset (Finset V))
    (hB : IsBramble G ℬ) (X C : Finset V) (hXcov : Covers ℬ X)
    (hXmin : ∀ S : Finset V, Covers ℬ S → X.card ≤ S.card) (hXcard : X.card < k)
    (hC : IsComponentOf G X (C : Set V))
    {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (td' : TreeDecompOn G Finset.univ ι')
    (hadm' : IsBAdmissibleOn G k (insert C ℬ) td')
    (s : ι') (hscard : k ≤ (td'.bag s).card) (hscov : Covers ℬ (td'.bag s)) :
    ∃ td : TreeDecompOn G (C ∪ X) ι', td.bag s = X ∧ IsBAdmissibleOn G k ℬ td := by
  classical
  -- First: td'.bag s is disjoint from C
  have hsdisj : Disjoint (td'.bag s) C := by
    rw [Finset.disjoint_left]
    intro v hvs hvC
    apply hadm'.1 s hscard
    intro B hBmem
    rcases Finset.mem_insert.mp hBmem with rfl | hB'
    · exact ⟨v, Finset.mem_inter.mpr ⟨hvs, hvC⟩⟩
    · exact hscov B hB'
  -- Every X-(td'.bag s) separator covers ℬ, hence has size ≥ X.card
  have hsep : ∀ S : Finset V, IsSep G X (td'.bag s) S → X.card ≤ S.card := by
    intro S hS
    refine hXmin S ?_
    intro B hBmem
    obtain ⟨a, ha⟩ := hXcov B hBmem
    obtain ⟨b, hb⟩ := hscov B hBmem
    have haX := (Finset.mem_inter.mp ha).1
    have haB := (Finset.mem_inter.mp ha).2
    have hbs := (Finset.mem_inter.mp hb).1
    have hbB := (Finset.mem_inter.mp hb).2
    have hconn := (hB.1 B hBmem).2 a haB b hbB
    obtain ⟨p, hp, hhead, hlast, hpB⟩ := (reachable_induce_iff_isGWalk haB hbB).mp hconn
    obtain ⟨v, hvp, hvS⟩ := hS p hp ⟨a, haX, hhead⟩ ⟨b, hbs, hlast⟩
    exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hpB v hvp⟩⟩
  -- Apply Menger's theorem
  obtain ⟨P, hPpath, hPhead, hPlast, hPdisj⟩ :=
    menger_vertex G.edgeFinset.card V G X (td'.bag s) X.card le_rfl hsep
  let xOf : Fin X.card → V := fun i => (hPhead i).choose
  have hxOf_mem : ∀ i, xOf i ∈ X := fun i => (hPhead i).choose_spec.1
  have hxOf_head : ∀ i, (P i).head? = some (xOf i) := fun i => (hPhead i).choose_spec.2
  have hxOf_inj : Function.Injective xOf := by
    intro i j hij
    by_contra hne
    exact hPdisj i j hne (xOf i) (isGWalk_mem_of_head (hxOf_head i))
      (hij ▸ isGWalk_mem_of_head (hxOf_head j))
  have hxOf_surj : ∀ x ∈ X, ∃ i : Fin X.card, xOf i = x := by
    let f : Fin X.card → X := fun i => ⟨xOf i, hxOf_mem i⟩
    have hfinj : Function.Injective f := fun i j h => hxOf_inj (congrArg Subtype.val h)
    have hcard_eq : Fintype.card (Fin X.card) = Fintype.card X := by simp
    have hfsurj := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩ |>.2
    intro x hx
    obtain ⟨i, hi⟩ := hfsurj ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  -- Every path P i is completely disjoint from C!
  have hP_disj_C : ∀ i v, v ∈ P i → v ∉ C := by
    intro i v hvP hvC
    have hv_notX : v ∉ X := isComponentOf_disjoint hC v hvC
    have hv_tail : v ∈ (P i).tail := by
      cases hPi : P i with
      | nil => exact absurd hPi (hPpath i).1
      | cons a as =>
        rw [hPi] at hvP
        rcases List.mem_cons.mp hvP with hveq | hvas
        · subst hveq
          have ha : v = xOf i := by
            have := hxOf_head i; rw [hPi] at this; simpa using this
          exact absurd (ha ▸ hxOf_mem i) hv_notX
        · exact hvas
    -- Every vertex of (P i).tail is outside X
    have htail_notX : ∀ w ∈ (P i).tail, w ∉ X := by
      intro w hw hwX
      obtain ⟨j, hj⟩ := hxOf_surj w hwX
      by_cases hij : i = j
      · subst hij
        cases hPi : P i with
        | nil => exact absurd hPi (hPpath i).1
        | cons a as =>
          have ha : a = xOf i := by
            have := hxOf_head i; rw [hPi] at this; simpa using this
          have hnd := (hPpath i).2.1
          rw [hPi, List.nodup_cons] at hnd
          rw [hPi] at hw
          exact hnd.1 (ha ▸ hj ▸ hw)
      · exact hPdisj i j hij w (List.mem_of_mem_tail hw) (hj ▸ isGWalk_mem_of_head (hxOf_head j))
    -- Walk along (P i).tail from v ∈ C to the last vertex u ∈ td'.bag s
    obtain ⟨u, hus, hlast⟩ := hPlast i
    have htail_ne : (P i).tail ≠ [] := List.ne_nil_of_mem hv_tail
    have hu_tail : u ∈ (P i).tail := by
      cases hPi : P i with
      | nil => exact absurd hPi (hPpath i).1
      | cons a as =>
        rw [hPi] at htail_ne hlast
        simp only [List.tail_cons] at htail_ne ⊢
        rw [List.getLast?_cons_of_ne_nil htail_ne] at hlast
        exact isGWalk_mem_of_last hlast
    have htail_ch : (P i).tail.IsChain G.Adj := (hPpath i).2.2.tail
    -- Since C is closed under adjacency outside X, walking from v ∈ C along (P i).tail reaches u ∈ C
    have hwalk_C : ∀ l : List V, l.IsChain G.Adj → (∀ w ∈ l, w ∉ X) →
        (∃ a ∈ l, a ∈ C) → ∀ b ∈ l, b ∈ C := by
      intro l hch hnotX
      induction l with
      | nil => rintro ⟨_, h, _⟩; simp at h
      | cons a as ihl =>
        cases as with
        | nil =>
          rintro ⟨z, hz, hzC⟩ b hb
          simp at hz hb; subst hz; subst hb; exact hzC
        | cons b bs =>
          have h1 := List.isChain_cons_cons.mp hch
          have ha_notX : a ∉ X := hnotX a List.mem_cons_self
          have hb_notX : b ∉ X := hnotX b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hnotX' : ∀ w ∈ b :: bs, w ∉ X := fun w hw => hnotX w (List.mem_cons_of_mem _ hw)
          rintro ⟨z, hz, hzC⟩ w hw
          rcases List.mem_cons.mp hz with rfl | hzas
          · have hbC : b ∈ C := isComponentOf_closed_adj hC hzC h1.1 hb_notX
            rcases List.mem_cons.mp hw with rfl | hwas
            · exact hzC
            · exact ihl h1.2 hnotX' ⟨b, List.mem_cons_self, hbC⟩ w hwas
          · have hbC : b ∈ C := ihl h1.2 hnotX' ⟨z, hzas, hzC⟩ b List.mem_cons_self
            have haC : a ∈ C := isComponentOf_closed_adj hC hbC h1.1.symm ha_notX
            rcases List.mem_cons.mp hw with rfl | hwas
            · exact haC
            · exact ihl h1.2 hnotX' ⟨z, hzas, hzC⟩ w hwas
    have huC : u ∈ C := hwalk_C (P i).tail htail_ch htail_notX ⟨v, hv_tail, hvC⟩ u hu_tail
    exact Finset.disjoint_left.mp hsdisj hus huC
  -- Define L and new bags W
  let L : Finset ι' := Finset.univ.filter (fun t => t ≠ s ∧ k ≤ (td'.bag t).card)
  let W : ι' → Finset V := fun t =>
    if t ∈ L then td'.bag t ∩ (C ∪ X)
    else (td'.bag t ∩ C) ∪
      (Finset.univ.filter (fun i : Fin X.card => ∃ v ∈ td'.bag t, v ∈ P i)).image xOf
  have hW_sub : ∀ t, W t ⊆ C ∪ X := by
    intro t v hv
    by_cases htL : t ∈ L
    · simp only [W, if_pos htL, Finset.mem_inter] at hv; exact hv.2
    · simp only [W, if_neg htL, Finset.mem_union, Finset.mem_inter, Finset.mem_image] at hv
      rcases hv with ⟨_, hvC⟩ | ⟨i, _, rfl⟩
      · exact Finset.mem_union_left _ hvC
      · exact Finset.mem_union_right _ (hxOf_mem i)
  have hWs : W s = X := by
    have hsL : s ∉ L := by simp [L]
    ext v
    simp only [W, if_neg hsL, Finset.mem_union, Finset.mem_inter, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hvs, hvC⟩ | ⟨i, _, rfl⟩)
      · exact absurd hvC (Finset.disjoint_left.mp hsdisj hvs)
      · exact hxOf_mem i
    · intro hvX
      obtain ⟨i, rfl⟩ := hxOf_surj v hvX
      obtain ⟨u, hus, hlast⟩ := hPlast i
      exact Or.inr ⟨i, ⟨u, hus, isGWalk_mem_of_last hlast⟩, rfl⟩
  -- For t ∉ L, |W t| ≤ |td'.bag t|
  have hW_card_le : ∀ t, t ∉ L → (W t).card ≤ (td'.bag t).card := by
    intro t htL
    have hex_wit : ∀ w ∈ W t, ∃ v ∈ td'.bag t,
        (w ∈ C ∧ v = w) ∨ (∃ i : Fin X.card, w = xOf i ∧ v ∈ P i) := by
      intro w hw
      simp only [W, if_neg htL, Finset.mem_union, Finset.mem_inter, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨hwt, hwC⟩ | ⟨i, ⟨v, hvt, hvP⟩, rfl⟩
      · exact ⟨w, hwt, Or.inl ⟨hwC, rfl⟩⟩
      · exact ⟨v, hvt, Or.inr ⟨i, rfl, hvP⟩⟩
    let wit : V → V := fun w => if hw : w ∈ W t then (hex_wit w hw).choose else w
    refine Finset.card_le_card_of_injOn wit ?_ ?_
    · intro w hw
      have hw' : w ∈ W t := hw
      simp only [wit, dif_pos hw']
      exact (hex_wit w hw').choose_spec.1
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁ ∈ W t := hw₁
      have h2 : w₂ ∈ W t := hw₂
      simp only [wit, dif_pos h1, dif_pos h2] at heq
      have hs1 := (hex_wit w₁ h1).choose_spec.2
      have hs2 := (hex_wit w₂ h2).choose_spec.2
      rcases hs1 with ⟨h1C, h1v⟩ | ⟨i, rfl, hiP⟩ <;> rcases hs2 with ⟨h2C, h2v⟩ | ⟨j, rfl, hjP⟩
      · rw [← h1v, heq, h2v]
      · rw [← heq, h1v] at hjP
        exact absurd h1C (hP_disj_C j w₁ hjP)
      · rw [heq, h2v] at hiP
        exact absurd h2C (hP_disj_C i w₂ hiP)
      · by_cases hij : i = j
        · rw [hij]
        · exact absurd (heq ▸ hiP) (hPdisj j i (Ne.symm hij) _ hjP)
  have hCX_disj : ∀ v, v ∈ C → v ∉ X := fun v hv => isComponentOf_disjoint hC v hv
  -- Membership characterization in W t
  have hW_mem_C : ∀ t v, v ∈ C → (v ∈ W t ↔ v ∈ td'.bag t) := by
    intro t v hvC
    by_cases htL : t ∈ L
    · simp only [W, if_pos htL, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hvC⟩⟩
    · simp only [W, if_neg htL, Finset.mem_union, Finset.mem_inter, Finset.mem_image]
      refine ⟨?_, fun h => Or.inl ⟨h, hvC⟩⟩
      rintro (⟨h, _⟩ | ⟨i, _, rfl⟩)
      · exact h
      · exact absurd (hxOf_mem i) (hCX_disj _ hvC)
  have hW_mem_X_notL : ∀ t (htL : t ∉ L) (i : Fin X.card),
      xOf i ∈ W t ↔ ∃ v ∈ td'.bag t, v ∈ P i := by
    intro t htL i
    simp only [W, if_neg htL, Finset.mem_union, Finset.mem_inter, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hC'⟩ | ⟨j, hj, hjeq⟩)
      · exact absurd (hxOf_mem i) (hCX_disj _ hC')
      · rw [← hxOf_inj hjeq]; exact hj
    · intro h; exact Or.inr ⟨i, h, rfl⟩
  have hW_mem_X_imp : ∀ t (i : Fin X.card), xOf i ∈ W t → ∃ v ∈ td'.bag t, v ∈ P i := by
    intro t i h
    by_cases htL : t ∈ L
    · simp only [W, if_pos htL, Finset.mem_inter] at h
      exact ⟨xOf i, h.1, isGWalk_mem_of_head (hxOf_head i)⟩
    · exact (hW_mem_X_notL t htL i).mp h
  -- Build TreeDecompOn G (C ∪ X) ι'
  let td : TreeDecompOn G (C ∪ X) ι' :=
    { T := td'.T
      isTree := td'.isTree
      bag := W
      bag_sub := hW_sub
      cover_vert := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvC | hvX
        · obtain ⟨t, ht⟩ := td'.cover_vert v (Finset.mem_univ v)
          exact ⟨t, (hW_mem_C t v hvC).mpr ht⟩
        · exact ⟨s, hWs.symm ▸ hvX⟩
      cover_edge := by
        intro u hu v hv hadj
        rcases Finset.mem_union.mp hu with huC | huX <;>
          rcases Finset.mem_union.mp hv with hvC | hvX
        · obtain ⟨t, h1, h2⟩ := td'.cover_edge u (Finset.mem_univ _) v (Finset.mem_univ _) hadj
          exact ⟨t, (hW_mem_C t u huC).mpr h1, (hW_mem_C t v hvC).mpr h2⟩
        · obtain ⟨t, h1, h2⟩ := td'.cover_edge u (Finset.mem_univ _) v (Finset.mem_univ _) hadj
          refine ⟨t, (hW_mem_C t u huC).mpr h1, ?_⟩
          by_cases htL : t ∈ L
          · simp only [W, if_pos htL, Finset.mem_inter, Finset.mem_union]
            exact ⟨h2, Or.inr hvX⟩
          · obtain ⟨i, rfl⟩ := hxOf_surj v hvX
            exact (hW_mem_X_notL t htL i).mpr ⟨xOf i, h2, isGWalk_mem_of_head (hxOf_head i)⟩
        · obtain ⟨t, h1, h2⟩ := td'.cover_edge u (Finset.mem_univ _) v (Finset.mem_univ _) hadj
          refine ⟨t, ?_, (hW_mem_C t v hvC).mpr h2⟩
          by_cases htL : t ∈ L
          · simp only [W, if_pos htL, Finset.mem_inter, Finset.mem_union]
            exact ⟨h1, Or.inr huX⟩
          · obtain ⟨i, rfl⟩ := hxOf_surj u huX
            exact (hW_mem_X_notL t htL i).mpr ⟨xOf i, h1, isGWalk_mem_of_head (hxOf_head i)⟩
        · exact ⟨s, hWs.symm ▸ huX, hWs.symm ▸ hvX⟩
      running := by
        intro v t₁ t₂ t₃ p hp hmem hv1 hv3
        have hvCX : v ∈ C ∪ X := hW_sub t₁ hv1
        rcases Finset.mem_union.mp hvCX with hvC | hvX
        · exact (hW_mem_C t₂ v hvC).mpr
            (td'.running v p hp hmem ((hW_mem_C t₁ v hvC).mp hv1) ((hW_mem_C t₃ v hvC).mp hv3))
        · by_cases h1 : t₂ = t₁
          · subst h1; exact hv1
          · by_cases h3 : t₂ = t₃
            · subst h3; exact hv3
            · -- t₂ is strictly internal to path p, so t₂ has two distinct neighbors, hence t₂ ∉ L!
              obtain ⟨u₁, u₂, ha1, ha2, hne⟩ := internal_path_two_neighbors p hp hmem h1 h3
              have ht2_notL : t₂ ∉ L := by
                intro ht2L
                have hcard := (Finset.mem_filter.mp ht2L).2.2
                exact hne (hadm'.2 t₂ hcard u₁ u₂ ha1 ha2)
              obtain ⟨i, rfl⟩ := hxOf_surj v hvX
              obtain ⟨a, hat1, haP⟩ := hW_mem_X_imp t₁ i hv1
              obtain ⟨b, hbt3, hbP⟩ := hW_mem_X_imp t₃ i hv3
              obtain ⟨z, hzP, hzt2⟩ := running_list_path td'
                ⟨(hPpath i).1, (hPpath i).2.2⟩ (fun _ _ => Finset.mem_univ _)
                p hp hmem ⟨a, haP, hat1⟩ ⟨b, hbP, hbt3⟩
              exact (hW_mem_X_notL t₂ ht2_notL i).mpr ⟨z, hzt2, hzP⟩ }
  refine ⟨td, hWs, ?_, ?_⟩
  · intro t hcard
    have htL : t ∈ L := by
      by_contra htnotL
      by_cases hts : t = s
      · rw [hts] at hcard
        have : (td.bag s).card = X.card := by simp [td, hWs]
        omega
      · have hle : (td.bag t).card ≤ (td'.bag t).card := hW_card_le t htnotL
        have hlt : (td'.bag t).card < k := by
          by_contra hge; push Not at hge
          exact htnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hts, hge⟩)
        omega
    have hcard' : k ≤ (td'.bag t).card := (Finset.mem_filter.mp htL).2.2
    have hWt_eq : td.bag t = td'.bag t ∩ (C ∪ X) := by simp [td, W, if_pos htL]
    have hmeetsC : (td'.bag t ∩ C).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsubX : td.bag t ⊆ X := by
        intro v hv
        rw [hWt_eq, Finset.mem_inter, Finset.mem_union] at hv
        rcases hv.2 with hvC | hvX
        · have : v ∈ td'.bag t ∩ C := Finset.mem_inter.mpr ⟨hv.1, hvC⟩
          rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
        · exact hvX
      have := Finset.card_le_card hsubX
      omega
    intro hcov
    apply hadm'.1 t hcard'
    intro B hBmem
    rcases Finset.mem_insert.mp hBmem with rfl | hB'
    · exact hmeetsC
    · obtain ⟨v, hv⟩ := hcov B hB'
      have hv' := Finset.mem_inter.mp hv
      rw [hWt_eq] at hv'
      exact ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv'.1).1, hv'.2⟩⟩
  · intro t hcard u v hu hv
    have htL : t ∈ L := by
      by_contra htnotL
      by_cases hts : t = s
      · rw [hts] at hcard
        have : (td.bag s).card = X.card := by simp [td, hWs]
        omega
      · have hle : (td.bag t).card ≤ (td'.bag t).card := hW_card_le t htnotL
        have hlt : (td'.bag t).card < k := by
          by_contra hge; push Not at hge
          exact htnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hts, hge⟩)
        omega
    exact hadm'.2 t (Finset.mem_filter.mp htL).2.2 u v hu hv

private theorem bellenbaum_diestel (G : SimpleGraph V) (k : ℕ) (_hk : 1 ≤ k)
    (hnobramble : ∀ ℬ : Finset (Finset V), IsBramble G ℬ → ¬ BrambleOrderGe G ℬ k) :
    ∀ m : ℕ, ∀ ℬ : Finset (Finset V),
      IsBramble G ℬ → (Finset.univ : Finset (Finset V)).card - ℬ.card ≤ m →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (td : TreeDecompOn G Finset.univ ι),
        IsBAdmissibleOn G k ℬ td := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ℬ hB hm
    -- Since ¬ BrambleOrderGe G ℬ k, ℬ has a cover of size < k, hence a minimum-size cover X
    have hcov_ex : ∃ X : Finset V, Covers ℬ X ∧ X.card < k := by
      have h := hnobramble ℬ hB
      unfold BrambleOrderGe at h
      push Not at h
      exact h
    let covSet : Finset (Finset V) := Finset.univ.filter (fun S => Covers ℬ S)
    have hcov_ne : covSet.Nonempty := by
      obtain ⟨X, hX, _⟩ := hcov_ex
      exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩⟩
    obtain ⟨X, hXmem, hXmin'⟩ := Finset.exists_min_image covSet Finset.card hcov_ne
    have hXcov : Covers ℬ X := (Finset.mem_filter.mp hXmem).2
    have hXmin : ∀ S : Finset V, Covers ℬ S → X.card ≤ S.card :=
      fun S hS => hXmin' S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
    have hXcard : X.card < k := by
      obtain ⟨X₀, hX₀cov, hX₀lt⟩ := hcov_ex
      exact lt_of_le_of_lt (hXmin X₀ hX₀cov) hX₀lt
    -- Enumerate all connected components of G - X as Finset V
    let compOf : ∀ c : V, c ∉ X → Finset V := fun c hc =>
      Finset.univ.filter (fun v => ∃ hv : v ∉ X,
        (G.induce {x | x ∉ X}).Reachable ⟨c, hc⟩ ⟨v, hv⟩)
    have hcomp_isComp : ∀ c (hc : c ∉ X), IsComponentOf G X ((compOf c hc : Finset V) : Set V) := by
      intro c hc
      refine ⟨c, hc, ?_⟩
      ext v
      simp [compOf]
    let comps : Finset (Finset V) :=
      (Finset.univ.filter (fun c => c ∉ X)).image (fun c =>
        if hc : c ∉ X then compOf c hc else ∅)
    have hcomps_spec : ∀ C ∈ comps, IsComponentOf G X (C : Set V) := by
      intro C hC
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hC
      have hc' : c ∉ X := (Finset.mem_filter.mp hc).2
      rw [dif_pos hc']
      exact hcomp_isComp c hc'
    have hcomps_cover : ∀ v : V, v ∉ X → ∃ C ∈ comps, v ∈ C := by
      intro v hv
      refine ⟨compOf v hv, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
        dif_pos hv⟩, ?_⟩
      simp [compOf, hv]
    have hcomps_disj : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
      intro C₁ h1 C₂ h2 hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨c₁, hc₁, hC1⟩ := hcomps_spec C₁ h1
      obtain ⟨c₂, hc₂, hC2⟩ := hcomps_spec C₂ h2
      have hv1' : v ∈ (C₁ : Set V) := hv1
      have hv2' : v ∈ (C₂ : Set V) := hv2
      rw [hC1] at hv1'; rw [hC2] at hv2'
      obtain ⟨hvX, hr1⟩ := hv1'
      obtain ⟨_, hr2⟩ := hv2'
      apply hne
      ext w
      have h1w : w ∈ C₁ ↔ w ∈ (C₁ : Set V) := Iff.rfl
      have h2w : w ∈ C₂ ↔ w ∈ (C₂ : Set V) := Iff.rfl
      rw [h1w, h2w, hC1, hC2]
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hwX, h⟩ => ⟨hwX, (hr2.trans hr1.symm).trans h⟩,
             fun ⟨hwX, h⟩ => ⟨hwX, (hr1.trans hr2.symm).trans h⟩⟩
    -- Check if any component C ∈ comps gives an early-exit ℬ-admissible decomposition of G
    by_cases hearly : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (td : TreeDecompOn G Finset.univ ι), IsBAdmissibleOn G k ℬ td
    · exact hearly
    · -- Otherwise, for EVERY C ∈ comps, we can build a ℬ-admissible TreeDecompOn G (C ∪ X) with bag X!
      have hcomp_td : ∀ C ∈ comps, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
          (td : TreeDecompOn G (C ∪ X) ι) (r : ι),
          td.bag r = X ∧ IsBAdmissibleOn G k ℬ td := by
        intro C hCmem
        have hC : IsComponentOf G X (C : Set V) := hcomps_spec C hCmem
        by_cases htouch : ∀ B ∈ ℬ, Touch G (C : Set V) (B : Set V)
        · -- Case 2: ℬ' = insert C ℬ is a strictly larger bramble
          have hC_not_mem : C ∉ ℬ := by
            intro hCin
            obtain ⟨v, hv⟩ := hXcov C hCin
            exact isComponentOf_disjoint hC v (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1
          have hCconn : IsConnSet G C := isComponentOf_finset_isConnSet hC
          have hB' : IsBramble G (insert C ℬ) := by
            refine ⟨?_, ?_⟩
            · intro B hBm
              rcases Finset.mem_insert.mp hBm with rfl | hBm'
              · exact hCconn
              · exact hB.1 B hBm'
            · intro A hAm B hBm
              rcases Finset.mem_insert.mp hAm with rfl | hAm' <;>
                rcases Finset.mem_insert.mp hBm with rfl | hBm'
              · obtain ⟨c, hc⟩ := hCconn.1; exact ⟨c, hc, c, hc, Or.inl rfl⟩
              · exact htouch B hBm'
              · obtain ⟨a, ha, b, hb, hab⟩ := htouch A hAm'
                exact ⟨b, hb, a, ha, hab.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
              · exact hB.2 A hAm' B hBm'
          have hcard_lt : (Finset.univ : Finset (Finset V)).card - (insert C ℬ).card < m := by
            rw [Finset.card_insert_of_notMem hC_not_mem]
            have hle : (insert C ℬ).card ≤ (Finset.univ : Finset (Finset V)).card :=
              Finset.card_le_univ _
            rw [Finset.card_insert_of_notMem hC_not_mem] at hle
            omega
          obtain ⟨ι', _, _, td', hadm'⟩ := ih _ hcard_lt (insert C ℬ) hB' le_rfl
          -- Since ¬ hearly, td' is NOT ℬ-admissible, so there is a bad bag s covering ℬ with |bag s| ≥ k
          have hbad : ∃ s : ι', k ≤ (td'.bag s).card ∧ Covers ℬ (td'.bag s) := by
            by_contra hnobad
            push Not at hnobad
            exact hearly ⟨ι', inferInstance, inferInstance, td', hnobad, hadm'.2⟩
          obtain ⟨s, hscard, hscov⟩ := hbad
          obtain ⟨tdC, htdCs, hadmC⟩ :=
            td_case2_retract G k ℬ hB X C hXcov hXmin hXcard hC td' hadm' s hscard hscov
          exact ⟨ι', inferInstance, inferInstance, tdC, s, htdCs, hadmC⟩
        · push Not at htouch
          obtain ⟨tdC, htdCf, hadmC⟩ := td_case1_component G k ℬ X C hXcard hC htouch
          exact ⟨Bool, inferInstance, inferInstance, tdC, false, htdCf, hadmC⟩
      -- Glue component decompositions over all L ⊆ comps by induction on L
      have hglue_all : ∀ L : Finset (Finset V), L ⊆ comps →
          ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
            (td : TreeDecompOn G (X ∪ L.biUnion id) ι) (r : ι),
            td.bag r = X ∧ IsBAdmissibleOn G k ℬ td := by
        intro L
        induction L using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨td0, hr0, hadm0⟩ := td_base_singleton G k ℬ X hXcard
          have heq0 : X = X ∪ (∅ : Finset (Finset V)).biUnion id := by simp
          exact ⟨Unit, inferInstance, inferInstance, td0.castSet heq0, (), hr0, hadm0⟩
        | @insert C L hCnotL ihL =>
          intro hsub
          have hCmem : C ∈ comps := hsub (Finset.mem_insert_self C L)
          have hLsub : L ⊆ comps := (Finset.subset_insert C L).trans hsub
          obtain ⟨ι₁, _, _, td₁, r₁, hr₁, hadm₁⟩ := ihL hLsub
          obtain ⟨ι₂, _, _, td₂, r₂, hr₂, hadm₂⟩ := hcomp_td C hCmem
          have hC := hcomps_spec C hCmem
          have hinter : (X ∪ L.biUnion id) ∩ (C ∪ X) = X := by
            ext v
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, id_eq]
            constructor
            · rintro ⟨h1, h2⟩
              rcases h2 with hvC | hvX
              · rcases h1 with hvX | ⟨C', hC'L, hvC'⟩
                · exact hvX
                · have hne : C ≠ C' := fun h => hCnotL (h ▸ hC'L)
                  exact absurd hvC' (Finset.disjoint_left.mp (hcomps_disj C hCmem C' (hLsub hC'L) hne) hvC)
              · exact hvX
            · intro hvX; exact ⟨Or.inl hvX, Or.inr hvX⟩
          have hnoedge : ∀ u ∈ (X ∪ L.biUnion id) \ X, ∀ v ∈ (C ∪ X) \ X, ¬ G.Adj u v := by
            intro u hu v hv hadj
            obtain ⟨hu1, huX⟩ := Finset.mem_sdiff.mp hu
            obtain ⟨hv1, hvX⟩ := Finset.mem_sdiff.mp hv
            have hvC : v ∈ C := by rcases Finset.mem_union.mp hv1 with h | h; exact h; exact absurd h hvX
            have huC : u ∈ C := isComponentOf_closed_adj hC hvC hadj.symm huX
            rcases Finset.mem_union.mp hu1 with h | h
            · exact huX h
            · obtain ⟨C', hC'L, huC'⟩ := Finset.mem_biUnion.mp h
              have hne : C ≠ C' := fun h => hCnotL (h ▸ hC'L)
              exact Finset.disjoint_left.mp (hcomps_disj C hCmem C' (hLsub hC'L) hne) huC huC'
          obtain ⟨td, hr, hadm⟩ := glue_td td₁ td₂ r₁ r₂ hr₁ hr₂ hXcard hadm₁ hadm₂ hinter hnoedge
          have hunion_eq : (X ∪ L.biUnion id) ∪ (C ∪ X) = X ∪ (insert C L).biUnion id := by
            ext v
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, id_eq]
            constructor
            · rintro ((h | ⟨a, ha, hv⟩) | (h | h))
              · exact Or.inl h
              · exact Or.inr ⟨a, Or.inr ha, hv⟩
              · exact Or.inr ⟨C, Or.inl rfl, h⟩
              · exact Or.inl h
            · rintro (h | ⟨a, rfl | ha, hv⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl hv)
              · exact Or.inl (Or.inr ⟨a, ha, hv⟩)
          exact ⟨ι₁ ⊕ ι₂, inferInstance, inferInstance, td.castSet hunion_eq, Sum.inl r₁, hr, hadm⟩
      obtain ⟨ι, _, _, td, _, _, hadm⟩ := hglue_all comps Finset.Subset.rfl
      have huniv_eq : X ∪ comps.biUnion id = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        by_cases hvX : v ∈ X
        · exact Or.inl hvX
        · exact Or.inr (hcomps_cover v hvX)
      exact ⟨ι, inferInstance, inferInstance, td.castSet huniv_eq, hadm⟩

private lemma no_bramble_implies_small_td (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hnobramble : ∀ ℬ : Finset (Finset V), IsBramble G ℬ → ¬ BrambleOrderGe G ℬ k) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (td : TreeDecompOn G Finset.univ ι),
      ∀ t : ι, (td.bag t).card < k := by
  have hBempty : IsBramble G ∅ := ⟨fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨ι, _, _, td, hadm⟩ := bellenbaum_diestel G k hk hnobramble
    (Finset.univ : Finset (Finset V)).card ∅ hBempty (by simp)
  refine ⟨ι, inferInstance, inferInstance, td, fun t => ?_⟩
  by_contra hge
  push Not at hge
  exact hadm.1 t hge (fun _ h => absurd h (Finset.notMem_empty _))

end TreeDecompAndBramble

section HavenObstruction

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma tree_side_properties {ι : Type} [DecidableEq ι] {T : SimpleGraph ι} (hT : T.IsTree)
    {s t : ι} (hst : T.Adj s t) :
    let Side : ι → ι → Set ι := fun a b => {u | ∃ p : T.Walk a u, p.IsPath ∧ b ∉ p.support}
    (s ∈ Side s t) ∧
    (∀ u, ¬ (u ∈ Side s t ∧ u ∈ Side t s)) ∧
    (∀ u, u ∈ Side s t ∨ u ∈ Side t s) ∧
    (∀ u₁ ∈ Side s t, ∀ u₂ ∈ Side t s,
      ∃ p : T.Walk u₁ u₂, p.IsPath ∧ s ∈ p.support ∧ t ∈ p.support) := by
  intro Side
  have hself : s ∈ Side s t := ⟨.nil, .nil, by simp [hst.ne.symm]⟩
  have hdisj : ∀ u, ¬ (u ∈ Side s t ∧ u ∈ Side t s) := by
    rintro u ⟨⟨p₁, hp₁, ht₁⟩, ⟨p₂, hp₂, hs₂⟩⟩
    have hq : (SimpleGraph.Walk.cons hst p₂).IsPath :=
      SimpleGraph.Walk.IsPath.cons hp₂ hs₂
    have heq : p₁ = SimpleGraph.Walk.cons hst p₂ :=
      (hT.existsUnique_path s u).unique hp₁ hq
    rw [heq] at ht₁
    exact ht₁ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p₂))
  have hcov : ∀ u, u ∈ Side s t ∨ u ∈ Side t s := by
    intro u
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path s u
    by_cases ht : t ∈ p.support
    · right
      let q := p.dropUntil t ht
      have hq : q.IsPath := hp.dropUntil ht
      have hsnot : s ∉ q.support := by
        intro hs
        cases hp' : p with
        | nil =>
          rw [hp', SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
          exact hst.ne ht.symm
        | @cons _ b _ hab w' =>
          have htb : t ∈ w'.support := by
            rw [hp', SimpleGraph.Walk.support_cons, List.mem_cons] at ht
            rcases ht with rfl | h
            · exact absurd rfl hst.ne
            · exact h
          have hqeq : q = w'.dropUntil t htb := by
            simp only [q]
            subst hp'
            simp [SimpleGraph.Walk.dropUntil, hst.ne]
          have hsw' : s ∈ w'.support := by
            rw [hqeq] at hs
            exact SimpleGraph.Walk.support_dropUntil_subset_support w' htb hs
          have hnd := hp.support_nodup
          rw [hp', SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hsw'
      exact ⟨q, hq, hsnot⟩
    · exact Or.inl ⟨p, hp, ht⟩
  have hpath : ∀ u₁ ∈ Side s t, ∀ u₂ ∈ Side t s,
      ∃ p : T.Walk u₁ u₂, p.IsPath ∧ s ∈ p.support ∧ t ∈ p.support := by
    rintro u₁ ⟨p₁, hp₁, ht₁⟩ u₂ ⟨p₂, hp₂, hs₂⟩
    let q : T.Walk u₁ u₂ := p₁.reverse.append (SimpleGraph.Walk.cons hst p₂)
    have hqpath : q.IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      have hsupp : q.support = p₁.reverse.support ++ p₂.support := by
        simp [q, SimpleGraph.Walk.support_append]
      rw [hsupp, List.nodup_append]
      refine ⟨hp₁.reverse.support_nodup, hp₂.support_nodup, ?_⟩
      intro a ha b hb heq
      subst heq
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha
      have ha1 : a ∈ Side s t := ⟨p₁.takeUntil a ha, hp₁.takeUntil ha,
        fun h => ht₁ (SimpleGraph.Walk.support_takeUntil_subset_support p₁ ha h)⟩
      have ha2 : a ∈ Side t s := ⟨p₂.takeUntil a hb, hp₂.takeUntil hb,
        fun h => hs₂ (SimpleGraph.Walk.support_takeUntil_subset_support p₂ hb h)⟩
      exact hdisj a ⟨ha1, ha2⟩
    refine ⟨q, hqpath, ?_, ?_⟩
    · have hsupp : q.support = p₁.reverse.support ++ p₂.support := by
        simp [q, SimpleGraph.Walk.support_append]
      rw [hsupp]
      exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support p₁.reverse)
    · have hsupp : q.support = p₁.reverse.support ++ p₂.support := by
        simp [q, SimpleGraph.Walk.support_append]
      rw [hsupp]
      exact List.mem_append_right _ (SimpleGraph.Walk.start_mem_support p₂)
  exact ⟨hself, hdisj, hcov, hpath⟩

private lemma tree_orientation_exists_sink {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : SimpleGraph ι} (hT : T.IsTree) (Dir : ι → ι → Prop)
    (hsub : ∀ a b, Dir a b → T.Adj a b)
    (hasym : ∀ a b, Dir a b → ¬ Dir b a) :
    ∃ t₀ : ι, ∀ s : ι, ¬ Dir t₀ s := by
  classical
  -- Look at all nonempty Nodup directed chains; max length exists since length ≤ |ι|
  have hlen_bound : ∀ p : List ι, p.Nodup → p.length ≤ Fintype.card ι := fun p hnd => by
    have := List.Nodup.length_le_card hnd
    exact this
  let P : ℕ → Prop := fun n => ∃ p : List ι, p ≠ [] ∧ p.Nodup ∧ p.IsChain Dir ∧ p.length = n
  have hP1 : P 1 := by
    obtain ⟨t⟩ := hT.connected.nonempty
    exact ⟨[t], List.cons_ne_nil _ _, List.nodup_singleton t, List.isChain_singleton t, rfl⟩
  have hPbd : ∀ n, P n → n ≤ Fintype.card ι := by
    rintro n ⟨p, _, hnd, _, rfl⟩; exact hlen_bound p hnd
  let S : Finset ℕ := (Finset.range (Fintype.card ι + 1)).filter P
  have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hPbd 1 hP1)), hP1⟩⟩
  let m := S.max' hSne
  have hmP : P m := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  obtain ⟨p, hpne, hpnd, hpch, hplen⟩ := hmP
  let t₀ := p.getLast hpne
  refine ⟨t₀, fun s hs => ?_⟩
  have hsn : s ∉ p := by
    intro hsp
    obtain ⟨l₁, l₂, hp_eq⟩ := List.append_of_mem hsp
    have ht0_last : p.getLast? = some t₀ := List.getLast?_eq_some_getLast hpne
    cases l₂ with
    | nil =>
      rw [hp_eq, List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil s []),
        List.getLast?_singleton] at ht0_last
      have : s = t₀ := Option.some.inj ht0_last
      exact (hsub t₀ s hs).ne this.symm
    | cons b bs =>
      have hsub_ch : (s :: b :: bs).IsChain Dir := by
        rw [hp_eq] at hpch
        exact (isChain_append_iff.mp hpch).2.1
      have hsub_nd : (s :: b :: bs).Nodup := by
        rw [hp_eq, List.nodup_append] at hpnd
        exact hpnd.2.1
      have hsub_last : (s :: b :: bs).getLast? = some t₀ := by
        rw [hp_eq, List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil s (b :: bs))] at ht0_last
        exact ht0_last
      cases bs with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hsub_last
        subst hsub_last
        exact hasym s t₀ (List.isChain_cons_cons.mp hsub_ch).1 hs
      | cons c cs =>
        -- Convert s :: b :: c :: cs to a T.Walk s t₀ of length ≥ 2, contradicting uniqueness with edge s-t₀!
        have hTch : (s :: b :: c :: cs).IsChain T.Adj := hsub_ch.imp hsub
        have build_walk : ∀ (l : List ι) (u v : ι),
            l ≠ [] → l.Nodup → l.IsChain T.Adj → l.head? = some u → l.getLast? = some v →
            ∃ w : T.Walk u v, w.IsPath ∧ w.support = l := by
          intro l
          induction l with
          | nil => intro _ _ h; exact absurd rfl h
          | cons a as ihl =>
            intro u v _ hnd hch hhd hlt
            simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            cases as with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlt; subst hlt
              exact ⟨.nil, .nil, rfl⟩
            | cons d ds =>
              have h1 := List.isChain_cons_cons.mp hch
              have hnd' := List.nodup_cons.mp hnd
              obtain ⟨w, hw, hwsupp⟩ := ihl d v (List.cons_ne_nil _ _) hnd'.2 h1.2 rfl
                (by simpa using hlt)
              refine ⟨SimpleGraph.Walk.cons h1.1 w,
                SimpleGraph.Walk.IsPath.cons hw (hwsupp ▸ hnd'.1),
                by simp [hwsupp]⟩
        obtain ⟨w, hw, hwsupp⟩ := build_walk (s :: b :: c :: cs) s t₀
          (List.cons_ne_nil _ _) hsub_nd hTch rfl hsub_last
        let w1 : T.Walk s t₀ := SimpleGraph.Walk.cons (hsub t₀ s hs).symm .nil
        have hw1 : w1.IsPath := SimpleGraph.Walk.IsPath.cons .nil (by simp [(hsub t₀ s hs).ne.symm])
        have hweq : w = w1 := (hT.existsUnique_path s t₀).unique hw hw1
        have hsupp_eq : w.support = w1.support := congrArg SimpleGraph.Walk.support hweq
        rw [hwsupp] at hsupp_eq
        have hlen_eq := congrArg List.length hsupp_eq
        simp [w1] at hlen_eq
  -- Append s to p to contradict maximality of m
  let p' := p ++ [s]
  have hp'nd : p'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hpnd, List.nodup_singleton s, ?_⟩
    intro a ha b hb heq
    simp only [List.mem_singleton] at hb
    subst hb; subst heq; exact hsn ha
  have hp'ch : p'.IsChain Dir := by
    rw [isChain_append_iff]
    refine ⟨hpch, List.isChain_singleton s, ?_⟩
    intro a ha b hb
    rw [List.getLast?_eq_some_getLast hpne] at ha
    simp only [Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
    subst ha; subst hb; exact hs
  have hPm1 : P (m + 1) := ⟨p', by simp [p'], hp'nd, hp'ch, by simp [p', hplen]⟩
  have hmemS : m + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hPbd (m + 1) hPm1)), hPm1⟩
  have hle := Finset.le_max' S (m + 1) hmemS
  omega

private lemma small_td_no_haven2 (G : SimpleGraph V) (k : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (td : TreeDecompOn G Finset.univ ι)
    (hsmall : ∀ t : ι, (td.bag t).card < k)
    {β : Finset V → Set V} (hβ : IsHaven2 G k β) : False := by
  classical
  let Side : ι → ι → Set ι := fun a b => {u | ∃ p : td.T.Walk a u, p.IsPath ∧ b ∉ p.support}
  let U : ι → ι → Set V := fun a b => {v | ∃ u ∈ Side a b, v ∈ td.bag u}
  have hU_inter : ∀ {s t : ι}, td.T.Adj s t → ∀ v, v ∈ U s t → v ∈ U t s →
      v ∈ td.bag s ∩ td.bag t := by
    intro s t hst v ⟨u₁, hu₁, hv1⟩ ⟨u₂, hu₂, hv2⟩
    obtain ⟨_, _, _, hpath⟩ := tree_side_properties td.isTree hst
    obtain ⟨p, hp, hs, ht⟩ := hpath u₁ hu₁ u₂ hu₂
    exact Finset.mem_inter.mpr ⟨td.running v p hp hs hv1 hv2, td.running v p hp ht hv1 hv2⟩
  have hU_closed : ∀ {s t : ι}, td.T.Adj s t → ∀ {v w : V}, G.Adj v w →
      v ∈ U s t → v ∉ td.bag s ∩ td.bag t → w ∈ U s t := by
    intro s t hst v w hadj hvU hvnotX
    obtain ⟨r, hvr, hwr⟩ := td.cover_edge v (Finset.mem_univ _) w (Finset.mem_univ _) hadj
    obtain ⟨_, _, hcov, _⟩ := tree_side_properties td.isTree hst
    rcases hcov r with hr1 | hr2
    · exact ⟨r, hr1, hwr⟩
    · exact absurd (hU_inter hst v hvU ⟨r, hr2, hvr⟩) hvnotX
  -- For every edge s ~ t, β(bag s ∩ bag t) lies wholly in U s t or wholly in U t s (exclusively)
  have hβ_side : ∀ {s t : ι}, td.T.Adj s t →
      (β (td.bag s ∩ td.bag t) ⊆ U s t ∨ β (td.bag s ∩ td.bag t) ⊆ U t s) ∧
      ¬ (β (td.bag s ∩ td.bag t) ⊆ U s t ∧ β (td.bag s ∩ td.bag t) ⊆ U t s) := by
    intro s t hst
    let Xe := td.bag s ∩ td.bag t
    have hXe_lt : Xe.card < k := lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) (hsmall s)
    have hcomp : IsComponentOf G Xe (β Xe) := hβ.1 Xe hXe_lt
    obtain ⟨c, hc⟩ := isComponentOf_nonempty hcomp
    have h_prop : ∀ a b : ι, td.T.Adj a b → (∀ x, x ∈ td.bag a ∩ td.bag b ↔ x ∈ Xe) →
        c ∈ U a b → β Xe ⊆ U a b := by
      intro a b hab hXe_eq hcU v hv
      obtain ⟨c0, hc0X, hCeq⟩ := hcomp
      have hc' : c ∈ {v | ∃ hv : v ∉ Xe, (G.induce {x | x ∉ Xe}).Reachable ⟨c0, hc0X⟩ ⟨v, hv⟩} :=
        hCeq ▸ hc
      have hv' : v ∈ {v | ∃ hv : v ∉ Xe, (G.induce {x | x ∉ Xe}).Reachable ⟨c0, hc0X⟩ ⟨v, hv⟩} :=
        hCeq ▸ hv
      obtain ⟨hcX, hrc⟩ := hc'
      obtain ⟨hvX, hrv⟩ := hv'
      have hreach : (G.induce {x | x ∉ Xe}).Reachable ⟨c, hcX⟩ ⟨v, hvX⟩ := hrc.symm.trans hrv
      obtain ⟨p, hp, hhead, hlast, hsub⟩ := (reachable_induce_iff_isGWalk hcX hvX).mp hreach
      -- Walk along p preserving membership in U a b
      clear hreach hrc hrv hCeq hc hv hc0X hXe_lt
      induction p generalizing c with
      | nil => exact absurd rfl hp.1
      | cons x xs ihp =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          exact hcU
        | cons y ys =>
          have h1 := List.isChain_cons_cons.mp hp.2
          have hyX : y ∉ Xe := hsub y (List.mem_cons_of_mem _ List.mem_cons_self)
          have hyU : y ∈ U a b := hU_closed hab h1.1 hcU (fun h => hcX ((hXe_eq x).mp h))
          exact ihp y hyU hyX ⟨List.cons_ne_nil _ _, h1.2⟩ rfl
            (by simp [List.getLast?_cons_cons] at hlast; exact hlast)
            (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
    constructor
    · obtain ⟨r, hcr⟩ := td.cover_vert c (Finset.mem_univ c)
      obtain ⟨_, _, hcov, _⟩ := tree_side_properties td.isTree hst
      rcases hcov r with hr1 | hr2
      · exact Or.inl (h_prop s t hst (fun _ => Iff.rfl) ⟨r, hr1, hcr⟩)
      · exact Or.inr (h_prop t s hst.symm (fun x => by simp [Xe, Finset.inter_comm]) ⟨r, hr2, hcr⟩)
    · rintro ⟨h1, h2⟩
      exact isComponentOf_disjoint hcomp c hc (hU_inter hst c (h1 hc) (h2 hc))
  let Dir : ι → ι → Prop := fun s t => td.T.Adj s t ∧ β (td.bag s ∩ td.bag t) ⊆ U t s
  have hDir_asym : ∀ a b, Dir a b → ¬ Dir b a := by
    intro a b ⟨hab, h1⟩ ⟨_, h2⟩
    rw [Finset.inter_comm] at h2
    exact (hβ_side hab).2 ⟨h2, h1⟩
  obtain ⟨t₀, hsink⟩ := tree_orientation_exists_sink td.isTree Dir (fun _ _ h => h.1) hDir_asym
  have hcomp0 : IsComponentOf G (td.bag t₀) (β (td.bag t₀)) := hβ.1 (td.bag t₀) (hsmall t₀)
  obtain ⟨v, hv⟩ := isComponentOf_nonempty hcomp0
  have hv_not0 : v ∉ td.bag t₀ := isComponentOf_disjoint hcomp0 v hv
  obtain ⟨u, hvu⟩ := td.cover_vert v (Finset.mem_univ v)
  have hu_ne : u ≠ t₀ := fun h => hv_not0 (h ▸ hvu)
  obtain ⟨p, hp, _⟩ := td.isTree.existsUnique_path t₀ u
  cases p with
  | nil => exact absurd rfl hu_ne
  | @cons _ s _ hts p' =>
    have hp'_path : p'.IsPath := hp.of_cons
    have ht0_not : t₀ ∉ p'.support := (List.nodup_cons.mp hp.support_nodup).1
    have hu_side : u ∈ Side s t₀ := ⟨p', hp'_path, ht0_not⟩
    have hv_Ust : v ∈ U s t₀ := ⟨u, hu_side, hvu⟩
    -- Since t₀ is a sink, ¬ Dir t₀ s, so β(bag t₀ ∩ bag s) ⊆ U t₀ s
    have hβ_in_Ut0 : β (td.bag t₀ ∩ td.bag s) ⊆ U t₀ s := by
      rcases (hβ_side hts).1 with h1 | h2
      · exact h1
      · exact absurd ⟨hts, h2⟩ (hsink s)
    -- By Type 2 haven monotonicity, β(bag t₀) ⊆ β(bag t₀ ∩ bag s)
    have hv_mono : v ∈ β (td.bag t₀ ∩ td.bag s) :=
      hβ.2 (td.bag t₀ ∩ td.bag s) (td.bag t₀) Finset.inter_subset_left (hsmall t₀) hv
    have hv_Ut0 : v ∈ U t₀ s := hβ_in_Ut0 hv_mono
    have hv_inter := hU_inter hts v hv_Ut0 hv_Ust
    exact hv_not0 (Finset.mem_inter.mp hv_inter).1

end HavenObstruction

end OMA.P_mo_501609

/-- A finite graph with a type 2 haven of order `k` also has a type 1 haven of order `k`. -/
theorem OMA.solution : type_of% @OMA.S_mo_501609.main := by
  intro V _ _ G k ⟨β, hβ⟩
  cases k with
  | zero =>
    exact ⟨fun _ => ∅, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k' =>
    by_cases hbr : ∃ ℬ : Finset (Finset V),
        OMA.P_mo_501609.IsBramble G ℬ ∧ OMA.P_mo_501609.BrambleOrderGe G ℬ (k' + 1)
    · obtain ⟨ℬ, hB, hord⟩ := hbr
      exact OMA.P_mo_501609.bramble_to_haven1 hB hord
    · push Not at hbr
      obtain ⟨ι, _, _, td, hsmall⟩ :=
        OMA.P_mo_501609.no_bramble_implies_small_td G (k' + 1) (Nat.succ_pos k') hbr
      exact False.elim (OMA.P_mo_501609.small_td_no_haven2 G (k' + 1) td hsmall hβ)

