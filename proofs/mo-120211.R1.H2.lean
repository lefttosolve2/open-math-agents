import OMAReductions.R_mo_120211_R1

-- Step mo-120211.R1.H2: hypothesis H2 of reduction mo-120211.R1
-- Credit: @josephabickel

namespace MO120211H2

open Set Function OMA.S_mo_120211
open scoped Classical

abbrev IsSub {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
    (∀ e, (P e).IsChain G.Adj ∧ (P e).Nodup ∧ (P e).head? = some (φ e.1.1) ∧ (P e).getLast? = some (φ e.1.2)) ∧
    (∀ e, ∀ v ∈ (P e).tail.dropLast, v ∉ range φ) ∧
    ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (P e₁).tail.dropLast.toFinset (P e₂).tail.dropLast.toFinset

abbrev K5 : SimpleGraph (Fin 5) := ⊤
abbrev K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun u v : Fin 6 => u.1 < 3 ∧ 3 ≤ v.1
abbrev NoK {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := ¬ (IsSub K5 G ∨ IsSub K33 G)

abbrev intern {α : Type*} (L : List α) : List α := L.tail.dropLast

def IsPath {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (L : List (Fin n)) : Prop :=
  L.IsChain G.Adj ∧ L.Nodup ∧ L.head? = some u ∧ L.getLast? = some v

/-! ### Section 1: Elementary list / path decomposition lemmas -/

private def headOr {α : Type*} (d : α) : List α → α
  | [] => d
  | a :: _ => a

private lemma intern_cons_append_singleton {α : Type*} (u v : α) (M : List α) :
    intern (u :: (M ++ [v])) = M := by
  simp [intern, List.dropLast_append_of_ne_nil]

private lemma getLast?_cons_append_singleton {α : Type*} (u v : α) (M : List α) :
    (u :: (M ++ [v])).getLast? = some v := by
  rw [List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil M (List.cons_ne_nil v []))]
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])]
  rfl

private lemma path_decomp {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} {L : List (Fin n)}
    (hP : IsPath G u v L) (huv : u ≠ v) :
    L = u :: (intern L ++ [v]) := by
  rcases hP with ⟨_, _, hhd, hlast⟩
  cases L with
  | nil => simp at hhd
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact (huv hlast).elim
    | cons b t =>
      have hne : (b :: t) ≠ [] := List.cons_ne_nil b t
      have hlast' : (b :: t).getLast hne = v := by
        rw [List.getLast?_cons_cons] at hlast
        have h1 := List.getLast?_eq_some_getLast hne
        rw [h1] at hlast
        exact Option.some.inj hlast
      have heq := List.dropLast_append_getLast hne
      rw [hlast'] at heq
      simp only [intern, List.tail_cons]
      rw [heq]

private lemma mem_of_mem_intern {α : Type*} {L : List α} {x : α} (hx : x ∈ intern L) : x ∈ L :=
  List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)

private lemma path_pair {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (hadj : G.Adj u v) :
    IsPath G u v [u, v] := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton v⟩
  · simp [hadj.ne]

private lemma isChain_reverse_flip {α : Type*} {R : α → α → Prop} :
    ∀ {L : List α}, L.IsChain R → L.reverse.IsChain (fun x y => R y x) := by
  intro L hL
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      rw [List.isChain_cons_cons] at hL
      have ht := ih hL.2
      rw [List.reverse_cons, List.isChain_append]
      refine ⟨ht, List.isChain_singleton a, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have hlast : (b :: s).reverse.getLast? = some b := by
        rw [List.getLast?_reverse, List.head?_cons]
      rw [hlast, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact hL.1

private lemma isChain_reverse_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {L : List α} (hL : L.IsChain R) : L.reverse.IsChain R :=
  (isChain_reverse_flip hL).imp fun _ _ h => hsym _ _ h

private lemma path_reverse {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} {L : List (Fin n)}
    (hP : IsPath G u v L) : IsPath G v u L.reverse := by
  refine ⟨isChain_reverse_symm (fun _ _ h => h.symm) hP.1, List.nodup_reverse.mpr hP.2.1, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hP.2.2.2
  · rw [List.getLast?_reverse]; exact hP.2.2.1

private lemma intern_reverse_mem {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} {L : List (Fin n)}
    (hP : IsPath G u v L) (huv : u ≠ v) (w : Fin n) :
    w ∈ intern L.reverse ↔ w ∈ intern L := by
  have hd := path_decomp hP huv
  conv_lhs => rw [hd]
  have hrev : (u :: (intern L ++ [v])).reverse = v :: ((intern L).reverse ++ [u]) := by
    simp [List.reverse_append]
  rw [hrev, intern_cons_append_singleton, List.mem_reverse]

private lemma isChain_map_of_imp {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} : ∀ {L : List α}, L.IsChain R →
    (∀ a b, a ∈ L → b ∈ L → R a b → S (f a) (f b)) → (L.map f).IsChain S := by
  intro L hL hmap
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      rw [List.isChain_cons_cons] at hL
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      refine ⟨hmap a b (by simp) (by simp) hL.1, ?_⟩
      exact ih hL.2 fun x y hx hy hxy => hmap x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hxy

private lemma isChain_glue {α : Type*} {R : α → α → Prop} {u w v : α} {M₁ M₂ : List α}
    (h1 : (u :: (M₁ ++ [w])).IsChain R) (h2 : (w :: (M₂ ++ [v])).IsChain R) :
    (u :: ((M₁ ++ w :: M₂) ++ [v])).IsChain R := by
  have heq : u :: ((M₁ ++ w :: M₂) ++ [v]) = (u :: M₁) ++ (w :: (M₂ ++ [v])) := by
    simp [List.append_assoc]
  rw [heq, List.isChain_append]
  refine ⟨?_, h2, ?_⟩
  · have h1' : ((u :: M₁) ++ [w]).IsChain R := by simpa using h1
    exact (List.isChain_append.mp h1').1
  · intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have h1' : ((u :: M₁) ++ [w]).IsChain R := by simpa using h1
    exact (List.isChain_append.mp h1').2.2 x hx w (by simp)

private lemma isChain_head_of_cons_append {α : Type*} {R : α → α → Prop} {u v : α} {M : List α}
    (h : (u :: (M ++ [v])).IsChain R) :
    match M with
    | [] => R u v
    | a :: t => R u a ∧ (a :: (t ++ [v])).IsChain R := by
  cases M with
  | nil => exact (List.isChain_cons_cons.mp h).1
  | cons a t => exact List.isChain_cons_cons.mp h

private lemma isChain_last_of_cons_append {α : Type*} {R : α → α → Prop} {u v : α} {M : List α}
    (h : (u :: (M ++ [v])).IsChain R) :
    match M.reverse with
    | [] => R u v
    | b :: _ => R b v := by
  have hr : ((u :: (M ++ [v])).reverse).IsChain (fun x y => R y x) :=
    isChain_reverse_flip h
  have hrev : (u :: (M ++ [v])).reverse = v :: (M.reverse ++ [u]) := by
    simp [List.reverse_append]
  rw [hrev] at hr
  cases hm : M.reverse with
  | nil =>
    rw [hm] at hr
    exact (List.isChain_cons_cons.mp hr).1
  | cons b t =>
    rw [hm] at hr
    exact (List.isChain_cons_cons.mp hr).1

private lemma isChain_replace_head {α : Type*} {R : α → α → Prop} {u p v : α} {M : List α}
    (h : (u :: (M ++ [v])).IsChain R)
    (hnext : match M with | [] => R p v | a :: _ => R p a) :
    (p :: (M ++ [v])).IsChain R := by
  cases M with
  | nil => exact List.isChain_cons_cons.mpr ⟨hnext, List.isChain_singleton v⟩
  | cons a t =>
    have h1 := List.isChain_cons_cons.mp h
    exact List.isChain_cons_cons.mpr ⟨hnext, h1.2⟩

private lemma isChain_replace_last {α : Type*} {R : α → α → Prop} {u v p : α} {M : List α}
    (h : (u :: (M ++ [v])).IsChain R)
    (hprev : match M.reverse with | [] => R u p | b :: _ => R b p) :
    (u :: (M ++ [p])).IsChain R := by
  have hr : (u :: (M ++ [v])).reverse.IsChain (fun x y => R y x) :=
    isChain_reverse_flip h
  have hrev1 : (u :: (M ++ [v])).reverse = v :: (M.reverse ++ [u]) := by
    simp [List.reverse_append]
  rw [hrev1] at hr
  have hr' : (p :: (M.reverse ++ [u])).IsChain (fun x y => R y x) := by
    cases hm : M.reverse with
    | nil =>
      rw [hm] at hprev
      exact List.isChain_cons_cons.mpr ⟨hprev, List.isChain_singleton u⟩
    | cons b t =>
      rw [hm] at hr hprev
      exact List.isChain_cons_cons.mpr ⟨hprev, (List.isChain_cons_cons.mp hr).2⟩
  have hrr := isChain_reverse_flip hr'
  have hrev2 : (p :: (M.reverse ++ [u])).reverse = u :: (M ++ [p]) := by
    simp [List.reverse_append]
  rwa [hrev2] at hrr

private lemma isChain_split_mid {α : Type*} {R : α → α → Prop} {u v z : α} {M₁ M₂ : List α}
    (h : (u :: ((M₁ ++ z :: M₂) ++ [v])).IsChain R) :
    (u :: (M₁ ++ [z])).IsChain R ∧ (z :: (M₂ ++ [v])).IsChain R := by
  have heq : u :: ((M₁ ++ z :: M₂) ++ [v]) = (u :: M₁) ++ (z :: (M₂ ++ [v])) := by
    simp [List.append_assoc]
  rw [heq, List.isChain_append] at h
  refine ⟨?_, h.2.1⟩
  have heq2 : u :: (M₁ ++ [z]) = (u :: M₁) ++ [z] := by simp
  rw [heq2, List.isChain_append]
  refine ⟨h.1, List.isChain_singleton z, ?_⟩
  intro x hx y hy
  simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
  subst hy
  exact h.2.2 x hx z (by simp)

/-! ### Section 2: Part 1 — Transitivity of `IsSub` -/

private def edgeOf {m : ℕ} {H : SimpleGraph (Fin m)} (a b : Fin m) (h : H.Adj a b) : Edge H :=
  if hlt : a < b then ⟨(a, b), hlt, h⟩
  else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) h.ne.symm, h.symm⟩

private lemma edgeOf_eq_iff {m : ℕ} {H : SimpleGraph (Fin m)}
    {a b c d : Fin m} (h1 : H.Adj a b) (h2 : H.Adj c d) :
    edgeOf a b h1 = edgeOf c d h2 ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro heq
    unfold edgeOf at heq
    split_ifs at heq with hlt1 hlt2 hlt2
    · have := congrArg Subtype.val heq; simp only [Prod.mk.injEq] at this; exact Or.inl this
    · have := congrArg Subtype.val heq; simp only [Prod.mk.injEq] at this; exact Or.inr ⟨this.1, this.2⟩
    · have := congrArg Subtype.val heq; simp only [Prod.mk.injEq] at this; exact Or.inr ⟨this.2, this.1⟩
    · have := congrArg Subtype.val heq; simp only [Prod.mk.injEq] at this; exact Or.inl ⟨this.2, this.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · unfold edgeOf
      split_ifs with hlt1 hlt2 hlt2
      · exact (lt_asymm hlt1 hlt2).elim
      · rfl
      · rfl
      · exact (h1.ne (le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1))).elim

private def dirPath {m n : ℕ} {H : SimpleGraph (Fin m)}
    (P : Edge H → List (Fin n)) (a b : Fin m) (h : H.Adj a b) : List (Fin n) :=
  if hlt : a < b then P ⟨(a, b), hlt, h⟩
  else (P ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) h.ne.symm, h.symm⟩).reverse

private lemma dirPath_isPath {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n))
    (hP : ∀ e, IsPath G (φ e.1.1) (φ e.1.2) (P e))
    (a b : Fin m) (h : H.Adj a b) :
    IsPath G (φ a) (φ b) (dirPath P a b h) := by
  unfold dirPath
  split_ifs with hlt
  · exact hP ⟨(a, b), hlt, h⟩
  · exact path_reverse (hP ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) h.ne.symm, h.symm⟩)

private lemma dirPath_intern_mem {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n))
    (hP : ∀ e, IsPath G (φ e.1.1) (φ e.1.2) (P e))
    (a b : Fin m) (h : H.Adj a b) (w : Fin n) :
    w ∈ intern (dirPath P a b h) ↔ w ∈ intern (P (edgeOf a b h)) := by
  unfold dirPath edgeOf
  split_ifs with hlt
  · rfl
  · exact intern_reverse_mem (hP ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) h.ne.symm, h.symm⟩)
      (fun heq => h.ne (φ.injective heq).symm) w

/-- Consecutive unordered edges along a list `Q` that is an `H`-chain. -/
private def usedEdges {m : ℕ} {H : SimpleGraph (Fin m)} :
    ∀ (Q : List (Fin m)), Q.IsChain H.Adj → Finset (Edge H)
  | [], _ => ∅
  | [_], _ => ∅
  | a :: b :: t, hch =>
    insert (edgeOf a b (List.isChain_cons_cons.mp hch).1)
      (usedEdges (b :: t) (List.isChain_cons_cons.mp hch).2)

private lemma mem_usedEdges_endpoints {m : ℕ} {H : SimpleGraph (Fin m)}
    {Q : List (Fin m)} (hch : Q.IsChain H.Adj) {e : Edge H} (he : e ∈ usedEdges Q hch) :
    e.1.1 ∈ Q ∧ e.1.2 ∈ Q := by
  induction Q with
  | nil => simp [usedEdges] at he
  | cons a t ih =>
    cases t with
    | nil => simp [usedEdges] at he
    | cons b s =>
      simp only [usedEdges, Finset.mem_insert] at he
      rcases he with rfl | he'
      · unfold edgeOf
        split_ifs <;> simp
      · obtain ⟨h1, h2⟩ := ih (List.isChain_cons_cons.mp hch).2 he'
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

private lemma not_mem_usedEdges_of_not_mem {m : ℕ} {H : SimpleGraph (Fin m)}
    {Q : List (Fin m)} (hch : Q.IsChain H.Adj) {a b : Fin m} (hab : H.Adj a b)
    (ha : a ∉ Q) : edgeOf a b hab ∉ usedEdges Q hch := by
  intro he
  obtain ⟨h1, h2⟩ := mem_usedEdges_endpoints hch he
  unfold edgeOf at h1 h2
  split_ifs at h1 h2
  · exact ha h1
  · exact ha h2

private def expandChain {m n : ℕ} {H : SimpleGraph (Fin m)}
    (P : Edge H → List (Fin n)) :
    ∀ (Q : List (Fin m)), Q.IsChain H.Adj → List (Fin n)
  | [], _ => []
  | [_], _ => []
  | [a, b], hch => dirPath P a b (List.isChain_cons_cons.mp hch).1
  | a :: b :: c :: t, hch =>
    (dirPath P a b (List.isChain_cons_cons.mp hch).1).dropLast ++
      expandChain P (b :: c :: t) (List.isChain_cons_cons.mp hch).2

private lemma expandChain_props {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n))
    (hP : ∀ e, IsPath G (φ e.1.1) (φ e.1.2) (P e))
    (hInt : ∀ e, ∀ v ∈ intern (P e), v ∉ range φ)
    (hDisj : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (intern (P e₁)).toFinset (intern (P e₂)).toFinset) :
    ∀ (Q : List (Fin m)) (hch : Q.IsChain H.Adj) (hnd : Q.Nodup) (u v : Fin m)
      (hhd : Q.head? = some u) (hlast : Q.getLast? = some v) (huv : u ≠ v),
      IsPath G (φ u) (φ v) (expandChain P Q hch) ∧
      ∀ w, w ∈ intern (expandChain P Q hch) ↔
        (∃ x ∈ intern Q, w = φ x) ∨ (∃ e ∈ usedEdges Q hch, w ∈ intern (P e)) := by
  intro Q
  induction Q with
  | nil => intro _ _ _ _ hhd; simp at hhd
  | cons a t ih =>
    intro hch hnd u v hhd hlast huv
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact (huv hlast).elim
    | cons b s =>
      cases s with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        have hab := (List.isChain_cons_cons.mp hch).1
        refine ⟨dirPath_isPath φ P hP a b hab, ?_⟩
        intro w
        simp only [expandChain, intern, List.tail_cons, List.dropLast_singleton, List.not_mem_nil,
          false_and, exists_false, false_or, usedEdges, Finset.mem_insert, Finset.notMem_empty,
          or_false, exists_eq_left]
        exact dirPath_intern_mem φ P hP a b hab w
      | cons c rest =>
        have hch1 : H.Adj a b := (List.isChain_cons_cons.mp hch).1
        have hch2 : (b :: c :: rest).IsChain H.Adj := (List.isChain_cons_cons.mp hch).2
        have hnd' := List.nodup_cons.mp hnd
        have ha_not : a ∉ (b :: c :: rest) := hnd'.1
        have hnd2 : (b :: c :: rest).Nodup := hnd'.2
        have hlast2 : (b :: c :: rest).getLast? = some v := by
          simpa using hlast
        have hbv : b ≠ v := by
          intro hbv_eq; subst hbv_eq
          have hv_mem : b ∈ (c :: rest) := by
            have := List.mem_of_getLast? (show (c :: rest).getLast? = some b by simpa using hlast2)
            exact this
          exact (List.nodup_cons.mp hnd2).1 hv_mem
        obtain ⟨hP2, hInt2⟩ := ih hch2 hnd2 b v rfl hlast2 hbv
        have hP1 := dirPath_isPath φ P hP a b hch1
        have hd1 := path_decomp hP1 (fun heq => hch1.ne (φ.injective heq))
        have hd2 := path_decomp hP2 (fun heq => hbv (φ.injective heq))
        set M₁ := intern (dirPath P a b hch1)
        set M₂ := intern (expandChain P (b :: c :: rest) hch2)
        have hexp : expandChain P (a :: b :: c :: rest) hch =
            φ a :: ((M₁ ++ φ b :: M₂) ++ [φ v]) := by
          simp only [expandChain]
          have hdl : (φ a :: (M₁ ++ [φ b])).dropLast = φ a :: M₁ := by
            rw [List.dropLast_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil M₁ (List.cons_ne_nil _ []))]
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ [])]
            simp
          rw [hd1, hd2, hdl]
          simp [List.append_assoc]
        have hM1_iff : ∀ w, w ∈ M₁ ↔ w ∈ intern (P (edgeOf a b hch1)) :=
          dirPath_intern_mem φ P hP a b hch1
        have hM1_not_range : ∀ w ∈ M₁, w ∉ range φ := fun w hw =>
          hInt (edgeOf a b hch1) w ((hM1_iff w).mp hw)
        have hM1_disj_M2 : ∀ w, w ∈ M₁ → w ∉ M₂ := by
          intro w hw1 hw2
          rcases (hInt2 w).mp hw2 with ⟨x, _, rfl⟩ | ⟨e, he, hwe⟩
          · exact hM1_not_range (φ x) hw1 ⟨x, rfl⟩
          · have hne : edgeOf a b hch1 ≠ e := fun heq =>
              not_mem_usedEdges_of_not_mem hch2 hch1 ha_not (heq ▸ he)
            exact Finset.disjoint_left.mp (hDisj _ _ hne)
              (List.mem_toFinset.mpr ((hM1_iff w).mp hw1))
              (List.mem_toFinset.mpr hwe)
        have ha_not_M2 : φ a ∉ M₂ := by
          intro hmem
          rcases (hInt2 (φ a)).mp hmem with ⟨x, hx, hax⟩ | ⟨e, _, hwe⟩
          · have := φ.injective hax; subst this
            exact ha_not (mem_of_mem_intern hx)
          · exact hInt e (φ a) hwe ⟨a, rfl⟩
        have hchain : (expandChain P (a :: b :: c :: rest) hch).IsChain G.Adj := by
          rw [hexp]
          exact isChain_glue (hd1 ▸ hP1.1) (hd2 ▸ hP2.1)
        have hnodup : (expandChain P (a :: b :: c :: rest) hch).Nodup := by
          rw [hexp]
          have hnd1 := hd1 ▸ hP1.2.1
          have hnd2' := hd2 ▸ hP2.2.1
          rw [List.nodup_cons] at hnd1 hnd2'
          have hM1_nd : M₁.Nodup := (List.nodup_append.mp hnd1.2).1
          have hM2_nd : M₂.Nodup := (List.nodup_append.mp hnd2'.2).1
          have hv_not_M2 : φ v ∉ M₂ := fun hvM2 =>
            (List.nodup_append.mp hnd2'.2).2.2 (φ v) hvM2 (φ v) (by simp) rfl
          have hb_not_M2 : φ b ∉ M₂ := fun hbM2 => hnd2'.1 (List.mem_append_left _ hbM2)
          have ha_ne_b : φ a ≠ φ b := fun h => hch1.ne (φ.injective h)
          have ha_ne_v : φ a ≠ φ v := fun h => huv (φ.injective h)
          have hb_ne_v : φ b ≠ φ v := fun h => hbv (φ.injective h)
          rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
            refine ⟨⟨?_, ha_ne_b, ha_not_M2⟩, ha_ne_v⟩
            intro hmem; exact hM1_not_range (φ a) hmem ⟨a, rfl⟩
          · rw [List.nodup_append]
            refine ⟨?_, List.nodup_singleton _, ?_⟩
            · rw [List.nodup_append]
              refine ⟨hM1_nd, List.nodup_cons.mpr ⟨hb_not_M2, hM2_nd⟩, ?_⟩
              intro x hx y hy hxy; subst hxy
              rcases List.mem_cons.mp hy with rfl | hx2
              · exact hM1_not_range (φ b) hx ⟨b, rfl⟩
              · exact hM1_disj_M2 x hx hx2
            · intro x hx y hy hxy
              rw [List.mem_singleton] at hy; subst hy; subst hxy
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact hM1_not_range (φ v) hx1 ⟨v, rfl⟩
              · rcases List.mem_cons.mp hx2 with hbv' | hv2
                · exact hb_ne_v hbv'.symm
                · exact hv_not_M2 hv2
        have hIsPath : IsPath G (φ a) (φ v) (expandChain P (a :: b :: c :: rest) hch) := by
          refine ⟨hchain, hnodup, ?_, ?_⟩
          · rw [hexp]; rfl
          · rw [hexp]; exact getLast?_cons_append_singleton _ _ _
        refine ⟨hIsPath, ?_⟩
        intro w
        rw [hexp, intern_cons_append_singleton]
        have hintern_Q : intern (a :: b :: c :: rest) = b :: intern (b :: c :: rest) := by
          simp only [intern, List.tail_cons]
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c rest)]
        constructor
        · intro hw
          rcases List.mem_append.mp hw with hw1 | hw2
          · exact Or.inr ⟨edgeOf a b hch1, by rw [usedEdges]; exact Finset.mem_insert_self _ _, (hM1_iff w).mp hw1⟩
          · rcases List.mem_cons.mp hw2 with rfl | hw2'
            · exact Or.inl ⟨b, by rw [hintern_Q]; simp, rfl⟩
            · rcases (hInt2 w).mp hw2' with ⟨x, hx, rfl⟩ | ⟨e, he, hwe⟩
              · exact Or.inl ⟨x, by rw [hintern_Q]; exact List.mem_cons_of_mem b hx, rfl⟩
              · exact Or.inr ⟨e, by rw [usedEdges]; exact Finset.mem_insert_of_mem he, hwe⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨e, he, hwe⟩)
          · rw [hintern_Q, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact List.mem_append_right _ (List.mem_cons_self)
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ ((hInt2 (φ x)).mpr (Or.inl ⟨x, hx', rfl⟩)))
          · rw [usedEdges, Finset.mem_insert] at he
            rcases he with rfl | he'
            · exact List.mem_append_left _ ((hM1_iff w).mpr hwe)
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ ((hInt2 w).mpr (Or.inr ⟨e, he', hwe⟩)))

private lemma isSub_trans {k m n : ℕ}
    {K : SimpleGraph (Fin k)} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (hKH : IsSub K H) (hHG : IsSub H G) : IsSub K G := by
  rcases hKH with ⟨φ₁, P₁, hP₁, hInt₁, hDisj₁⟩
  rcases hHG with ⟨φ₂, P₂, hP₂, hInt₂, hDisj₂⟩
  have hP₁' : ∀ e, IsPath H (φ₁ e.1.1) (φ₁ e.1.2) (P₁ e) := hP₁
  have hP₂' : ∀ e, IsPath G (φ₂ e.1.1) (φ₂ e.1.2) (P₂ e) := hP₂
  have hProps : ∀ e : Edge K,
      IsPath G (φ₂ (φ₁ e.1.1)) (φ₂ (φ₁ e.1.2)) (expandChain P₂ (P₁ e) (hP₁ e).1) ∧
      ∀ w, w ∈ intern (expandChain P₂ (P₁ e) (hP₁ e).1) ↔
        (∃ x ∈ intern (P₁ e), w = φ₂ x) ∨
        (∃ f ∈ usedEdges (P₁ e) (hP₁ e).1, w ∈ intern (P₂ f)) := fun e =>
    expandChain_props φ₂ P₂ hP₂' hInt₂ hDisj₂ (P₁ e) (hP₁ e).1 (hP₁ e).2.1
      (φ₁ e.1.1) (φ₁ e.1.2) (hP₁ e).2.2.1 (hP₁ e).2.2.2
      (fun h => (ne_of_lt e.2.1) (φ₁.injective h))
  have hUsedDisj : ∀ e₁ e₂ : Edge K, e₁ ≠ e₂ →
      Disjoint (usedEdges (P₁ e₁) (hP₁ e₁).1) (usedEdges (P₁ e₂) (hP₁ e₂).1) := by
    intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨ha1, hb1⟩ := mem_usedEdges_endpoints (hP₁ e₁).1 hf1
    obtain ⟨ha2, hb2⟩ := mem_usedEdges_endpoints (hP₁ e₂).1 hf2
    have hmem_decomp : ∀ (e : Edge K) (x : Fin m), x ∈ P₁ e →
        x = φ₁ e.1.1 ∨ x = φ₁ e.1.2 ∨ x ∈ intern (P₁ e) := by
      intro e x hx
      rw [path_decomp (hP₁' e) (fun h => (ne_of_lt e.2.1) (φ₁.injective h))] at hx
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hx
      tauto
    have hnot_int : ∀ x, x ∈ P₁ e₁ → x ∈ P₁ e₂ → x ∉ intern (P₁ e₁) := by
      intro x _ hx2 hxint1
      rcases hmem_decomp e₂ x hx2 with h1 | h2 | hxint2
      · exact hInt₁ e₁ x hxint1 ⟨e₂.1.1, h1.symm⟩
      · exact hInt₁ e₁ x hxint1 ⟨e₂.1.2, h2.symm⟩
      · exact Finset.disjoint_left.mp (hDisj₁ e₁ e₂ hne)
          (List.mem_toFinset.mpr hxint1) (List.mem_toFinset.mpr hxint2)
    have hnot_int2 : ∀ x, x ∈ P₁ e₁ → x ∈ P₁ e₂ → x ∉ intern (P₁ e₂) := by
      intro x hx1 _ hxint2
      rcases hmem_decomp e₁ x hx1 with h1 | h2 | hxint1
      · exact hInt₁ e₂ x hxint2 ⟨e₁.1.1, h1.symm⟩
      · exact hInt₁ e₂ x hxint2 ⟨e₁.1.2, h2.symm⟩
      · exact Finset.disjoint_left.mp (hDisj₁ e₁ e₂ hne)
          (List.mem_toFinset.mpr hxint1) (List.mem_toFinset.mpr hxint2)
    have ha1' : f.1.1 = φ₁ e₁.1.1 ∨ f.1.1 = φ₁ e₁.1.2 :=
      (hmem_decomp e₁ _ ha1).imp_right fun h => h.resolve_right (hnot_int _ ha1 ha2)
    have hb1' : f.1.2 = φ₁ e₁.1.1 ∨ f.1.2 = φ₁ e₁.1.2 :=
      (hmem_decomp e₁ _ hb1).imp_right fun h => h.resolve_right (hnot_int _ hb1 hb2)
    have ha2' : f.1.1 = φ₁ e₂.1.1 ∨ f.1.1 = φ₁ e₂.1.2 :=
      (hmem_decomp e₂ _ ha2).imp_right fun h => h.resolve_right (hnot_int2 _ ha1 ha2)
    have hb2' : f.1.2 = φ₁ e₂.1.1 ∨ f.1.2 = φ₁ e₂.1.2 :=
      (hmem_decomp e₂ _ hb2).imp_right fun h => h.resolve_right (hnot_int2 _ hb1 hb2)
    have hfab : f.1.1 ≠ f.1.2 := ne_of_lt f.2.1
    have he1_eq_e2 : e₁ = e₂ := by
      apply Subtype.ext; apply Prod.ext
      · rcases ha1' with h1 | h1 <;> rcases hb1' with h2 | h2
        · exact (hfab (h1.trans h2.symm)).elim
        · rcases ha2' with h3 | h3 <;> rcases hb2' with h4 | h4
          · exact (hfab (h3.trans h4.symm)).elim
          · exact φ₁.injective (h1.symm.trans h3)
          · have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2.1
            have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2.1
            have e1eq : e₁.1.1 = e₂.1.2 := φ₁.injective (h1.symm.trans h3)
            have e2eq : e₁.1.2 = e₂.1.1 := φ₁.injective (h2.symm.trans h4)
            omega
          · exact (hfab (h3.trans h4.symm)).elim
        · rcases ha2' with h3 | h3 <;> rcases hb2' with h4 | h4
          · exact (hfab (h3.trans h4.symm)).elim
          · have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2.1
            have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2.1
            have e1eq : e₁.1.2 = e₂.1.1 := φ₁.injective (h1.symm.trans h3)
            have e2eq : e₁.1.1 = e₂.1.2 := φ₁.injective (h2.symm.trans h4)
            omega
          · exact φ₁.injective (h2.symm.trans h4)
          · exact (hfab (h3.trans h4.symm)).elim
        · exact (hfab (h1.trans h2.symm)).elim
      · rcases ha1' with h1 | h1 <;> rcases hb1' with h2 | h2
        · exact (hfab (h1.trans h2.symm)).elim
        · rcases ha2' with h3 | h3 <;> rcases hb2' with h4 | h4
          · exact (hfab (h3.trans h4.symm)).elim
          · exact φ₁.injective (h2.symm.trans h4)
          · have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2.1
            have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2.1
            have e1eq : e₁.1.1 = e₂.1.2 := φ₁.injective (h1.symm.trans h3)
            have e2eq : e₁.1.2 = e₂.1.1 := φ₁.injective (h2.symm.trans h4)
            omega
          · exact (hfab (h3.trans h4.symm)).elim
        · rcases ha2' with h3 | h3 <;> rcases hb2' with h4 | h4
          · exact (hfab (h3.trans h4.symm)).elim
          · have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2.1
            have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2.1
            have e1eq : e₁.1.2 = e₂.1.1 := φ₁.injective (h1.symm.trans h3)
            have e2eq : e₁.1.1 = e₂.1.2 := φ₁.injective (h2.symm.trans h4)
            omega
          · exact φ₁.injective (h1.symm.trans h3)
          · exact (hfab (h3.trans h4.symm)).elim
        · exact (hfab (h1.trans h2.symm)).elim
    exact hne he1_eq_e2
  refine ⟨φ₁.trans φ₂, fun e => expandChain P₂ (P₁ e) (hP₁ e).1, fun e => (hProps e).1, ?_, ?_⟩
  · intro e v hv hmem
    rcases hmem with ⟨u, rfl⟩
    rcases ((hProps e).2 (φ₂ (φ₁ u))).mp hv with ⟨x, hx, hEq⟩ | ⟨f, _, hvf⟩
    · have := φ₂.injective hEq; subst this
      exact hInt₁ e (φ₁ u) hx ⟨u, rfl⟩
    · exact hInt₂ f (φ₂ (φ₁ u)) hvf ⟨φ₁ u, rfl⟩
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [List.mem_toFinset] at hw1 hw2
    rcases ((hProps e₁).2 w).mp hw1 with ⟨x₁, hx1, rfl⟩ | ⟨f₁, hf1, hwf1⟩
    · rcases ((hProps e₂).2 (φ₂ x₁)).mp hw2 with ⟨x₂, hx2, hEq⟩ | ⟨f₂, _, hwf2⟩
      · have := φ₂.injective hEq; subst this
        exact Finset.disjoint_left.mp (hDisj₁ e₁ e₂ hne)
          (List.mem_toFinset.mpr hx1) (List.mem_toFinset.mpr hx2)
      · exact hInt₂ f₂ (φ₂ x₁) hwf2 ⟨x₁, rfl⟩
    · rcases ((hProps e₂).2 w).mp hw2 with ⟨x₂, _, rfl⟩ | ⟨f₂, hf2, hwf2⟩
      · exact hInt₂ f₁ (φ₂ x₂) hwf1 ⟨x₂, rfl⟩
      · have hfne : f₁ ≠ f₂ := fun heq =>
          Finset.disjoint_left.mp (hUsedDisj e₁ e₂ hne) hf1 (heq ▸ hf2)
        exact Finset.disjoint_left.mp (hDisj₂ f₁ f₂ hfne)
          (List.mem_toFinset.mpr hwf1) (List.mem_toFinset.mpr hwf2)

private lemma part1 :
    ∀ m n (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)), IsSub H G → NoK G → NoK H := by
  intro m n H G hHG hNoK hK
  rcases hK with hK5 | hK33
  · exact hNoK (Or.inl (isSub_trans hK5 hHG))
  · exact hNoK (Or.inr (isSub_trans hK33 hHG))

/-! ### Section 3: Part 2 — Edge contraction preserves `NoK` -/

private lemma succAbove_ne_self {n : ℕ} (y : Fin (n + 1)) (a : Fin n) : y.succAbove a ≠ y :=
  Fin.succAbove_ne y a

private lemma contraction_adj_cases {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin n)}
    {x y : Fin (n + 1)} {x' : Fin n}
    (hsx : y.succAbove x' = x)
    (hH : ∀ a b, H.Adj a b ↔ a ≠ b ∧
      (G.Adj (y.succAbove a) (y.succAbove b) ∨ (a = x' ∧ G.Adj y (y.succAbove b)) ∨ (b = x' ∧ G.Adj (y.succAbove a) y))) :
    (∀ a b, a ≠ x' → b ≠ x' → H.Adj a b → G.Adj (y.succAbove a) (y.succAbove b)) ∧
    (∀ b, b ≠ x' → H.Adj x' b → G.Adj x (y.succAbove b) ∨ G.Adj y (y.succAbove b)) := by
  constructor
  · intro a b ha hb hab
    have h := (hH a b).mp hab
    rcases h.2 with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact h1
    · exact (ha h2).elim
    · exact (hb h3).elim
  · intro b hb hab
    have h := (hH x' b).mp hab
    rcases h.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
    · exact Or.inl (hsx ▸ h1)
    · exact Or.inr h2
    · exact (hb h3).elim

/-- Map a path avoiding `x'` directly via `s = y.succAbove`. -/
private lemma lift_path_avoid {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin n)}
    {y : Fin (n + 1)} {x' : Fin n}
    (hAdjNoX : ∀ a b, a ≠ x' → b ≠ x' → H.Adj a b → G.Adj (y.succAbove a) (y.succAbove b))
    {u v : Fin n} {L : List (Fin n)}
    (hP : IsPath H u v L) (hx' : x' ∉ L) :
    IsPath G (y.succAbove u) (y.succAbove v) (L.map y.succAbove) := by
  have hch := isChain_map_of_imp hP.1 fun a b ha hb hab =>
    hAdjNoX a b (fun h => hx' (h ▸ ha)) (fun h => hx' (h ▸ hb)) hab
  have hnd : (L.map y.succAbove).Nodup := hP.2.1.map (Fin.succAbove_right_injective)
  refine ⟨hch, hnd, ?_, ?_⟩
  · rw [List.head?_map, hP.2.2.1]; rfl
  · rw [List.getLast?_map, hP.2.2.2]; rfl

private lemma intern_map {α β : Type*} (f : α → β) (L : List α) :
    intern (L.map f) = (intern L).map f := by
  simp [intern, List.map_tail, List.map_dropLast]

/-- Case A: `x'` is not used anywhere in the subdivision `(φ, P)` of `K` in `H`. -/
private lemma lift_unused {m n : ℕ} {K : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin n)}
    {y : Fin (n + 1)} {x' : Fin n}
    (hAdjNoX : ∀ a b, a ≠ x' → b ≠ x' → H.Adj a b → G.Adj (y.succAbove a) (y.succAbove b))
    (φ : Fin m ↪ Fin n) (P : Edge K → List (Fin n))
    (hP : ∀ e, IsPath H (φ e.1.1) (φ e.1.2) (P e))
    (hInt : ∀ e, ∀ v ∈ intern (P e), v ∉ range φ)
    (hDisj : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (intern (P e₁)).toFinset (intern (P e₂)).toFinset)
    (hx'φ : x' ∉ range φ) (hx'int : ∀ e, x' ∉ intern (P e)) :
    IsSub K G := by
  let sEmb : Fin n ↪ Fin (n + 1) := ⟨y.succAbove, Fin.succAbove_right_injective⟩
  have hnotmem : ∀ e, x' ∉ P e := by
    intro e hx
    rw [path_decomp (hP e) (fun h => (ne_of_lt e.2.1) (φ.injective h))] at hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | h | rfl
    · exact hx'φ ⟨e.1.1, rfl⟩
    · exact hx'int e h
    · exact hx'φ ⟨e.1.2, rfl⟩
  refine ⟨φ.trans sEmb, fun e => (P e).map y.succAbove,
    fun e => lift_path_avoid hAdjNoX (hP e) (hnotmem e), ?_, ?_⟩
  · intro e v hv ⟨w, hw⟩
    change v ∈ intern ((P e).map y.succAbove) at hv
    rw [intern_map, List.mem_map] at hv
    rcases hv with ⟨z, hz, rfl⟩
    have hzw : z = φ w := Fin.succAbove_right_injective hw.symm
    exact hInt e z hz ⟨w, hzw.symm⟩
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [List.mem_toFinset] at hv1 hv2
    change v ∈ intern ((P e₁).map y.succAbove) at hv1
    change v ∈ intern ((P e₂).map y.succAbove) at hv2
    rw [intern_map, List.mem_map] at hv1 hv2
    rcases hv1 with ⟨z₁, hz1, rfl⟩
    rcases hv2 with ⟨z₂, hz2, hEq⟩
    have := Fin.succAbove_right_injective hEq; subst this
    exact Finset.disjoint_left.mp (hDisj e₁ e₂ hne)
      (List.mem_toFinset.mpr hz1) (List.mem_toFinset.mpr hz2)

/-- Case B: `x' ∉ range φ` and `x' ∈ intern (P e₀)`. -/
private lemma lift_internal {m n : ℕ} {K : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin n)}
    {x y : Fin (n + 1)} {x' : Fin n}
    (hxy : G.Adj x y) (hsx : y.succAbove x' = x)
    (hAdjNoX : ∀ a b, a ≠ x' → b ≠ x' → H.Adj a b → G.Adj (y.succAbove a) (y.succAbove b))
    (hAdjX : ∀ b, b ≠ x' → H.Adj x' b → G.Adj x (y.succAbove b) ∨ G.Adj y (y.succAbove b))
    (φ : Fin m ↪ Fin n) (P : Edge K → List (Fin n))
    (hP : ∀ e, IsPath H (φ e.1.1) (φ e.1.2) (P e))
    (hInt : ∀ e, ∀ v ∈ intern (P e), v ∉ range φ)
    (hDisj : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (intern (P e₁)).toFinset (intern (P e₂)).toFinset)
    (hx'φ : x' ∉ range φ) (e₀ : Edge K) (hx'e₀ : x' ∈ intern (P e₀)) :
    IsSub K G := by
  let s := y.succAbove
  let sEmb : Fin n ↪ Fin (n + 1) := ⟨s, Fin.succAbove_right_injective⟩
  have hu_ne_v : φ e₀.1.1 ≠ φ e₀.1.2 := fun h => (ne_of_lt e₀.2.1) (φ.injective h)
  have hd0 := path_decomp (hP e₀) hu_ne_v
  obtain ⟨M₁, M₂, hM_eq⟩ := List.append_of_mem hx'e₀
  have hd0' : P e₀ = φ e₀.1.1 :: ((M₁ ++ x' :: M₂) ++ [φ e₀.1.2]) := by rw [hd0, hM_eq]
  have hnd0 : (φ e₀.1.1 :: ((M₁ ++ x' :: M₂) ++ [φ e₀.1.2])).Nodup := hd0' ▸ (hP e₀).2.1
  have hch0 : (φ e₀.1.1 :: ((M₁ ++ x' :: M₂) ++ [φ e₀.1.2])).IsChain H.Adj := hd0' ▸ (hP e₀).1
  obtain ⟨hchL, hchR⟩ := isChain_split_mid hch0
  have hx'_not_M1 : x' ∉ M₁ := by
    have := (List.nodup_cons.mp hnd0).2
    have h1 := (List.nodup_append.mp this).1
    intro h; exact (List.nodup_append.mp h1).2.2 x' h x' (by simp) rfl
  have hx'_not_M2 : x' ∉ M₂ := by
    have := (List.nodup_cons.mp hnd0).2
    have h1 := (List.nodup_append.mp this).1
    exact (List.nodup_cons.mp (List.nodup_append.mp h1).2.1).1
  have hu_ne_x' : φ e₀.1.1 ≠ x' := fun h => hx'φ ⟨e₀.1.1, h⟩
  have hv_ne_x' : φ e₀.1.2 ≠ x' := fun h => hx'φ ⟨e₀.1.2, h⟩
  -- Find predecessor p₁ of x' and successor p₂ of x' in P e₀
  have hpred : ∃ p₁ ∈ ({x, y} : Finset (Fin (n + 1))),
      (match M₁.reverse with | [] => G.Adj (s (φ e₀.1.1)) p₁ | b :: _ => G.Adj (s b) p₁) := by
    have hl := isChain_last_of_cons_append hchL
    cases hmr : M₁.reverse with
    | nil =>
      rw [hmr] at hl
      rcases hAdjX (φ e₀.1.1) hu_ne_x' hl.symm with hx | hy
      · exact ⟨x, by simp, hx.symm⟩
      · exact ⟨y, by simp, hy.symm⟩
    | cons b t =>
      rw [hmr] at hl
      have hbM1 : b ∈ M₁ := List.mem_reverse.mp (by rw [hmr]; simp)
      have hb_ne : b ≠ x' := fun h => hx'_not_M1 (h ▸ hbM1)
      rcases hAdjX b hb_ne hl.symm with hx | hy
      · exact ⟨x, by simp, hx.symm⟩
      · exact ⟨y, by simp, hy.symm⟩
  have hsucc : ∃ p₂ ∈ ({x, y} : Finset (Fin (n + 1))), G.Adj p₂ (s (headOr (φ e₀.1.2) M₂)) := by
    have haux : ∀ (L : List (Fin n)), (x' :: (L ++ [φ e₀.1.2])).IsChain H.Adj → x' ∉ L →
        ∃ p₂ ∈ ({x, y} : Finset (Fin (n + 1))), G.Adj p₂ (s (headOr (φ e₀.1.2) L)) := by
      intro L hL hnot
      cases L with
      | nil =>
        rcases hAdjX (φ e₀.1.2) hv_ne_x' (List.isChain_cons_cons.mp hL).1 with hx | hy
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp, hy⟩
      | cons a t =>
        have ha_ne : a ≠ x' := fun h => hnot (h ▸ List.mem_cons_self)
        rcases hAdjX a ha_ne (List.isChain_cons_cons.mp hL).1 with hx | hy
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp, hy⟩
    exact haux M₂ hchR hx'_not_M2
  rcases hpred with ⟨p₁, hp₁, hgp₁⟩
  rcases hsucc with ⟨p₂, hp₂, hgp₂⟩
  let R : List (Fin (n + 1)) := if p₁ = p₂ then [p₁] else [p₁, p₂]
  have hR_sub : ∀ w ∈ R, w = x ∨ w = y := by
    intro w hw
    simp only [R] at hw
    split_ifs at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    · subst hw; simpa using hp₁
    · rcases hw with rfl | rfl
      · simpa using hp₁
      · simpa using hp₂
  have hR_nd : R.Nodup := by
    simp only [R]; split_ifs with h <;> simp [h]
  have hR_not_s : ∀ w ∈ R, ∀ z, z ≠ x' → w ≠ s z := by
    intro w hw z hz heq
    rcases hR_sub w hw with hwx | hwy
    · rw [hwx] at heq; exact hz (Fin.succAbove_right_injective (heq.symm.trans hsx.symm))
    · rw [hwy] at heq; exact Fin.succAbove_ne y z heq.symm
  -- Build the replacement path L₀ = s (φ e₀.1.1) :: ((M₁.map s ++ R ++ M₂.map s) ++ [s (φ e₀.1.2)])
  let L₀ : List (Fin (n + 1)) :=
    s (φ e₀.1.1) :: ((M₁.map s ++ R ++ M₂.map s) ++ [s (φ e₀.1.2)])
  have hchL_s : (s (φ e₀.1.1) :: (M₁.map s ++ [p₁])).IsChain G.Adj := by
    have h1 : ((φ e₀.1.1 :: M₁).map s).IsChain G.Adj := by
      have h1' : (φ e₀.1.1 :: M₁).IsChain H.Adj :=
        (List.isChain_append.mp (show ((φ e₀.1.1 :: M₁) ++ [x']).IsChain H.Adj by simpa using hchL)).1
      exact isChain_map_of_imp h1' fun a b ha hb hab => by
        have ha' : a ≠ x' := by
          rcases List.mem_cons.mp ha with rfl | ha1
          · exact hu_ne_x'
          · exact fun h => hx'_not_M1 (h ▸ ha1)
        have hb' : b ≠ x' := by
          rcases List.mem_cons.mp hb with rfl | hb1
          · exact hu_ne_x'
          · exact fun h => hx'_not_M1 (h ▸ hb1)
        exact hAdjNoX a b ha' hb' hab
    have heq : s (φ e₀.1.1) :: (M₁.map s ++ [p₁]) = ((φ e₀.1.1 :: M₁).map s) ++ [p₁] := by simp
    rw [heq, List.isChain_append]
    refine ⟨h1, List.isChain_singleton p₁, ?_⟩
    intro a ha b hb
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb; subst hb
    cases hmr : M₁.reverse with
    | nil =>
      have hM1nil : M₁ = [] := List.reverse_eq_nil_iff.mp hmr
      subst hM1nil; simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
      subst ha; simp only [hmr] at hgp₁; exact hgp₁
    | cons c t =>
      have hM1eq : M₁ = t.reverse ++ [c] := by
        have := congrArg List.reverse hmr; simpa using this
      rw [hM1eq] at ha
      have hlasta : ((φ e₀.1.1 :: (t.reverse ++ [c])).map s).getLast? = some (s c) := by
        simpa [List.map_cons, List.map_append, List.map_singleton] using
          getLast?_cons_append_singleton (s (φ e₀.1.1)) (s c) (t.reverse.map s)
      rw [hlasta, Option.mem_def, Option.some.injEq] at ha; subst ha
      simp only [hmr] at hgp₁; exact hgp₁
  have hchR_s : (p₂ :: (M₂.map s ++ [s (φ e₀.1.2)])).IsChain G.Adj := by
    have h2 : ((M₂ ++ [φ e₀.1.2]).map s).IsChain G.Adj := by
      have h2' : (M₂ ++ [φ e₀.1.2]).IsChain H.Adj := by
        cases M₂ with
        | nil => exact List.isChain_singleton _
        | cons a t => exact (List.isChain_cons_cons.mp hchR).2
      exact isChain_map_of_imp h2' fun a b ha hb hab => by
        have ha' : a ≠ x' := by
          rcases List.mem_append.mp ha with ha1 | ha2
          · exact fun h => hx'_not_M2 (h ▸ ha1)
          · rw [List.mem_singleton] at ha2; exact ha2 ▸ hv_ne_x'
        have hb' : b ≠ x' := by
          rcases List.mem_append.mp hb with hb1 | hb2
          · exact fun h => hx'_not_M2 (h ▸ hb1)
          · rw [List.mem_singleton] at hb2; exact hb2 ▸ hv_ne_x'
        exact hAdjNoX a b ha' hb' hab
    have haux : ∀ (L : List (Fin n)),
        ((L ++ [φ e₀.1.2]).map s).IsChain G.Adj →
        G.Adj p₂ (s (headOr (φ e₀.1.2) L)) →
        (p₂ :: (L.map s ++ [s (φ e₀.1.2)])).IsChain G.Adj := by
      intro L hL hgp
      cases L with
      | nil => exact List.isChain_cons_cons.mpr ⟨hgp, List.isChain_singleton _⟩
      | cons a t => exact List.isChain_cons_cons.mpr ⟨hgp, by simpa using hL⟩
    exact haux M₂ h2 hgp₂
  have hL0_chain : L₀.IsChain G.Adj := by
    dsimp only [L₀, R]
    split_ifs with hp
    · subst hp
      have heq : s (φ e₀.1.1) :: ((M₁.map s ++ [p₁] ++ M₂.map s) ++ [s (φ e₀.1.2)]) =
          s (φ e₀.1.1) :: ((M₁.map s ++ p₁ :: M₂.map s) ++ [s (φ e₀.1.2)]) := by simp [List.append_assoc]
      rw [heq]
      exact isChain_glue hchL_s hchR_s
    · have hp12 : G.Adj p₁ p₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · exact (hp rfl).elim
        · exact hxy
        · exact hxy.symm
        · exact (hp rfl).elim
      have hchR_s' : (p₁ :: ((p₂ :: M₂.map s) ++ [s (φ e₀.1.2)])).IsChain G.Adj :=
        List.isChain_cons_cons.mpr ⟨hp12, hchR_s⟩
      have heq : s (φ e₀.1.1) :: ((M₁.map s ++ [p₁, p₂] ++ M₂.map s) ++ [s (φ e₀.1.2)]) =
          s (φ e₀.1.1) :: ((M₁.map s ++ p₁ :: (p₂ :: M₂.map s)) ++ [s (φ e₀.1.2)]) := by
        simp [List.append_assoc]
      rw [heq]
      exact isChain_glue hchL_s hchR_s'
  have hL0_nodup : L₀.Nodup := by
    -- All vertices of (φ e₀.1.1 :: M₁ ++ M₂ ++ [φ e₀.1.2]) are Nodup and ≠ x',
    -- so mapping by s gives a Nodup list disjoint from R!
    have hbase_nd : (φ e₀.1.1 :: (M₁ ++ M₂ ++ [φ e₀.1.2])).Nodup := by
      have hsub : (φ e₀.1.1 :: (M₁ ++ M₂ ++ [φ e₀.1.2])).Sublist
          (φ e₀.1.1 :: ((M₁ ++ x' :: M₂) ++ [φ e₀.1.2])) :=
        List.Sublist.cons₂ _
          ((List.Sublist.append (List.Sublist.refl M₁) (List.sublist_cons_self x' M₂)).append
            (List.Sublist.refl [φ e₀.1.2]))
      exact hnd0.sublist hsub
    have hbase_s : ((φ e₀.1.1 :: (M₁ ++ M₂ ++ [φ e₀.1.2])).map s).Nodup :=
      hbase_nd.map Fin.succAbove_right_injective
    have hbase_not_R : ∀ w ∈ R, w ∉ (φ e₀.1.1 :: (M₁ ++ M₂ ++ [φ e₀.1.2])).map s := by
      intro w hw hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨z, hz, hsz⟩
      have hzx' : z ≠ x' := by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | ((hz1 | hz2) | rfl)
        · exact hu_ne_x'
        · exact fun h => hx'_not_M1 (h ▸ hz1)
        · exact fun h => hx'_not_M2 (h ▸ hz2)
        · exact hv_ne_x'
      exact hR_not_s w hw z hzx' hsz.symm
    have hperm' : L₀.Perm (R ++ (φ e₀.1.1 :: (M₁ ++ M₂ ++ [φ e₀.1.2])).map s) := by
      have h1 : L₀ = ((s (φ e₀.1.1) :: M₁.map s) ++ R) ++ (M₂.map s ++ [s (φ e₀.1.2)]) := by
        simp [L₀, List.append_assoc]
      have h2 : R ++ (φ e₀.1.1 :: (M₁ ++ M₂ ++ [φ e₀.1.2])).map s =
          (R ++ (s (φ e₀.1.1) :: M₁.map s)) ++ (M₂.map s ++ [s (φ e₀.1.2)]) := by
        simp [List.append_assoc]
      rw [h1, h2]
      exact List.Perm.append_right _ List.perm_append_comm
    exact hperm'.nodup_iff.mpr (List.nodup_append.mpr ⟨hR_nd, hbase_s, fun a ha b hb hab =>
      hbase_not_R a ha (hab ▸ hb)⟩)
  have hL0_path : IsPath G (s (φ e₀.1.1)) (s (φ e₀.1.2)) L₀ :=
    ⟨hL0_chain, hL0_nodup, rfl, getLast?_cons_append_singleton _ _ _⟩
  have hL0_int : intern L₀ = M₁.map s ++ R ++ M₂.map s := by
    dsimp only [L₀]; exact intern_cons_append_singleton _ _ _
  have hnot_other : ∀ e, e ≠ e₀ → x' ∉ P e := by
    intro e hne hx
    rw [path_decomp (hP e) (fun h => (ne_of_lt e.2.1) (φ.injective h))] at hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | h | rfl
    · exact hx'φ ⟨e.1.1, rfl⟩
    · exact Finset.disjoint_left.mp (hDisj e e₀ hne)
        (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr hx'e₀)
    · exact hx'φ ⟨e.1.2, rfl⟩
  let P' : Edge K → List (Fin (n + 1)) := fun e => if e = e₀ then L₀ else (P e).map s
  refine ⟨φ.trans sEmb, P', ?_, ?_, ?_⟩
  · intro e
    dsimp only [P']
    split_ifs with he
    · subst he; exact hL0_path
    · exact lift_path_avoid hAdjNoX (hP e) (hnot_other e he)
  · intro e v hv ⟨w, hw⟩
    change v ∈ intern (P' e) at hv
    dsimp only [P'] at hv
    split_ifs at hv with he
    · subst he
      rw [hL0_int] at hv
      simp only [List.mem_append, List.mem_map] at hv
      rcases hv with (⟨z, hz, rfl⟩ | hwR) | ⟨z, hz, rfl⟩
      · exact hInt e z (by rw [hM_eq]; exact List.mem_append_left _ hz)
          ⟨w, (Fin.succAbove_right_injective hw.symm).symm⟩
      · exact hR_not_s v hwR (φ w) (fun h => hx'φ ⟨w, h⟩) hw.symm
      · exact hInt e z (by rw [hM_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
          ⟨w, (Fin.succAbove_right_injective hw.symm).symm⟩
    · rw [intern_map, List.mem_map] at hv
      rcases hv with ⟨z, hz, rfl⟩
      exact hInt e z hz ⟨w, (Fin.succAbove_right_injective hw.symm).symm⟩
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [List.mem_toFinset] at hv1 hv2
    have hmem_other : ∀ e, e ≠ e₀ → v ∈ intern (P' e) → ∃ z ∈ intern (P e), z ≠ x' ∧ s z = v := by
      intro e he hv
      simp only [P', if_neg he, intern_map, List.mem_map] at hv
      rcases hv with ⟨z, hz, rfl⟩
      exact ⟨z, hz, fun h => hnot_other e he (h ▸ mem_of_mem_intern hz), rfl⟩
    have hmem_e0 : v ∈ intern (P' e₀) → (∃ z ∈ intern (P e₀), s z = v) ∨ v ∈ R := by
      intro hv
      simp only [P', if_pos rfl, hL0_int, List.mem_append, List.mem_map] at hv
      rcases hv with (⟨z, hz, rfl⟩ | hvR) | ⟨z, hz, rfl⟩
      · exact Or.inl ⟨z, by rw [hM_eq]; exact List.mem_append_left _ hz, rfl⟩
      · exact Or.inr hvR
      · exact Or.inl ⟨z, by rw [hM_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz), rfl⟩
    by_cases h1 : e₁ = e₀
    · subst h1
      obtain ⟨z₂, hz2, hzx', rfl⟩ := hmem_other e₂ hne.symm hv2
      rcases hmem_e0 hv1 with ⟨z₁, hz1, hEq⟩ | hR
      · have := Fin.succAbove_right_injective hEq; subst this
        exact Finset.disjoint_left.mp (hDisj e₁ e₂ hne)
          (List.mem_toFinset.mpr hz1) (List.mem_toFinset.mpr hz2)
      · exact hR_not_s (s z₂) hR z₂ hzx' rfl
    · by_cases h2 : e₂ = e₀
      · subst h2
        obtain ⟨z₁, hz1, hzx', rfl⟩ := hmem_other e₁ h1 hv1
        rcases hmem_e0 hv2 with ⟨z₂, hz2, hEq⟩ | hR
        · have := Fin.succAbove_right_injective hEq; subst this
          exact Finset.disjoint_left.mp (hDisj e₁ e₂ hne)
            (List.mem_toFinset.mpr hz1) (List.mem_toFinset.mpr hz2)
        · exact hR_not_s (s z₁) hR z₁ hzx' rfl
      · obtain ⟨z₁, hz1, _, rfl⟩ := hmem_other e₁ h1 hv1
        obtain ⟨z₂, hz2, _, hEq⟩ := hmem_other e₂ h2 hv2
        have := Fin.succAbove_right_injective hEq; subst this
        exact Finset.disjoint_left.mp (hDisj e₁ e₂ hne)
          (List.mem_toFinset.mpr hz1) (List.mem_toFinset.mpr hz2)

/-- Helper: given a path `L` in `H` from `φ a` to `φ b` where `φ w₀ = x'` and `a = w₀` (or `b = w₀`),
    replace endpoint `x'` by `p` (when neighbor of `x'` is `G`-adjacent to `p`) or `[p, q]`
    (when neighbor is `G`-adjacent to `q` and `G.Adj p q`). -/
private lemma lift_branch_le_one {m n : ℕ} {K : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin n)}
    {x y p q : Fin (n + 1)} {x' : Fin n}
    (hpq_adj : G.Adj p q)
    (hp_xy : p = x ∨ p = y) (hq_xy : q = x ∨ q = y)
    (hsx : y.succAbove x' = x)
    (hAdjNoX : ∀ a b, a ≠ x' → b ≠ x' → H.Adj a b → G.Adj (y.succAbove a) (y.succAbove b))
    (φ : Fin m ↪ Fin n) (P : Edge K → List (Fin n))
    (hP : ∀ e, IsPath H (φ e.1.1) (φ e.1.2) (P e))
    (hInt : ∀ e, ∀ v ∈ intern (P e), v ∉ range φ)
    (hDisj : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (intern (P e₁)).toFinset (intern (P e₂)).toFinset)
    (w₀ : Fin m) (hw₀ : φ w₀ = x')
    (eStar : Option (Edge K))
    (hAtt : ∀ e : Edge K,
      (e.1.1 = w₀ →
        let M := intern (P e)
        let nb := match M with | [] => φ e.1.2 | a :: _ => a
        (eStar ≠ some e → G.Adj p (y.succAbove nb)) ∧
        (eStar = some e → G.Adj q (y.succAbove nb))) ∧
      (e.1.2 = w₀ →
        let M := intern (P e)
        let nb := match M.reverse with | [] => φ e.1.1 | b :: _ => b
        (eStar ≠ some e → G.Adj (y.succAbove nb) p) ∧
        (eStar = some e → G.Adj (y.succAbove nb) q))) :
    IsSub K G := by
  let s := y.succAbove
  have hpq_ne : p ≠ q := hpq_adj.ne
  have hxy_not_s : ∀ z, z ≠ x' → p ≠ s z ∧ q ≠ s z := by
    intro z hz
    constructor
    · intro h; rcases hp_xy with hpx | hpy
      · rw [hpx] at h; exact hz (Fin.succAbove_right_injective (h.symm.trans hsx.symm))
      · rw [hpy] at h; exact Fin.succAbove_ne y z h.symm
    · intro h; rcases hq_xy with hqx | hqy
      · rw [hqx] at h; exact hz (Fin.succAbove_right_injective (h.symm.trans hsx.symm))
      · rw [hqy] at h; exact Fin.succAbove_ne y z h.symm
  have hx'_not_int : ∀ e, x' ∉ intern (P e) := fun e hx => hInt e x' hx ⟨w₀, hw₀⟩
  have hφ_ne_x' : ∀ w, w ≠ w₀ → φ w ≠ x' := fun w hw h => hw (φ.injective (h.trans hw₀.symm))
  -- Define φ' : Fin m ↪ Fin (n + 1) sending w₀ ↦ p and w ≠ w₀ ↦ s (φ w)
  let φ'fn : Fin m → Fin (n + 1) := fun w => if w = w₀ then p else s (φ w)
  have hφ'_inj : Function.Injective φ'fn := by
    intro u v huv
    dsimp only [φ'fn] at huv
    split_ifs at huv with hu hv hv
    · exact hu.trans hv.symm
    · exact ((hxy_not_s (φ v) (hφ_ne_x' v hv)).1 huv).elim
    · exact ((hxy_not_s (φ u) (hφ_ne_x' u hu)).1 huv.symm).elim
    · exact φ.injective (Fin.succAbove_right_injective huv)
  let φ' : Fin m ↪ Fin (n + 1) := ⟨φ'fn, hφ'_inj⟩
  have hq_not_range : q ∉ range φ' := by
    rintro ⟨w, hw⟩
    dsimp only [φ', φ'fn, Function.Embedding.coeFn_mk] at hw
    split_ifs at hw with h
    · exact hpq_ne hw
    · exact (hxy_not_s (φ w) (hφ_ne_x' w h)).2 hw.symm
  -- Define P' e
  let P' : Edge K → List (Fin (n + 1)) := fun e =>
    let M := (intern (P e)).map s
    if e.1.1 = w₀ then
      if eStar = some e then p :: ((q :: M) ++ [s (φ e.1.2)])
      else p :: (M ++ [s (φ e.1.2)])
    else if e.1.2 = w₀ then
      if eStar = some e then s (φ e.1.1) :: ((M ++ [q]) ++ [p])
      else s (φ e.1.1) :: (M ++ [p])
    else (P e).map s
  have hP'_int : ∀ e, intern (P' e) =
      if (e.1.1 = w₀ ∨ e.1.2 = w₀) ∧ eStar = some e then
        if e.1.1 = w₀ then q :: (intern (P e)).map s else (intern (P e)).map s ++ [q]
      else (intern (P e)).map s := by
    intro e
    dsimp only [P']
    by_cases h1 : e.1.1 = w₀ <;> by_cases h2 : e.1.2 = w₀ <;> by_cases hes : eStar = some e
    all_goals simp only [h1, h2, hes, ↓reduceIte, true_or, false_or, true_and, and_false, false_and,
      or_self, intern_cons_append_singleton, intern_map]
  -- Helper: mapping M ++ [v] or u :: M when none of them is x'
  have hchain_sub_s : ∀ (L : List (Fin n)), L.IsChain H.Adj → x' ∉ L → (L.map s).IsChain G.Adj :=
    fun L hch hx => isChain_map_of_imp hch fun a b ha hb hab =>
      hAdjNoX a b (fun h => hx (h ▸ ha)) (fun h => hx (h ▸ hb)) hab
  have hP'_path : ∀ e, IsPath G (φ' e.1.1) (φ' e.1.2) (P' e) := by
    intro e
    have huv_ne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
    have hφuv_ne : φ e.1.1 ≠ φ e.1.2 := fun h => huv_ne (φ.injective h)
    have hd := path_decomp (hP e) hφuv_ne
    have hch := hd ▸ (hP e).1
    have hnd := hd ▸ (hP e).2.1
    dsimp only [P', φ', φ'fn, Function.Embedding.coeFn_mk]
    by_cases h1 : e.1.1 = w₀
    · have h2 : e.1.2 ≠ w₀ := fun h => huv_ne (h1.trans h.symm)
      simp only [if_pos h1, if_neg h2]
      have htail_ch : ((intern (P e) ++ [φ e.1.2]).map s).IsChain G.Adj := by
        apply hchain_sub_s
        · cases hm : intern (P e) with
          | nil => exact List.isChain_singleton _
          | cons a t => rw [hm] at hch; exact (List.isChain_cons_cons.mp hch).2
        · intro hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hx'_not_int e hx1
          · rw [List.mem_singleton] at hx2; exact hφ_ne_x' e.1.2 h2 hx2.symm
      have htail_nd : ((intern (P e) ++ [φ e.1.2]).map s).Nodup :=
        (List.nodup_cons.mp hnd).2.map Fin.succAbove_right_injective
      have hp_not_tail : p ∉ (intern (P e) ++ [φ e.1.2]).map s := by
        rw [List.mem_map]; rintro ⟨z, hz, hsz⟩
        have hzx' : z ≠ x' := by
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact fun h => hx'_not_int e (h ▸ hz1)
          · rw [List.mem_singleton] at hz2; exact hz2 ▸ hφ_ne_x' e.1.2 h2
        exact (hxy_not_s z hzx').1 hsz.symm
      have hq_not_tail : q ∉ (intern (P e) ++ [φ e.1.2]).map s := by
        rw [List.mem_map]; rintro ⟨z, hz, hsz⟩
        have hzx' : z ≠ x' := by
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact fun h => hx'_not_int e (h ▸ hz1)
          · rw [List.mem_singleton] at hz2; exact hz2 ▸ hφ_ne_x' e.1.2 h2
        exact (hxy_not_s z hzx').2 hsz.symm
      split_ifs with hes
      · have hqnb := ((hAtt e).1 h1).2 hes
        have hqchain : (q :: ((intern (P e)).map s ++ [s (φ e.1.2)])).IsChain G.Adj := by
          cases hm : intern (P e) with
          | nil =>
            simp only [hm] at hqnb
            exact List.isChain_cons_cons.mpr ⟨hqnb, List.isChain_singleton _⟩
          | cons a t =>
            simp only [hm] at hqnb htail_ch
            exact List.isChain_cons_cons.mpr ⟨hqnb, by simpa using htail_ch⟩
        refine ⟨List.isChain_cons_cons.mpr ⟨hpq_adj, hqchain⟩, ?_, rfl, getLast?_cons_append_singleton _ _ _⟩
        simp only [List.cons_append, List.nodup_cons]
        have htail_nd' : ((intern (P e)).map s ++ [s (φ e.1.2)]).Nodup := by simpa using htail_nd
        refine ⟨?_, ?_, htail_nd'⟩
        · simp only [List.mem_cons, not_or]; exact ⟨hpq_ne, by simpa using hp_not_tail⟩
        · simpa using hq_not_tail
      · have hpnb := ((hAtt e).1 h1).1 hes
        have hpchain : (p :: ((intern (P e)).map s ++ [s (φ e.1.2)])).IsChain G.Adj := by
          cases hm : intern (P e) with
          | nil =>
            simp only [hm] at hpnb
            exact List.isChain_cons_cons.mpr ⟨hpnb, List.isChain_singleton _⟩
          | cons a t =>
            simp only [hm] at hpnb htail_ch
            exact List.isChain_cons_cons.mpr ⟨hpnb, by simpa using htail_ch⟩
        refine ⟨hpchain, ?_, rfl, getLast?_cons_append_singleton _ _ _⟩
        rw [List.nodup_cons]
        exact ⟨by simpa using hp_not_tail, by simpa using htail_nd⟩
    · by_cases h2 : e.1.2 = w₀
      · simp only [if_neg h1, if_pos h2]
        have hpre_ch : ((φ e.1.1 :: intern (P e)).map s).IsChain G.Adj := by
          apply hchain_sub_s
          · exact (List.isChain_append.mp (show ((φ e.1.1 :: intern (P e)) ++ [φ e.1.2]).IsChain H.Adj by simpa using hch)).1
          · intro hx
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact hφ_ne_x' e.1.1 h1 rfl
            · exact hx'_not_int e hx1
        have hpre_nd : ((φ e.1.1 :: intern (P e)).map s).Nodup := by
          have hsub : (φ e.1.1 :: intern (P e)).Sublist (φ e.1.1 :: (intern (P e) ++ [φ e.1.2])) :=
            List.Sublist.cons₂ _ (List.sublist_append_left _ _)
          exact (hnd.sublist hsub).map Fin.succAbove_right_injective
        have hp_not_pre : p ∉ (φ e.1.1 :: intern (P e)).map s := by
          rw [List.mem_map]; rintro ⟨z, hz, hsz⟩
          have hzx' : z ≠ x' := by
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact hφ_ne_x' e.1.1 h1
            · exact fun h => hx'_not_int e (h ▸ hz1)
          exact (hxy_not_s z hzx').1 hsz.symm
        have hq_not_pre : q ∉ (φ e.1.1 :: intern (P e)).map s := by
          rw [List.mem_map]; rintro ⟨z, hz, hsz⟩
          have hzx' : z ≠ x' := by
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact hφ_ne_x' e.1.1 h1
            · exact fun h => hx'_not_int e (h ▸ hz1)
          exact (hxy_not_s z hzx').2 hsz.symm
        have hmk_chain : ∀ (r : Fin (n + 1)),
            G.Adj (s (match (intern (P e)).reverse with | [] => φ e.1.1 | b :: _ => b)) r →
            ((φ e.1.1 :: intern (P e)).map s ++ [r]).IsChain G.Adj := by
          intro r hr
          rw [List.isChain_append]
          refine ⟨hpre_ch, List.isChain_singleton r, ?_⟩
          intro a ha b hb
          simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb; subst hb
          cases hmr : (intern (P e)).reverse with
          | nil =>
            have hnil : intern (P e) = [] := List.reverse_eq_nil_iff.mp hmr
            rw [hnil] at ha
            simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
            subst ha; simp only [hmr] at hr; exact hr
          | cons b t =>
            have hMeq : intern (P e) = t.reverse ++ [b] := by
              have := congrArg List.reverse hmr; simpa using this
            rw [hMeq] at ha
            have hlasta : ((φ e.1.1 :: (t.reverse ++ [b])).map s).getLast? = some (s b) := by
              simpa [List.map_cons, List.map_append, List.map_singleton] using
                getLast?_cons_append_singleton (s (φ e.1.1)) (s b) (t.reverse.map s)
            rw [hlasta, Option.mem_def, Option.some.injEq] at ha; subst ha
            simp only [hmr] at hr; exact hr
        split_ifs with hes
        · have hqnb := ((hAtt e).2 h2).2 hes
          have hqch := hmk_chain q hqnb
          have hfull_ch : (s (φ e.1.1) :: (((intern (P e)).map s ++ [q]) ++ [p])).IsChain G.Adj := by
            have heq : s (φ e.1.1) :: (((intern (P e)).map s ++ [q]) ++ [p]) =
                ((φ e.1.1 :: intern (P e)).map s ++ [q]) ++ [p] := by simp [List.append_assoc]
            rw [heq, List.isChain_append]
            refine ⟨hqch, List.isChain_singleton p, ?_⟩
            intro a ha b hb
            simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb; subst hb
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil q [])] at ha
            simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha; subst ha
            exact hpq_adj.symm
          have hfull_nd : (s (φ e.1.1) :: (((intern (P e)).map s ++ [q]) ++ [p])).Nodup := by
            have heq : s (φ e.1.1) :: (((intern (P e)).map s ++ [q]) ++ [p]) =
                (φ e.1.1 :: intern (P e)).map s ++ [q, p] := by simp [List.append_assoc]
            rw [heq, List.nodup_append]
            refine ⟨hpre_nd, by simp [hpq_ne.symm], ?_⟩
            intro a ha b hb hab; subst hab
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact hq_not_pre ha
            · exact hp_not_pre ha
          exact ⟨hfull_ch, hfull_nd, rfl, getLast?_cons_append_singleton _ _ _⟩
        · have hpnb := ((hAtt e).2 h2).1 hes
          have hpch := hmk_chain p hpnb
          have hfull_ch : (s (φ e.1.1) :: ((intern (P e)).map s ++ [p])).IsChain G.Adj := by
            simpa using hpch
          have hfull_nd : (s (φ e.1.1) :: ((intern (P e)).map s ++ [p])).Nodup := by
            have heq : s (φ e.1.1) :: ((intern (P e)).map s ++ [p]) =
                (φ e.1.1 :: intern (P e)).map s ++ [p] := by simp
            rw [heq, List.nodup_append]
            refine ⟨hpre_nd, List.nodup_singleton p, ?_⟩
            intro a ha b hb hab
            rw [List.mem_singleton] at hb; subst hb; subst hab
            exact hp_not_pre ha
          exact ⟨hfull_ch, hfull_nd, rfl, getLast?_cons_append_singleton _ _ _⟩
      · simp only [if_neg h1, if_neg h2]
        have hx'not : x' ∉ P e := by
          rw [hd]; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
          exact ⟨(hφ_ne_x' e.1.1 h1).symm, hx'_not_int e, (hφ_ne_x' e.1.2 h2).symm⟩
        exact lift_path_avoid hAdjNoX (hP e) hx'not
  refine ⟨φ', P', hP'_path, ?_, ?_⟩
  · intro e v hv hmem
    change v ∈ intern (P' e) at hv
    rw [hP'_int] at hv
    have hmem_s : ∀ z ∈ intern (P e), s z ∉ range φ' := by
      intro z hz ⟨w, hw⟩
      dsimp only [φ', φ'fn, Function.Embedding.coeFn_mk] at hw
      split_ifs at hw with h
      · exact (hxy_not_s z (fun hzx => hx'_not_int e (hzx ▸ hz))).1 hw
      · exact hInt e z hz ⟨w, Fin.succAbove_right_injective hw⟩
    split_ifs at hv with hcond h1
    · rcases List.mem_cons.mp hv with rfl | hvm
      · exact hq_not_range hmem
      · rcases List.mem_map.mp hvm with ⟨z, hz, rfl⟩
        exact hmem_s z hz hmem
    · rcases List.mem_append.mp hv with hvm | hvq
      · rcases List.mem_map.mp hvm with ⟨z, hz, rfl⟩
        exact hmem_s z hz hmem
      · rw [List.mem_singleton] at hvq; subst hvq; exact hq_not_range hmem
    · rcases List.mem_map.mp hv with ⟨z, hz, rfl⟩
      exact hmem_s z hz hmem
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [List.mem_toFinset] at hv1 hv2
    change v ∈ intern (P' e₁) at hv1
    change v ∈ intern (P' e₂) at hv2
    rw [hP'_int] at hv1 hv2
    have extract : ∀ e, v ∈ (if (e.1.1 = w₀ ∨ e.1.2 = w₀) ∧ eStar = some e then
        if e.1.1 = w₀ then q :: (intern (P e)).map s else (intern (P e)).map s ++ [q]
      else (intern (P e)).map s) →
      (∃ z ∈ intern (P e), s z = v) ∨ (v = q ∧ eStar = some e) := by
      intro e hv
      split_ifs at hv with hc h1
      · rcases List.mem_cons.mp hv with rfl | hm
        · exact Or.inr ⟨rfl, hc.2⟩
        · rcases List.mem_map.mp hm with ⟨z, hz, rfl⟩; exact Or.inl ⟨z, hz, rfl⟩
      · rcases List.mem_append.mp hv with hm | hq'
        · rcases List.mem_map.mp hm with ⟨z, hz, rfl⟩; exact Or.inl ⟨z, hz, rfl⟩
        · rw [List.mem_singleton] at hq'; exact Or.inr ⟨hq', hc.2⟩
      · rcases List.mem_map.mp hv with ⟨z, hz, rfl⟩; exact Or.inl ⟨z, hz, rfl⟩
    rcases extract e₁ hv1 with ⟨z₁, hz1, rfl⟩ | ⟨rfl, he1⟩
    · rcases extract e₂ hv2 with ⟨z₂, hz2, hEq⟩ | ⟨hEq, _⟩
      · have := Fin.succAbove_right_injective hEq; subst this
        exact Finset.disjoint_left.mp (hDisj e₁ e₂ hne)
          (List.mem_toFinset.mpr hz1) (List.mem_toFinset.mpr hz2)
      · exact (hxy_not_s z₁ (fun h => hx'_not_int e₁ (h ▸ hz1))).2 hEq.symm
    · rcases extract e₂ hv2 with ⟨z₂, hz2, hEq⟩ | ⟨_, he2⟩
      · exact (hxy_not_s z₂ (fun h => hx'_not_int e₂ (h ▸ hz2))).2 hEq.symm
      · exact hne (Option.some.inj (he1.symm.trans he2))

/-- Case C2 for `K_5`: `w₀` splits 2+2 into `{a, b}` (adjacent to `x`) and `{c, d}` (adjacent to `y`) → `IsSub K33 G`! -/
private lemma lift_K5_two_two {n : ℕ}
    {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin n)}
    {x y : Fin (n + 1)} {x' : Fin n}
    (hxy : G.Adj x y) (hsx : y.succAbove x' = x)
    (hAdjNoX : ∀ a b, a ≠ x' → b ≠ x' → H.Adj a b → G.Adj (y.succAbove a) (y.succAbove b))
    (φ : Fin 5 ↪ Fin n) (P : Edge K5 → List (Fin n))
    (hP : ∀ e, IsPath H (φ e.1.1) (φ e.1.2) (P e))
    (hInt : ∀ e, ∀ v ∈ intern (P e), v ∉ range φ)
    (hDisj : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (intern (P e₁)).toFinset (intern (P e₂)).toFinset)
    (w₀ a b c d : Fin 5) (hw₀ : φ w₀ = x')
    (hdist : [w₀, a, b, c, d].Nodup)
    (hxa : G.Adj x (y.succAbove (match intern (dirPath P w₀ a (by
      have := (List.nodup_cons.mp hdist).1; simp only [List.mem_cons, not_or] at this; exact this.1)) with
      | [] => φ a | u :: _ => u)))
    (hxb : G.Adj x (y.succAbove (match intern (dirPath P w₀ b (by
      have := (List.nodup_cons.mp hdist).1; simp only [List.mem_cons, not_or] at this; exact this.2.1)) with
      | [] => φ b | u :: _ => u)))
    (hyc : G.Adj y (y.succAbove (match intern (dirPath P w₀ c (by
      have := (List.nodup_cons.mp hdist).1; simp only [List.mem_cons, not_or] at this; exact this.2.2.1)) with
      | [] => φ c | u :: _ => u)))
    (hyd : G.Adj y (y.succAbove (match intern (dirPath P w₀ d (by
      have := (List.nodup_cons.mp hdist).1; simp only [List.mem_cons, not_or] at this; exact this.2.2.2.1)) with
      | [] => φ d | u :: _ => u))) :
    IsSub K33 G := by
  let s := y.succAbove
  have hne : w₀ ≠ a ∧ w₀ ≠ b ∧ w₀ ≠ c ∧ w₀ ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hdist
    tauto
  rcases hne with ⟨hwa, hwb, hwc, hwd, hab, hac, had, hbc, hbd, hcd⟩
  have hx'_not_int : ∀ e, x' ∉ intern (P e) := fun e hx => hInt e x' hx ⟨w₀, hw₀⟩
  have hφ_ne_x' : ∀ w, w ≠ w₀ → φ w ≠ x' := fun w hw h => hw (φ.injective (h.trans hw₀.symm))
  have hxy_not_s : ∀ z, z ≠ x' → x ≠ s z ∧ y ≠ s z := by
    intro z hz
    exact ⟨fun h => hz (Fin.succAbove_right_injective (h.symm.trans hsx.symm)),
      fun h => Fin.succAbove_ne y z h.symm⟩
  -- φ' : Fin 6 ↪ Fin (n+1) : 0↦x, 1↦s(φ c), 2↦s(φ d), 3↦y, 4↦s(φ a), 5↦s(φ b)
  let φ'fn : Fin 6 → Fin (n + 1) := fun i =>
    match i.val with
    | 0 => x
    | 1 => s (φ c)
    | 2 => s (φ d)
    | 3 => y
    | 4 => s (φ a)
    | _ => s (φ b)
  have hφ'_inj : Function.Injective φ'fn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [φ'fn] at hij
    all_goals first
      | rfl
      | exact (hxy.ne hij).elim
      | exact (hxy.ne hij.symm).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwa.symm)).1 hij).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwb.symm)).1 hij).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwc.symm)).1 hij).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwd.symm)).1 hij).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwa.symm)).1 hij.symm).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwb.symm)).1 hij.symm).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwc.symm)).1 hij.symm).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwd.symm)).1 hij.symm).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwa.symm)).2 hij).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwb.symm)).2 hij).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwc.symm)).2 hij).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwd.symm)).2 hij).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwa.symm)).2 hij.symm).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwb.symm)).2 hij.symm).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwc.symm)).2 hij.symm).elim
      | exact ((hxy_not_s _ (hφ_ne_x' _ hwd.symm)).2 hij.symm).elim
      | (have := φ.injective (Fin.succAbove_right_injective hij);
         first | exact (hab this).elim | exact (hab this.symm).elim
               | exact (hac this).elim | exact (hac this.symm).elim
               | exact (had this).elim | exact (had this.symm).elim
               | exact (hbc this).elim | exact (hbc this.symm).elim
               | exact (hbd this).elim | exact (hbd this.symm).elim
               | exact (hcd this).elim | exact (hcd this.symm).elim)
  let φ' : Fin 6 ↪ Fin (n + 1) := ⟨φ'fn, hφ'_inj⟩
  -- Helper to lift a directed K5 path from w₀ to u (replacing x' by p ∈ {x, y})
  have mkFromW0 : ∀ (u : Fin 5) (hu : w₀ ≠ u) (p : Fin (n + 1)) (hp : p = x ∨ p = y),
      G.Adj p (s (match intern (dirPath P w₀ u hu) with | [] => φ u | z :: _ => z)) →
      IsPath G p (s (φ u)) (p :: ((intern (dirPath P w₀ u hu)).map s ++ [s (φ u)])) := by
    intro u hu p hp hadj
    have hdp := dirPath_isPath φ P hP w₀ u hu
    have hd := path_decomp hdp (fun h => hu (φ.injective h))
    have hch := hd ▸ hdp.1
    have hnd := hd ▸ hdp.2.1
    set M := intern (dirPath P w₀ u hu)
    have hx'M : x' ∉ M := fun hx => hx'_not_int (edgeOf w₀ u hu) ((dirPath_intern_mem φ P hP w₀ u hu x').mp hx)
    have htail_ch : ((M ++ [φ u]).map s).IsChain G.Adj := by
      have h1 : (M ++ [φ u]).IsChain H.Adj := by
        cases hm : M with
        | nil => exact List.isChain_singleton _
        | cons z t => rw [hm] at hch; exact (List.isChain_cons_cons.mp hch).2
      exact isChain_map_of_imp h1 fun z₁ z₂ hz1 hz2 h12 => by
        have h1' : z₁ ≠ x' := by
          rcases List.mem_append.mp hz1 with h | h
          · exact fun he => hx'M (he ▸ h)
          · rw [List.mem_singleton] at h; exact h ▸ hφ_ne_x' u hu.symm
        have h2' : z₂ ≠ x' := by
          rcases List.mem_append.mp hz2 with h | h
          · exact fun he => hx'M (he ▸ h)
          · rw [List.mem_singleton] at h; exact h ▸ hφ_ne_x' u hu.symm
        exact hAdjNoX z₁ z₂ h1' h2' h12
    have htail_nd : (M.map s ++ [s (φ u)]).Nodup := by
      simpa using (List.nodup_cons.mp hnd).2.map Fin.succAbove_right_injective
    have hp_not : p ∉ M.map s ++ [s (φ u)] := by
      simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, hsz⟩
        have hzx' : z ≠ x' := fun h => hx'M (h ▸ hz)
        rcases hp with rfl | rfl
        · exact (hxy_not_s z hzx').1 hsz.symm
        · exact (hxy_not_s z hzx').2 hsz.symm
      · rcases hp with rfl | rfl
        · exact (hxy_not_s (φ u) (hφ_ne_x' u hu.symm)).1
        · exact (hxy_not_s (φ u) (hφ_ne_x' u hu.symm)).2
    have hfull_ch : (p :: (M.map s ++ [s (φ u)])).IsChain G.Adj := by
      cases hm : M with
      | nil =>
        simp only [hm] at hadj
        exact List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩
      | cons z t =>
        simp only [hm] at hadj htail_ch
        exact List.isChain_cons_cons.mpr ⟨hadj, by simpa using htail_ch⟩
    exact ⟨hfull_ch, List.nodup_cons.mpr ⟨hp_not, htail_nd⟩, rfl, getLast?_cons_append_singleton _ _ _⟩
  -- Helper to lift a directed K5 path between u, v ≠ w₀
  have mkBetween : ∀ (u v : Fin 5) (huv : u ≠ v) (hu : u ≠ w₀) (hv : v ≠ w₀),
      IsPath G (s (φ u)) (s (φ v)) ((dirPath P u v huv).map s) := by
    intro u v huv hu hv
    have hdp := dirPath_isPath φ P hP u v huv
    have hx'not : x' ∉ dirPath P u v huv := by
      rw [path_decomp hdp (fun h => huv (φ.injective h))]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
      exact ⟨(hφ_ne_x' u hu).symm,
        fun hx => hx'_not_int (edgeOf u v huv) ((dirPath_intern_mem φ P hP u v huv x').mp hx),
        (hφ_ne_x' v hv).symm⟩
    exact lift_path_avoid hAdjNoX hdp hx'not
  -- Paths for the 9 edges of K33
  let p03 : List (Fin (n + 1)) := [x, y]
  let p04 : List (Fin (n + 1)) := x :: ((intern (dirPath P w₀ a hwa)).map s ++ [s (φ a)])
  let p05 : List (Fin (n + 1)) := x :: ((intern (dirPath P w₀ b hwb)).map s ++ [s (φ b)])
  let p13 : List (Fin (n + 1)) := (y :: ((intern (dirPath P w₀ c hwc)).map s ++ [s (φ c)])).reverse
  let p23 : List (Fin (n + 1)) := (y :: ((intern (dirPath P w₀ d hwd)).map s ++ [s (φ d)])).reverse
  let p14 : List (Fin (n + 1)) := (dirPath P c a hac.symm).map s
  let p15 : List (Fin (n + 1)) := (dirPath P c b hbc.symm).map s
  let p24 : List (Fin (n + 1)) := (dirPath P d a had.symm).map s
  let p25 : List (Fin (n + 1)) := (dirPath P d b hbd.symm).map s
  let P' : Edge K33 → List (Fin (n + 1)) := fun e =>
    match e.1.1.val, e.1.2.val with
    | 0, 3 => p03 | 0, 4 => p04 | 0, 5 => p05
    | 1, 3 => p13 | 1, 4 => p14 | 1, 5 => p15
    | 2, 3 => p23 | 2, 4 => p24 | _, _ => p25
  -- Map each K33 edge (except (0,3)) to its originating K5 edge
  let origEdge : Edge K33 → Option (Edge K5) := fun e =>
    match e.1.1.val, e.1.2.val with
    | 0, 3 => none
    | 0, 4 => some (edgeOf w₀ a hwa)
    | 0, 5 => some (edgeOf w₀ b hwb)
    | 1, 3 => some (edgeOf w₀ c hwc)
    | 1, 4 => some (edgeOf c a hac.symm)
    | 1, 5 => some (edgeOf c b hbc.symm)
    | 2, 3 => some (edgeOf w₀ d hwd)
    | 2, 4 => some (edgeOf d a had.symm)
    | _, _ => some (edgeOf d b hbd.symm)
  have hK33_lr : ∀ e : Edge K33, e.1.1.val < 3 ∧ 3 ≤ e.1.2.val := by
    intro e
    have hadj := e.2.2
    have hlt := e.2.1
    simp only [K33, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact h
    · omega
  have hP'_path : ∀ e : Edge K33, IsPath G (φ' e.1.1) (φ' e.1.2) (P' e) := by
    intro e
    have ⟨h1, h2⟩ := hK33_lr e
    rcases e with ⟨⟨i, j⟩, hlt, hadj⟩
    dsimp only at h1 h2
    fin_cases i <;> fin_cases j <;> simp at h1 h2
    · exact path_pair hxy
    · exact mkFromW0 a hwa x (Or.inl rfl) hxa
    · exact mkFromW0 b hwb x (Or.inl rfl) hxb
    · exact path_reverse (mkFromW0 c hwc y (Or.inr rfl) hyc)
    · exact mkBetween c a hac.symm hwc.symm hwa.symm
    · exact mkBetween c b hbc.symm hwc.symm hwb.symm
    · exact path_reverse (mkFromW0 d hwd y (Or.inr rfl) hyd)
    · exact mkBetween d a had.symm hwd.symm hwa.symm
    · exact mkBetween d b hbd.symm hwd.symm hwb.symm
  have hP'_int_mem : ∀ (e : Edge K33) (v : Fin (n + 1)), v ∈ intern (P' e) →
      ∃ f : Edge K5, origEdge e = some f ∧ ∃ z ∈ intern (P f), s z = v := by
    intro e v hv
    have ⟨h1, h2⟩ := hK33_lr e
    rcases e with ⟨⟨i, j⟩, hlt, hadj⟩
    dsimp only at h1 h2
    fin_cases i <;> fin_cases j <;> simp at h1 h2
    · simp [P', p03, intern] at hv
    · refine ⟨edgeOf w₀ a hwa, rfl, ?_⟩
      simp only [P', p04, intern_cons_append_singleton, List.mem_map] at hv
      rcases hv with ⟨z, hz, rfl⟩
      exact ⟨z, (dirPath_intern_mem φ P hP w₀ a hwa z).mp hz, rfl⟩
    · refine ⟨edgeOf w₀ b hwb, rfl, ?_⟩
      simp only [P', p05, intern_cons_append_singleton, List.mem_map] at hv
      rcases hv with ⟨z, hz, rfl⟩
      exact ⟨z, (dirPath_intern_mem φ P hP w₀ b hwb z).mp hz, rfl⟩
    · refine ⟨edgeOf w₀ c hwc, rfl, ?_⟩
      have hpc := mkFromW0 c hwc y (Or.inr rfl) hyc
      have hne_yc : y ≠ s (φ c) := (hxy_not_s (φ c) (hφ_ne_x' c hwc.symm)).2
      have hv' := (intern_reverse_mem hpc hne_yc v).mp hv
      simp only [intern_cons_append_singleton, List.mem_map] at hv'
      rcases hv' with ⟨z, hz, rfl⟩
      exact ⟨z, (dirPath_intern_mem φ P hP w₀ c hwc z).mp hz, rfl⟩
    · refine ⟨edgeOf c a hac.symm, rfl, ?_⟩
      simp only [P', p14, intern_map, List.mem_map] at hv
      rcases hv with ⟨z, hz, rfl⟩
      exact ⟨z, (dirPath_intern_mem φ P hP c a hac.symm z).mp hz, rfl⟩
    · refine ⟨edgeOf c b hbc.symm, rfl, ?_⟩
      simp only [P', p15, intern_map, List.mem_map] at hv
      rcases hv with ⟨z, hz, rfl⟩
      exact ⟨z, (dirPath_intern_mem φ P hP c b hbc.symm z).mp hz, rfl⟩
    · refine ⟨edgeOf w₀ d hwd, rfl, ?_⟩
      have hpd := mkFromW0 d hwd y (Or.inr rfl) hyd
      have hne_yd : y ≠ s (φ d) := (hxy_not_s (φ d) (hφ_ne_x' d hwd.symm)).2
      have hv' := (intern_reverse_mem hpd hne_yd v).mp hv
      simp only [intern_cons_append_singleton, List.mem_map] at hv'
      rcases hv' with ⟨z, hz, rfl⟩
      exact ⟨z, (dirPath_intern_mem φ P hP w₀ d hwd z).mp hz, rfl⟩
    · refine ⟨edgeOf d a had.symm, rfl, ?_⟩
      simp only [P', p24, intern_map, List.mem_map] at hv
      rcases hv with ⟨z, hz, rfl⟩
      exact ⟨z, (dirPath_intern_mem φ P hP d a had.symm z).mp hz, rfl⟩
    · refine ⟨edgeOf d b hbd.symm, rfl, ?_⟩
      simp only [P', p25, intern_map, List.mem_map] at hv
      rcases hv with ⟨z, hz, rfl⟩
      exact ⟨z, (dirPath_intern_mem φ P hP d b hbd.symm z).mp hz, rfl⟩
  have horig_inj : ∀ e₁ e₂ : Edge K33, ∀ f : Edge K5,
      origEdge e₁ = some f → origEdge e₂ = some f → e₁ = e₂ := by
    let leftV : Fin 6 → Fin 5 := fun i =>
      match i.val with | 0 => w₀ | 1 => c | _ => d
    let rightV : Fin 6 → Fin 5 := fun j =>
      match j.val with | 3 => w₀ | 4 => a | _ => b
    have hlr_edge : ∀ e : Edge K33, ∀ f : Edge K5, origEdge e = some f →
        (f.1.1 = leftV e.1.1 ∧ f.1.2 = rightV e.1.2) ∨
        (f.1.1 = rightV e.1.2 ∧ f.1.2 = leftV e.1.1) := by
      intro e f hf
      have ⟨h1, h2⟩ := hK33_lr e
      rcases e with ⟨⟨i, j⟩, _, _⟩
      dsimp only at h1 h2
      fin_cases i <;> fin_cases j <;> simp at h1 h2
      all_goals
        dsimp only [origEdge] at hf
        cases hf
      all_goals
        dsimp only [leftV, rightV, edgeOf]
        split_ifs <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    have hleft_inj : ∀ i₁ i₂ : Fin 6, i₁.val < 3 → i₂.val < 3 → leftV i₁ = leftV i₂ → i₁ = i₂ := by
      intro i₁ i₂ h1 h2 heq
      fin_cases i₁ <;> fin_cases i₂ <;> simp [leftV] at h1 h2 heq
      all_goals first
        | rfl
        | exact (hwc heq).elim | exact (hwc heq.symm).elim
        | exact (hwd heq).elim | exact (hwd heq.symm).elim
        | exact (hcd heq).elim | exact (hcd heq.symm).elim
    have hright_inj : ∀ j₁ j₂ : Fin 6, 3 ≤ j₁.val → 3 ≤ j₂.val → rightV j₁ = rightV j₂ → j₁ = j₂ := by
      intro j₁ j₂ h1 h2 heq
      fin_cases j₁ <;> fin_cases j₂ <;> simp [rightV] at h1 h2 heq
      all_goals first
        | rfl
        | exact (hwa heq).elim | exact (hwa heq.symm).elim
        | exact (hwb heq).elim | exact (hwb heq.symm).elim
        | exact (hab heq).elim | exact (hab heq.symm).elim
    have hcross : ∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val → leftV i = rightV j → i.val = 0 ∧ j.val = 3 := by
      intro i j h1 h2 heq
      fin_cases i <;> fin_cases j <;> simp [leftV, rightV] at h1 h2 heq
      all_goals first
        | exact ⟨rfl, rfl⟩
        | exact (hwa heq).elim | exact (hwb heq).elim
        | exact (hwc heq.symm).elim | exact (hac heq.symm).elim | exact (hbc heq.symm).elim
        | exact (hwd heq.symm).elim | exact (had heq.symm).elim | exact (hbd heq.symm).elim
    intro e₁ e₂ f h1 h2
    have hlr1 := hlr_edge e₁ f h1
    have hlr2 := hlr_edge e₂ f h2
    have ⟨h1l, h1r⟩ := hK33_lr e₁
    have ⟨h2l, h2r⟩ := hK33_lr e₂
    have hnot03 : ∀ e : Edge K33, origEdge e = some f → ¬ (e.1.1.val = 0 ∧ e.1.2.val = 3) := by
      intro e he ⟨hi, hj⟩
      simp [origEdge, hi, hj] at he
    rcases hlr1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hlr2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact Subtype.ext (Prod.ext
        (hleft_inj _ _ h1l h2l (ha1.symm.trans ha2))
        (hright_inj _ _ h1r h2r (hb1.symm.trans hb2)))
    · have ⟨hi1, _⟩ := hcross _ _ h1l h2r (ha1.symm.trans ha2)
      have ⟨_, hj1⟩ := hcross _ _ h2l h1r (hb2.symm.trans hb1)
      exact (hnot03 e₁ h1 ⟨hi1, hj1⟩).elim
    · have ⟨hi1, _⟩ := hcross _ _ h1l h2r (hb1.symm.trans hb2)
      have ⟨_, hj1⟩ := hcross _ _ h2l h1r (ha2.symm.trans ha1)
      exact (hnot03 e₁ h1 ⟨hi1, hj1⟩).elim
    · exact Subtype.ext (Prod.ext
        (hleft_inj _ _ h1l h2l (hb1.symm.trans hb2))
        (hright_inj _ _ h1r h2r (ha1.symm.trans ha2)))
  refine ⟨φ', P', hP'_path, ?_, ?_⟩
  · intro e v hv ⟨k, hk⟩
    obtain ⟨f, _, z, hz, rfl⟩ := hP'_int_mem e v hv
    have hzx' : z ≠ x' := fun h => hx'_not_int f (h ▸ hz)
    fin_cases k <;> dsimp only [φ', φ'fn, Function.Embedding.coeFn_mk] at hk
    · exact (hxy_not_s z hzx').1 hk
    · exact hInt f z hz ⟨c, Fin.succAbove_right_injective hk⟩
    · exact hInt f z hz ⟨d, Fin.succAbove_right_injective hk⟩
    · exact (hxy_not_s z hzx').2 hk
    · exact hInt f z hz ⟨a, Fin.succAbove_right_injective hk⟩
    · exact hInt f z hz ⟨b, Fin.succAbove_right_injective hk⟩
  · intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [List.mem_toFinset] at hv1 hv2
    obtain ⟨f₁, hf1, z₁, hz1, rfl⟩ := hP'_int_mem e₁ v hv1
    obtain ⟨f₂, hf2, z₂, hz2, hEq⟩ := hP'_int_mem e₂ (s z₁) hv2
    have := Fin.succAbove_right_injective hEq; subst this
    have hfne : f₁ ≠ f₂ := fun h => hne (horig_inj e₁ e₂ f₁ hf1 (h ▸ hf2))
    exact Finset.disjoint_left.mp (hDisj f₁ f₂ hfne)
      (List.mem_toFinset.mpr hz1) (List.mem_toFinset.mpr hz2)

/-- Helper: given a neighbor `u` of `w₀` in `K` (with `φ w₀ = x'`), its first vertex after `x'` in `dirPath P w₀ u`
    is `H`-adjacent to `x'`, hence `G`-adjacent to `x` or `y` after mapping by `s`. -/
private lemma branch_nb_adj {m n : ℕ} {K : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin n)}
    {x y : Fin (n + 1)} {x' : Fin n}
    (hAdjX : ∀ b, b ≠ x' → H.Adj x' b → G.Adj x (y.succAbove b) ∨ G.Adj y (y.succAbove b))
    (φ : Fin m ↪ Fin n) (P : Edge K → List (Fin n))
    (hP : ∀ e, IsPath H (φ e.1.1) (φ e.1.2) (P e))
    (hInt : ∀ e, ∀ v ∈ intern (P e), v ∉ range φ)
    (w₀ u : Fin m) (hw₀ : φ w₀ = x') (hu : K.Adj w₀ u) :
    let nb := match intern (dirPath P w₀ u hu) with | [] => φ u | z :: _ => z
    G.Adj x (y.succAbove nb) ∨ G.Adj y (y.succAbove nb) := by
  have hdp := dirPath_isPath φ P hP w₀ u hu
  have hd := path_decomp hdp (fun h => hu.ne (φ.injective h))
  have hch : (x' :: (intern (dirPath P w₀ u hu) ++ [φ u])).IsChain H.Adj := by
    rw [← hw₀]; exact hd ▸ hdp.1
  have hx'M : x' ∉ intern (dirPath P w₀ u hu) := fun hx =>
    hInt (edgeOf w₀ u hu) x' ((dirPath_intern_mem φ P hP w₀ u hu x').mp hx) ⟨w₀, hw₀⟩
  have haux : ∀ (M : List (Fin n)), (x' :: (M ++ [φ u])).IsChain H.Adj → x' ∉ M →
      G.Adj x (y.succAbove (match M with | [] => φ u | z :: _ => z)) ∨
      G.Adj y (y.succAbove (match M with | [] => φ u | z :: _ => z)) := by
    intro M hM hnot
    cases M with
    | nil => exact hAdjX (φ u) (fun h => hu.ne (φ.injective (hw₀.trans h.symm))) (List.isChain_cons_cons.mp hM).1
    | cons z t =>
      exact hAdjX z (fun h => hnot (h ▸ List.mem_cons_self)) (List.isChain_cons_cons.mp hM).1
  exact haux (intern (dirPath P w₀ u hu)) hch hx'M

/-- Relate the first vertex of `dirPath P w₀ u` to the endpoints of `P e` when `e` is incident to `w₀`. -/
private lemma dirPath_nb_eq {m n : ℕ} {K : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (φ : Fin m ↪ Fin n) (P : Edge K → List (Fin n))
    (hP : ∀ e, IsPath H (φ e.1.1) (φ e.1.2) (P e))
    (e : Edge K) (w₀ : Fin m) :
    (∀ h1 : e.1.1 = w₀,
      (match intern (dirPath P w₀ e.1.2 (h1 ▸ e.2.2)) with | [] => φ e.1.2 | z :: _ => z) =
      (match intern (P e) with | [] => φ e.1.2 | z :: _ => z)) ∧
    (∀ h2 : e.1.2 = w₀,
      (match intern (dirPath P w₀ e.1.1 (h2 ▸ e.2.2.symm)) with | [] => φ e.1.1 | z :: _ => z) =
      (match (intern (P e)).reverse with | [] => φ e.1.1 | z :: _ => z)) := by
  constructor
  · intro h1
    rcases e with ⟨⟨a, b⟩, hlt, hadj⟩
    dsimp only at h1; subst h1
    simp only [dirPath, dif_pos hlt]
  · intro h2
    rcases e with ⟨⟨a, b⟩, hlt, hadj⟩
    dsimp only at h2; subst h2
    have hnlt : ¬ b < a := not_lt.mpr (le_of_lt hlt)
    simp only [dirPath, dif_neg hnlt]
    have hd := path_decomp (hP ⟨(a, b), hlt, hadj⟩) (fun h => (ne_of_lt hlt) (φ.injective h))
    have hrev : (P ⟨(a, b), hlt, hadj⟩).reverse =
        φ b :: ((intern (P ⟨(a, b), hlt, hadj⟩)).reverse ++ [φ a]) := by
      conv_lhs => rw [hd]
      simp [List.reverse_append]
    rw [hrev, intern_cons_append_singleton]

private lemma part2 :
    ∀ n (G : SimpleGraph (Fin (n + 1))) (H : SimpleGraph (Fin n)) x y x',
      let s := y.succAbove
      G.Adj x y → s x' = x →
      (∀ a b, H.Adj a b ↔ a ≠ b ∧ (G.Adj (s a) (s b) ∨ (a = x' ∧ G.Adj y (s b)) ∨ (b = x' ∧ G.Adj (s a) y))) →
      NoK G → NoK H := by
  intro n G H x y x'
  dsimp only
  intro hxy hsx hH hNoK hKH
  obtain ⟨hAdjNoX, hAdjX⟩ := contraction_adj_cases hsx hH
  -- Case split on K5 vs K33
  rcases hKH with ⟨φ, P, hP, hInt, hDisj⟩ | ⟨φ, P, hP, hInt, hDisj⟩
  · -- K5 in H
    by_cases hx'φ : x' ∈ range φ
    · rcases hx'φ with ⟨w₀, hw₀⟩
      -- For each u ≠ w₀ in Fin 5, check if nb attaches to x or y
      let attX : Fin 5 → Prop := fun u =>
        if hu : w₀ ≠ u then
          G.Adj x (y.succAbove (match intern (dirPath P w₀ u hu) with | [] => φ u | z :: _ => z))
        else False
      let attY : Fin 5 → Prop := fun u =>
        if hu : w₀ ≠ u then
          G.Adj y (y.succAbove (match intern (dirPath P w₀ u hu) with | [] => φ u | z :: _ => z))
        else False
      have hor : ∀ u : Fin 5, w₀ ≠ u → attX u ∨ attY u := fun u hu => by
        dsimp only [attX, attY]
        rw [dif_pos hu, dif_pos hu]
        exact branch_nb_adj hAdjX φ P hP hInt w₀ u hw₀ hu
      let others : Finset (Fin 5) := Finset.univ.erase w₀
      have hcard_oth : others.card = 4 := by simp [others]
      let sx := others.filter attX
      let sy := others.filter (fun u => ¬ attX u)
      have hpart : sx.card + sy.card = 4 := by
        rw [Finset.card_filter_add_card_filter_not, hcard_oth]
      by_cases hsy_le : sy.card ≤ 1
      · -- At most 1 neighbor fails attX ⇒ lift_branch_le_one with p = x, q = y
        have hsy_opt : ∃ eStar : Option (Edge K5),
            ∀ u (hu : u ∈ others), (eStar ≠ some (edgeOf w₀ u (Finset.ne_of_mem_erase hu).symm) → attX u) ∧
              (eStar = some (edgeOf w₀ u (Finset.ne_of_mem_erase hu).symm) → attY u) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsy_le with h0 | h1
          · refine ⟨none, fun u hu => ⟨fun _ => ?_, fun h => by simp at h⟩⟩
            by_contra hnx
            have hmem : u ∈ sy := Finset.mem_filter.mpr ⟨hu, hnx⟩
            rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
          · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h1
            have hu₀_mem : u₀ ∈ sy := by rw [hu₀]; simp
            have hu₀_oth : u₀ ∈ others := (Finset.mem_filter.mp hu₀_mem).1
            have hu₀_ne : w₀ ≠ u₀ := (Finset.ne_of_mem_erase hu₀_oth).symm
            refine ⟨some (edgeOf w₀ u₀ hu₀_ne), fun u hu => ?_⟩
            have hu_ne : w₀ ≠ u := (Finset.ne_of_mem_erase hu).symm
            constructor
            · intro hne
              by_contra hnx
              have hmem : u ∈ sy := Finset.mem_filter.mpr ⟨hu, hnx⟩
              rw [hu₀, Finset.mem_singleton] at hmem; subst hmem
              exact hne rfl
            · intro heq
              have he := Option.some.inj heq
              rw [edgeOf_eq_iff] at he
              have huu0 : u = u₀ := by
                rcases he with ⟨_, h⟩ | ⟨h, _⟩
                · exact h.symm
                · exact (hu_ne h).elim
              subst huu0
              exact (hor u hu_ne).resolve_left (Finset.mem_filter.mp hu₀_mem).2
        obtain ⟨eStar, heStar⟩ := hsy_opt
        apply hNoK; apply Or.inl
        refine lift_branch_le_one hxy (Or.inl rfl) (Or.inr rfl) hsx hAdjNoX φ P hP hInt hDisj w₀ hw₀ eStar ?_
        intro e
        constructor
        · intro h1
          have h2 : w₀ ≠ e.1.2 := h1 ▸ (ne_of_lt e.2.1)
          have hoth : e.1.2 ∈ others := Finset.mem_erase.mpr ⟨h2.symm, Finset.mem_univ _⟩
          have heq_e : edgeOf w₀ e.1.2 h2 = e := by
            rcases e with ⟨⟨a, b⟩, hlt, hadj⟩; dsimp only at h1 ⊢; subst h1
            simp [edgeOf, dif_pos hlt]
          have hnb := (dirPath_nb_eq φ P hP e w₀).1 h1
          have ⟨hx1, hy1⟩ := heStar e.1.2 hoth
          rw [heq_e] at hx1 hy1
          constructor
          · intro hne; have := hx1 hne; simp only [attX, dif_pos h2] at this; rwa [hnb] at this
          · intro heq; have := hy1 heq; simp only [attY, dif_pos h2] at this; rwa [hnb] at this
        · intro h2
          have h1 : w₀ ≠ e.1.1 := h2 ▸ (ne_of_lt e.2.1).symm
          have hoth : e.1.1 ∈ others := Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ _⟩
          have heq_e : edgeOf w₀ e.1.1 h1 = e := by
            rcases e with ⟨⟨a, b⟩, hlt, hadj⟩; dsimp only at h2 ⊢; subst h2
            simp [edgeOf, dif_neg (not_lt.mpr (le_of_lt hlt))]
          have hnb := (dirPath_nb_eq φ P hP e w₀).2 h2
          have ⟨hx1, hy1⟩ := heStar e.1.1 hoth
          rw [heq_e] at hx1 hy1
          constructor
          · intro hne; have := hx1 hne; simp only [attX, dif_pos h1] at this; rw [hnb] at this; exact this.symm
          · intro heq; have := hy1 heq; simp only [attY, dif_pos h1] at this; rw [hnb] at this; exact this.symm
      · -- sy.card ≥ 2. Check if sx.card ≤ 1 (then lift_branch_le_one with p = y, q = x) or sx.card = 2, sy.card = 2!
        by_cases hsx_le : sx.card ≤ 1
        · have hsx_opt : ∃ eStar : Option (Edge K5),
              ∀ u (hu : u ∈ others), (eStar ≠ some (edgeOf w₀ u (Finset.ne_of_mem_erase hu).symm) → attY u) ∧
                (eStar = some (edgeOf w₀ u (Finset.ne_of_mem_erase hu).symm) → attX u) := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsx_le with h0 | h1
            · refine ⟨none, fun u hu => ⟨fun _ => ?_, fun h => by simp at h⟩⟩
              have hu_ne : w₀ ≠ u := (Finset.ne_of_mem_erase hu).symm
              apply (hor u hu_ne).resolve_left
              intro hx
              have hmem : u ∈ sx := Finset.mem_filter.mpr ⟨hu, hx⟩
              rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
            · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h1
              have hu₀_mem : u₀ ∈ sx := by rw [hu₀]; simp
              have hu₀_oth : u₀ ∈ others := (Finset.mem_filter.mp hu₀_mem).1
              have hu₀_ne : w₀ ≠ u₀ := (Finset.ne_of_mem_erase hu₀_oth).symm
              refine ⟨some (edgeOf w₀ u₀ hu₀_ne), fun u hu => ?_⟩
              have hu_ne : w₀ ≠ u := (Finset.ne_of_mem_erase hu).symm
              constructor
              · intro hne
                apply (hor u hu_ne).resolve_left
                intro hx
                have hmem : u ∈ sx := Finset.mem_filter.mpr ⟨hu, hx⟩
                rw [hu₀, Finset.mem_singleton] at hmem; subst hmem
                exact hne rfl
              · intro heq
                have he := Option.some.inj heq
                rw [edgeOf_eq_iff] at he
                have huu0 : u = u₀ := by
                  rcases he with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h.symm
                  · exact (hu_ne h).elim
                subst huu0
                exact (Finset.mem_filter.mp hu₀_mem).2
          obtain ⟨eStar, heStar⟩ := hsx_opt
          apply hNoK; apply Or.inl
          refine lift_branch_le_one hxy.symm (Or.inr rfl) (Or.inl rfl) hsx hAdjNoX φ P hP hInt hDisj w₀ hw₀ eStar ?_
          intro e
          constructor
          · intro h1
            have h2 : w₀ ≠ e.1.2 := h1 ▸ (ne_of_lt e.2.1)
            have hoth : e.1.2 ∈ others := Finset.mem_erase.mpr ⟨h2.symm, Finset.mem_univ _⟩
            have heq_e : edgeOf w₀ e.1.2 h2 = e := by
              rcases e with ⟨⟨a, b⟩, hlt, hadj⟩; dsimp only at h1 ⊢; subst h1
              simp [edgeOf, dif_pos hlt]
            have hnb := (dirPath_nb_eq φ P hP e w₀).1 h1
            have ⟨hy1, hx1⟩ := heStar e.1.2 hoth
            rw [heq_e] at hy1 hx1
            constructor
            · intro hne; have := hy1 hne; simp only [attY, dif_pos h2] at this; rwa [hnb] at this
            · intro heq; have := hx1 heq; simp only [attX, dif_pos h2] at this; rwa [hnb] at this
          · intro h2
            have h1 : w₀ ≠ e.1.1 := h2 ▸ (ne_of_lt e.2.1).symm
            have hoth : e.1.1 ∈ others := Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ _⟩
            have heq_e : edgeOf w₀ e.1.1 h1 = e := by
              rcases e with ⟨⟨a, b⟩, hlt, hadj⟩; dsimp only at h2 ⊢; subst h2
              simp [edgeOf, dif_neg (not_lt.mpr (le_of_lt hlt))]
            have hnb := (dirPath_nb_eq φ P hP e w₀).2 h2
            have ⟨hy1, hx1⟩ := heStar e.1.1 hoth
            rw [heq_e] at hy1 hx1
            constructor
            · intro hne; have := hy1 hne; simp only [attY, dif_pos h1] at this; rw [hnb] at this; exact this.symm
            · intro heq; have := hx1 heq; simp only [attX, dif_pos h1] at this; rw [hnb] at this; exact this.symm
        · -- 2+2 split! sx.card = 2 and sy.card = 2!
          have hsx2 : sx.card = 2 := by omega
          have hsy2 : sy.card = 2 := by omega
          obtain ⟨a, b, hab, hsx_eq⟩ := Finset.card_eq_two.mp hsx2
          obtain ⟨c, d, hcd, hsy_eq⟩ := Finset.card_eq_two.mp hsy2
          have ha_sx : a ∈ sx := by rw [hsx_eq]; simp
          have hb_sx : b ∈ sx := by rw [hsx_eq]; simp
          have hc_sy : c ∈ sy := by rw [hsy_eq]; simp
          have hd_sy : d ∈ sy := by rw [hsy_eq]; simp
          have hwa : w₀ ≠ a := (Finset.ne_of_mem_erase (Finset.mem_filter.mp ha_sx).1).symm
          have hwb : w₀ ≠ b := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hb_sx).1).symm
          have hwc : w₀ ≠ c := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hc_sy).1).symm
          have hwd : w₀ ≠ d := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hd_sy).1).symm
          have hxa' : attX a := (Finset.mem_filter.mp ha_sx).2
          have hxb' : attX b := (Finset.mem_filter.mp hb_sx).2
          have hncx : ¬ attX c := (Finset.mem_filter.mp hc_sy).2
          have hndx : ¬ attX d := (Finset.mem_filter.mp hd_sy).2
          have hyc' : attY c := (hor c hwc).resolve_left hncx
          have hyd' : attY d := (hor d hwd).resolve_left hndx
          have hac : a ≠ c := fun h => hncx (h ▸ hxa')
          have had : a ≠ d := fun h => hndx (h ▸ hxa')
          have hbc : b ≠ c := fun h => hncx (h ▸ hxb')
          have hbd : b ≠ d := fun h => hndx (h ▸ hxb')
          have hdist : [w₀, a, b, c, d].Nodup := by
            simp [hwa, hwb, hwc, hwd, hab, hac, had, hbc, hbd, hcd]
          apply hNoK; apply Or.inr
          refine lift_K5_two_two hxy hsx hAdjNoX φ P hP hInt hDisj w₀ a b c d hw₀ hdist ?_ ?_ ?_ ?_
          · dsimp only [attX] at hxa'; rw [dif_pos hwa] at hxa'; exact hxa'
          · dsimp only [attX] at hxb'; rw [dif_pos hwb] at hxb'; exact hxb'
          · dsimp only [attY] at hyc'; rw [dif_pos hwc] at hyc'; exact hyc'
          · dsimp only [attY] at hyd'; rw [dif_pos hwd] at hyd'; exact hyd'
    · by_cases hx'int : ∃ e₀, x' ∈ intern (P e₀)
      · rcases hx'int with ⟨e₀, he₀⟩
        exact hNoK (Or.inl (lift_internal hxy hsx hAdjNoX hAdjX φ P hP hInt hDisj hx'φ e₀ he₀))
      · push_neg at hx'int
        exact hNoK (Or.inl (lift_unused hAdjNoX φ P hP hInt hDisj hx'φ hx'int))
  · -- K33 in H
    by_cases hx'φ : x' ∈ range φ
    · rcases hx'φ with ⟨w₀, hw₀⟩
      let nbs : Finset (Fin 6) := Finset.univ.filter (fun u => K33.Adj w₀ u)
      have hcard_nbs : nbs.card = 3 := by
        dsimp only [nbs, K33]
        fin_cases w₀ <;> decide
      let attX : Fin 6 → Prop := fun u =>
        if hu : K33.Adj w₀ u then
          G.Adj x (y.succAbove (match intern (dirPath P w₀ u hu) with | [] => φ u | z :: _ => z))
        else False
      let attY : Fin 6 → Prop := fun u =>
        if hu : K33.Adj w₀ u then
          G.Adj y (y.succAbove (match intern (dirPath P w₀ u hu) with | [] => φ u | z :: _ => z))
        else False
      have hor : ∀ u : Fin 6, K33.Adj w₀ u → attX u ∨ attY u := fun u hu => by
        dsimp only [attX, attY]
        rw [dif_pos hu, dif_pos hu]
        exact branch_nb_adj hAdjX φ P hP hInt w₀ u hw₀ hu
      let sx := nbs.filter attX
      let sy := nbs.filter (fun u => ¬ attX u)
      have hpart : sx.card + sy.card = 3 := by
        rw [Finset.card_filter_add_card_filter_not, hcard_nbs]
      -- Since sx.card + sy.card = 3, either sy.card ≤ 1 or sx.card ≤ 1!
      by_cases hsy_le : sy.card ≤ 1
      · have hsy_opt : ∃ eStar : Option (Edge K33),
            ∀ u (hu : u ∈ nbs),
              (eStar ≠ some (edgeOf w₀ u (Finset.mem_filter.mp hu).2) → attX u) ∧
              (eStar = some (edgeOf w₀ u (Finset.mem_filter.mp hu).2) → attY u) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsy_le with h0 | h1
          · refine ⟨none, fun u hu => ⟨fun _ => ?_, fun h => by simp at h⟩⟩
            by_contra hnx
            have hmem : u ∈ sy := Finset.mem_filter.mpr ⟨hu, hnx⟩
            rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
          · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h1
            have hu₀_mem : u₀ ∈ sy := by rw [hu₀]; simp
            have hu₀_nbs : u₀ ∈ nbs := (Finset.mem_filter.mp hu₀_mem).1
            have hu₀_adj : K33.Adj w₀ u₀ := (Finset.mem_filter.mp hu₀_nbs).2
            refine ⟨some (edgeOf w₀ u₀ hu₀_adj), fun u hu => ?_⟩
            have hu_adj : K33.Adj w₀ u := (Finset.mem_filter.mp hu).2
            constructor
            · intro hne
              by_contra hnx
              have hmem : u ∈ sy := Finset.mem_filter.mpr ⟨hu, hnx⟩
              rw [hu₀, Finset.mem_singleton] at hmem; subst hmem
              exact hne rfl
            · intro heq
              have he := Option.some.inj heq
              rw [edgeOf_eq_iff] at he
              have huu0 : u = u₀ := by
                rcases he with ⟨_, h⟩ | ⟨h, _⟩
                · exact h.symm
                · exact (hu_adj.ne h).elim
              subst huu0
              exact (hor u hu_adj).resolve_left (Finset.mem_filter.mp hu₀_mem).2
        obtain ⟨eStar, heStar⟩ := hsy_opt
        apply hNoK; apply Or.inr
        refine lift_branch_le_one hxy (Or.inl rfl) (Or.inr rfl) hsx hAdjNoX φ P hP hInt hDisj w₀ hw₀ eStar ?_
        intro e
        constructor
        · intro h1
          have hadj : K33.Adj w₀ e.1.2 := h1 ▸ e.2.2
          have hnbs : e.1.2 ∈ nbs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          have heq_e : edgeOf w₀ e.1.2 hadj = e := by
            rcases e with ⟨⟨a, b⟩, hlt, ha⟩; dsimp only at h1 ⊢; subst h1
            simp [edgeOf, dif_pos hlt]
          have hnb := (dirPath_nb_eq φ P hP e w₀).1 h1
          have ⟨hx1, hy1⟩ := heStar e.1.2 hnbs
          rw [heq_e] at hx1 hy1
          constructor
          · intro hne; have := hx1 hne; simp only [attX, dif_pos hadj] at this; rwa [hnb] at this
          · intro heq; have := hy1 heq; simp only [attY, dif_pos hadj] at this; rwa [hnb] at this
        · intro h2
          have hadj : K33.Adj w₀ e.1.1 := (h2 ▸ e.2.2).symm
          have hnbs : e.1.1 ∈ nbs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          have heq_e : edgeOf w₀ e.1.1 hadj = e := by
            rcases e with ⟨⟨a, b⟩, hlt, ha⟩; dsimp only at h2 ⊢; subst h2
            simp [edgeOf, dif_neg (not_lt.mpr (le_of_lt hlt))]
          have hnb := (dirPath_nb_eq φ P hP e w₀).2 h2
          have ⟨hx1, hy1⟩ := heStar e.1.1 hnbs
          rw [heq_e] at hx1 hy1
          constructor
          · intro hne; have := hx1 hne; simp only [attX, dif_pos hadj] at this; rw [hnb] at this; exact this.symm
          · intro heq; have := hy1 heq; simp only [attY, dif_pos hadj] at this; rw [hnb] at this; exact this.symm
      · have hsx_le : sx.card ≤ 1 := by omega
        have hsx_opt : ∃ eStar : Option (Edge K33),
            ∀ u (hu : u ∈ nbs),
              (eStar ≠ some (edgeOf w₀ u (Finset.mem_filter.mp hu).2) → attY u) ∧
              (eStar = some (edgeOf w₀ u (Finset.mem_filter.mp hu).2) → attX u) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsx_le with h0 | h1
          · refine ⟨none, fun u hu => ⟨fun _ => ?_, fun h => by simp at h⟩⟩
            have hu_adj : K33.Adj w₀ u := (Finset.mem_filter.mp hu).2
            apply (hor u hu_adj).resolve_left
            intro hx
            have hmem : u ∈ sx := Finset.mem_filter.mpr ⟨hu, hx⟩
            rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
          · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h1
            have hu₀_mem : u₀ ∈ sx := by rw [hu₀]; simp
            have hu₀_nbs : u₀ ∈ nbs := (Finset.mem_filter.mp hu₀_mem).1
            have hu₀_adj : K33.Adj w₀ u₀ := (Finset.mem_filter.mp hu₀_nbs).2
            refine ⟨some (edgeOf w₀ u₀ hu₀_adj), fun u hu => ?_⟩
            have hu_adj : K33.Adj w₀ u := (Finset.mem_filter.mp hu).2
            constructor
            · intro hne
              apply (hor u hu_adj).resolve_left
              intro hx
              have hmem : u ∈ sx := Finset.mem_filter.mpr ⟨hu, hx⟩
              rw [hu₀, Finset.mem_singleton] at hmem; subst hmem
              exact hne rfl
            · intro heq
              have he := Option.some.inj heq
              rw [edgeOf_eq_iff] at he
              have huu0 : u = u₀ := by
                rcases he with ⟨_, h⟩ | ⟨h, _⟩
                · exact h.symm
                · exact (hu_adj.ne h).elim
              subst huu0
              exact (Finset.mem_filter.mp hu₀_mem).2
        obtain ⟨eStar, heStar⟩ := hsx_opt
        apply hNoK; apply Or.inr
        refine lift_branch_le_one hxy.symm (Or.inr rfl) (Or.inl rfl) hsx hAdjNoX φ P hP hInt hDisj w₀ hw₀ eStar ?_
        intro e
        constructor
        · intro h1
          have hadj : K33.Adj w₀ e.1.2 := h1 ▸ e.2.2
          have hnbs : e.1.2 ∈ nbs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          have heq_e : edgeOf w₀ e.1.2 hadj = e := by
            rcases e with ⟨⟨a, b⟩, hlt, ha⟩; dsimp only at h1 ⊢; subst h1
            simp [edgeOf, dif_pos hlt]
          have hnb := (dirPath_nb_eq φ P hP e w₀).1 h1
          have ⟨hy1, hx1⟩ := heStar e.1.2 hnbs
          rw [heq_e] at hy1 hx1
          constructor
          · intro hne; have := hy1 hne; simp only [attY, dif_pos hadj] at this; rwa [hnb] at this
          · intro heq; have := hx1 heq; simp only [attX, dif_pos hadj] at this; rwa [hnb] at this
        · intro h2
          have hadj : K33.Adj w₀ e.1.1 := (h2 ▸ e.2.2).symm
          have hnbs : e.1.1 ∈ nbs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          have heq_e : edgeOf w₀ e.1.1 hadj = e := by
            rcases e with ⟨⟨a, b⟩, hlt, ha⟩; dsimp only at h2 ⊢; subst h2
            simp [edgeOf, dif_neg (not_lt.mpr (le_of_lt hlt))]
          have hnb := (dirPath_nb_eq φ P hP e w₀).2 h2
          have ⟨hy1, hx1⟩ := heStar e.1.1 hnbs
          rw [heq_e] at hy1 hx1
          constructor
          · intro hne; have := hy1 hne; simp only [attY, dif_pos hadj] at this; rw [hnb] at this; exact this.symm
          · intro heq; have := hx1 heq; simp only [attX, dif_pos hadj] at this; rw [hnb] at this; exact this.symm
    · by_cases hx'int : ∃ e₀, x' ∈ intern (P e₀)
      · rcases hx'int with ⟨e₀, he₀⟩
        exact hNoK (Or.inr (lift_internal hxy hsx hAdjNoX hAdjX φ P hP hInt hDisj hx'φ e₀ he₀))
      · push_neg at hx'int
        exact hNoK (Or.inr (lift_unused hAdjNoX φ P hP hInt hDisj hx'φ hx'int))

/-! ### Section 4: Part 3 — Cycle + external edge obstructions (`K_5` and `K_{3,3}`) -/

private def cycDist {m : ℕ} (a b : Fin m) : ℕ := (b.1 + m - a.1) % m

private lemma cycDist_lt {m : ℕ} (hm : 0 < m) (a b : Fin m) : cycDist a b < m :=
  Nat.mod_lt _ hm

private lemma cycDist_pos_of_ne {m : ℕ} {a b : Fin m} (hne : a ≠ b) : 0 < cycDist a b := by
  unfold cycDist
  have ha := a.isLt; have hb := b.isLt
  have hne' : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
  by_cases hle : a.1 ≤ b.1
  · have hlt : a.1 < b.1 := lt_of_le_of_ne hle hne'
    have : (b.1 + m - a.1) % m = b.1 - a.1 := by
      have heq : b.1 + m - a.1 = (b.1 - a.1) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : (b.1 + m - a.1) % m = b.1 + m - a.1 := Nat.mod_eq_of_lt (by omega)
    omega

private lemma cycDist_add_mod {m : ℕ} (hm : 0 < m) (a b : Fin m) :
    (a.1 + cycDist a b) % m = b.1 := by
  unfold cycDist
  have ha := a.isLt; have hb := b.isLt
  by_cases hle : a.1 ≤ b.1
  · have h1 : (b.1 + m - a.1) % m = b.1 - a.1 := by
      have heq : b.1 + m - a.1 = (b.1 - a.1) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [this, Nat.mod_eq_of_lt hb]
  · have h1 : (b.1 + m - a.1) % m = b.1 + m - a.1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : a.1 + (b.1 + m - a.1) = b.1 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma cycDist_ne_of_ne {m : ℕ} {a b c : Fin m} (hbc : b ≠ c) :
    cycDist a b ≠ cycDist a c := by
  intro heq
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a)
  have h1 := cycDist_add_mod hm a b
  have h2 := cycDist_add_mod hm a c
  rw [heq] at h1
  exact hbc (Fin.ext (h1.symm.trans h2))

private lemma cycDist_sub {m : ℕ} {a b c : Fin m} (h1 : cycDist a b < cycDist a c) :
    cycDist b c = cycDist a c - cycDist a b := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a)
  have hlt := cycDist_lt hm a c
  have hb := cycDist_add_mod hm a b
  have hc := cycDist_add_mod hm a c
  have hsum : (b.1 + (cycDist a c - cycDist a b)) % m = c.1 := by
    rw [← hb, Nat.mod_add_mod]
    have : a.1 + cycDist a b + (cycDist a c - cycDist a b) = a.1 + cycDist a c := by omega
    rw [this]; exact hc
  have hbc_lt : cycDist a c - cycDist a b < m := by omega
  -- Compare with cycDist b c
  have h2 := cycDist_add_mod hm b c
  have h3 : (b.1 + cycDist b c) % m = (b.1 + (cycDist a c - cycDist a b)) % m := h2.trans hsum.symm
  have hd_lt := cycDist_lt hm b c
  -- If (b + x) % m = (b + y) % m with x, y < m then x = y
  have hmod_eq : ∀ x y : ℕ, x < m → y < m → (b.1 + x) % m = (b.1 + y) % m → x = y := by
    intro x y hx hy hxy
    have hb_lt := b.isLt
    have h4 : (b.1 + x) % m = if b.1 + x < m then b.1 + x else b.1 + x - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : b.1 + x = (b.1 + x - m) + m := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h5 : (b.1 + y) % m = if b.1 + y < m then b.1 + y else b.1 + y - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : b.1 + y = (b.1 + y - m) + m := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h4, h5] at hxy
    split_ifs at hxy <;> omega
  exact hmod_eq _ _ hd_lt hbc_lt h3

private lemma cycDist_wrap {m : ℕ} {a c : Fin m} (hne : a ≠ c) :
    cycDist c a = m - cycDist a c := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a)
  have hpos := cycDist_pos_of_ne hne
  have hlt := cycDist_lt hm a c
  have hc := cycDist_add_mod hm a c
  have hca := cycDist_add_mod hm c a
  have hsum : (c.1 + (m - cycDist a c)) % m = a.1 := by
    rw [← hc, Nat.mod_add_mod]
    have : a.1 + cycDist a c + (m - cycDist a c) = a.1 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have h3 : (c.1 + cycDist c a) % m = (c.1 + (m - cycDist a c)) % m := hca.trans hsum.symm
  have hd_lt := cycDist_lt hm c a
  have hr_lt : m - cycDist a c < m := by omega
  have hmod_eq : ∀ x y : ℕ, x < m → y < m → (c.1 + x) % m = (c.1 + y) % m → x = y := by
    intro x y hx hy hxy
    have hc_lt := c.isLt
    have h4 : (c.1 + x) % m = if c.1 + x < m then c.1 + x else c.1 + x - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : c.1 + x = (c.1 + x - m) + m := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h5 : (c.1 + y) % m = if c.1 + y < m then c.1 + y else c.1 + y - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : c.1 + y = (c.1 + y - m) + m := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h4, h5] at hxy
    split_ifs at hxy <;> omega
  exact hmod_eq _ _ hd_lt hr_lt h3

/-- Cyclic arc along `C` from index `i` to index `j` (`i ≠ j`). -/
private def cycleArc {n : ℕ} (C : List (Fin n)) (hm : 0 < C.length) (i j : Fin C.length) : List (Fin n) :=
  (List.range (cycDist i j + 1)).map fun t => C.get ⟨(i.1 + t) % C.length, Nat.mod_lt _ hm⟩

private lemma cycleArc_isPath {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : List (Fin n)) (hm : 0 < C.length) (hnd : C.Nodup)
    (hcyc : ∀ (i : Fin C.length) (h : (i.1 + 1) % C.length < C.length),
      G.Adj (C.get i) (C.get ⟨(i.1 + 1) % C.length, h⟩))
    (i j : Fin C.length) (hij : i ≠ j) :
    IsPath G (C.get i) (C.get j) (cycleArc C hm i j) := by
  have hk_pos : 0 < cycDist i j := cycDist_pos_of_ne hij
  have hk_lt : cycDist i j < C.length := cycDist_lt hm i j
  have hchain : (cycleArc C hm i j).IsChain G.Adj := by
    unfold cycleArc
    rw [List.isChain_iff_getElem]
    intro r hr
    simp only [List.length_map, List.length_range] at hr
    simp only [List.getElem_map, List.getElem_range]
    have hstep : ((i.1 + r) % C.length + 1) % C.length = (i.1 + (r + 1)) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have h := hcyc ⟨(i.1 + r) % C.length, Nat.mod_lt _ hm⟩ (Nat.mod_lt _ hm)
    convert h using 2
    exact Fin.ext hstep.symm
  have hnodup : (cycleArc C hm i j).Nodup := by
    unfold cycleArc
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro t₁ ht₁ t₂ ht₂ hEq
    rw [List.mem_range] at ht₁ ht₂
    have hidx : (⟨(i.1 + t₁) % C.length, Nat.mod_lt _ hm⟩ : Fin C.length) =
        ⟨(i.1 + t₂) % C.length, Nat.mod_lt _ hm⟩ := by
      have hget := List.nodup_iff_injective_get.mp hnd hEq
      exact hget
    have hmod : (i.1 + t₁) % C.length = (i.1 + t₂) % C.length := congrArg Fin.val hidx
    have hi_lt := i.isLt
    have ht1_lt : t₁ < C.length := by omega
    have ht2_lt : t₂ < C.length := by omega
    have h4 : (i.1 + t₁) % C.length = if i.1 + t₁ < C.length then i.1 + t₁ else i.1 + t₁ - C.length := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : i.1 + t₁ = (i.1 + t₁ - C.length) + C.length := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h5 : (i.1 + t₂) % C.length = if i.1 + t₂ < C.length then i.1 + t₂ else i.1 + t₂ - C.length := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : i.1 + t₂ = (i.1 + t₂ - C.length) + C.length := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h4, h5] at hmod
    split_ifs at hmod <;> omega
  have hhd : (cycleArc C hm i j).head? = some (C.get i) := by
    unfold cycleArc
    rw [List.range_succ_eq_map, List.map_cons, List.head?_cons]
    simp only [Option.some.injEq]
    congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  have hlast : (cycleArc C hm i j).getLast? = some (C.get j) := by
    unfold cycleArc
    rw [List.getLast?_map]
    have hrg : (List.range (cycDist i j + 1)).getLast? = some (cycDist i j) := by
      rw [List.range_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ [])]
      simp
    rw [hrg]
    simp only [Option.map_some, Option.some.injEq]
    congr 1; exact Fin.ext (cycDist_add_mod hm i j)
  exact ⟨hchain, hnodup, hhd, hlast⟩

private lemma cycleArc_intern_mem {n : ℕ} (C : List (Fin n)) (hm : 0 < C.length)
    (i j : Fin C.length) (hij : i ≠ j) (v : Fin n) :
    v ∈ intern (cycleArc C hm i j) ↔
      ∃ t : ℕ, 0 < t ∧ t < cycDist i j ∧ v = C.get ⟨(i.1 + t) % C.length, Nat.mod_lt _ hm⟩ := by
  have hk_pos : 0 < cycDist i j := cycDist_pos_of_ne hij
  unfold cycleArc
  rw [intern_map, List.mem_map]
  have hrg : ∀ t, t ∈ intern (List.range (cycDist i j + 1)) ↔ 0 < t ∧ t < cycDist i j := by
    intro t
    have h1 : (List.range (cycDist i j + 1)).tail = (List.range (cycDist i j)).map (· + 1) := by
      rw [List.range_succ_eq_map]; simp
    have h2 : intern (List.range (cycDist i j + 1)) = (List.range (cycDist i j - 1)).map (· + 1) := by
      simp only [intern, h1, ← List.map_dropLast]
      cases hk : cycDist i j with
      | zero => omega
      | succ k' =>
        simp [List.range_succ, List.dropLast_append_of_ne_nil]
    rw [h2, List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [List.mem_range] at hs; omega
    · rintro ⟨hgt, hlt⟩
      exact ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hgt, hlt⟩ := (hrg t).mp ht
    exact ⟨t, hgt, hlt, rfl⟩
  · rintro ⟨t, hgt, hlt, rfl⟩
    exact ⟨t, (hrg t).mpr ⟨hgt, hlt⟩, rfl⟩

/-- Re-index a vertex on `cycleArc C hm b c` relative to base `a`, when `cycDist a b < cycDist a c`. -/
private lemma cycleArc_intern_rel {n : ℕ} (C : List (Fin n)) (hm : 0 < C.length)
    (a b c : Fin C.length) (hbc : cycDist a b < cycDist a c) (v : Fin n)
    (hv : v ∈ intern (cycleArc C hm b c)) :
    ∃ s : ℕ, cycDist a b < s ∧ s < cycDist a c ∧
      v = C.get ⟨(a.1 + s) % C.length, Nat.mod_lt _ hm⟩ := by
  have hne : b ≠ c := fun h => by subst h; omega
  obtain ⟨t, ht0, ht1, rfl⟩ := (cycleArc_intern_mem C hm b c hne v).mp hv
  rw [cycDist_sub hbc] at ht1
  refine ⟨cycDist a b + t, by omega, by omega, ?_⟩
  congr 1; apply Fin.ext; dsimp only
  rw [← cycDist_add_mod hm a b, Nat.mod_add_mod, Nat.add_assoc]

/-- Re-index a vertex on `cycleArc C hm c a` relative to base `a`, when `a ≠ c`. -/
private lemma cycleArc_intern_wrap {n : ℕ} (C : List (Fin n)) (hm : 0 < C.length)
    (a c : Fin C.length) (hac : a ≠ c) (v : Fin n)
    (hv : v ∈ intern (cycleArc C hm c a)) :
    ∃ s : ℕ, cycDist a c < s ∧ s < C.length ∧
      v = C.get ⟨(a.1 + s) % C.length, Nat.mod_lt _ hm⟩ := by
  obtain ⟨t, ht0, ht1, rfl⟩ := (cycleArc_intern_mem C hm c a hac.symm v).mp hv
  rw [cycDist_wrap hac] at ht1
  refine ⟨cycDist a c + t, by omega, by omega, ?_⟩
  congr 1; apply Fin.ext; dsimp only
  rw [← cycDist_add_mod hm a c, Nat.mod_add_mod, Nat.add_assoc]

private lemma cycIdx_inj {n : ℕ} {C : List (Fin n)} (hm : 0 < C.length) (hnd : C.Nodup)
    (a : Fin C.length) {s₁ s₂ : ℕ} (h1 : s₁ < C.length) (h2 : s₂ < C.length)
    (heq : C.get ⟨(a.1 + s₁) % C.length, Nat.mod_lt _ hm⟩ =
           C.get ⟨(a.1 + s₂) % C.length, Nat.mod_lt _ hm⟩) :
    s₁ = s₂ := by
  have ha_lt := a.isLt
  have hidx : (a.1 + s₁) % C.length = (a.1 + s₂) % C.length :=
    congrArg Fin.val (List.nodup_iff_injective_get.mp hnd heq)
  have h4 : (a.1 + s₁) % C.length = if a.1 + s₁ < C.length then a.1 + s₁ else a.1 + s₁ - C.length := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have heq' : a.1 + s₁ = (a.1 + s₁ - C.length) + C.length := by omega
      conv_lhs => rw [heq']
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h5 : (a.1 + s₂) % C.length = if a.1 + s₂ < C.length then a.1 + s₂ else a.1 + s₂ - C.length := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have heq' : a.1 + s₂ = (a.1 + s₂ - C.length) + C.length := by omega
      conv_lhs => rw [heq']
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h4, h5] at hidx
  split_ifs at hidx <;> omega

private lemma part3a_ordered {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    {C : List (Fin n)} (hNoK : NoK G) (hxy : G.Adj x y) (hC3 : 3 ≤ C.length)
    (hnd : C.Nodup)
    (hcyc : ∀ (i : Fin C.length) (h : (i.1 + 1) % C.length < C.length),
      G.Adj (C.get i) (C.get ⟨(i.1 + 1) % C.length, h⟩))
    (hxC : x ∉ C) (hyC : y ∉ C)
    (a b c : Fin C.length) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hord : cycDist a b < cycDist a c)
    (hxa : G.Adj x (C.get a)) (hxb : G.Adj x (C.get b)) (hxc : G.Adj x (C.get c))
    (hya : G.Adj y (C.get a)) (hyb : G.Adj y (C.get b)) (hyc : G.Adj y (C.get c)) :
    False := by
  have hm : 0 < C.length := by omega
  have hget_inj := List.nodup_iff_injective_get.mp hnd
  have hx_ne : ∀ i, x ≠ C.get i := fun i h => hxC (h ▸ List.get_mem C i)
  have hy_ne : ∀ i, y ≠ C.get i := fun i h => hyC (h ▸ List.get_mem C i)
  let φfn : Fin 5 → Fin n := fun i =>
    match i.val with
    | 0 => x
    | 1 => y
    | 2 => C.get a
    | 3 => C.get b
    | _ => C.get c
  have hφ_inj : Function.Injective φfn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [φfn] at hij
    all_goals first
      | rfl
      | exact (hxy.ne hij).elim | exact (hxy.ne hij.symm).elim
      | exact (hx_ne _ hij).elim | exact (hx_ne _ hij.symm).elim
      | exact (hy_ne _ hij).elim | exact (hy_ne _ hij.symm).elim
      | (have := hget_inj hij;
         first | exact (hab this).elim | exact (hab this.symm).elim
               | exact (hbc this).elim | exact (hbc this.symm).elim
               | exact (hac this).elim | exact (hac this.symm).elim)
  let φ : Fin 5 ↪ Fin n := ⟨φfn, hφ_inj⟩
  let P : Edge K5 → List (Fin n) := fun e =>
    match e.1.1.val, e.1.2.val with
    | 0, 1 => [x, y]
    | 0, 2 => [x, C.get a]
    | 0, 3 => [x, C.get b]
    | 0, 4 => [x, C.get c]
    | 1, 2 => [y, C.get a]
    | 1, 3 => [y, C.get b]
    | 1, 4 => [y, C.get c]
    | 2, 3 => cycleArc C hm a b
    | 3, 4 => cycleArc C hm b c
    | _, _ => (cycleArc C hm c a).reverse
  have hP_path : ∀ e : Edge K5, IsPath G (φ e.1.1) (φ e.1.2) (P e) := by
    intro e
    rcases e with ⟨⟨i, j⟩, hlt, _⟩
    fin_cases i <;> fin_cases j <;> simp at hlt
    · exact path_pair hxy
    · exact path_pair hxa
    · exact path_pair hxb
    · exact path_pair hxc
    · exact path_pair hya
    · exact path_pair hyb
    · exact path_pair hyc
    · exact cycleArc_isPath C hm hnd hcyc a b hab
    · exact path_reverse (cycleArc_isPath C hm hnd hcyc c a hac.symm)
    · exact cycleArc_isPath C hm hnd hcyc b c hbc
  -- Classify interior vertices of P e by s-interval relative to a!
  have hP_int : ∀ (e : Edge K5) (v : Fin n), v ∈ intern (P e) →
      ∃ s : ℕ, s < C.length ∧ v = C.get ⟨(a.1 + s) % C.length, Nat.mod_lt _ hm⟩ ∧
        ((e.1.1.val = 2 ∧ e.1.2.val = 3 ∧ 0 < s ∧ s < cycDist a b) ∨
         (e.1.1.val = 3 ∧ e.1.2.val = 4 ∧ cycDist a b < s ∧ s < cycDist a c) ∨
         (e.1.1.val = 2 ∧ e.1.2.val = 4 ∧ cycDist a c < s ∧ s < C.length)) := by
    intro e v hv
    rcases e with ⟨⟨i, j⟩, hlt, _⟩
    fin_cases i <;> fin_cases j <;> simp at hlt
    · simp [P, intern] at hv
    · simp [P, intern] at hv
    · simp [P, intern] at hv
    · simp [P, intern] at hv
    · simp [P, intern] at hv
    · simp [P, intern] at hv
    · simp [P, intern] at hv
    · dsimp only [P] at hv
      obtain ⟨t, ht0, ht1, rfl⟩ := (cycleArc_intern_mem C hm a b hab v).mp hv
      exact ⟨t, lt_trans ht1 (cycDist_lt hm a b), rfl, Or.inl ⟨rfl, rfl, ht0, ht1⟩⟩
    · dsimp only [P] at hv
      have hca := cycleArc_isPath C hm hnd hcyc c a hac.symm
      have hv' := (intern_reverse_mem hca (fun h => hac.symm (hget_inj h)) v).mp hv
      obtain ⟨s, hs0, hs1, rfl⟩ := cycleArc_intern_wrap C hm a c hac v hv'
      exact ⟨s, hs1, rfl, Or.inr (Or.inr ⟨rfl, rfl, hs0, hs1⟩)⟩
    · dsimp only [P] at hv
      obtain ⟨s, hs0, hs1, rfl⟩ := cycleArc_intern_rel C hm a b c hord v hv
      exact ⟨s, lt_trans hs1 (cycDist_lt hm a c), rfl, Or.inr (Or.inl ⟨rfl, rfl, hs0, hs1⟩)⟩
  have hK5 : IsSub K5 G := by
    refine ⟨φ, P, hP_path, ?_, ?_⟩
    · intro e v hv ⟨k, hk⟩
      obtain ⟨s, hs_lt, rfl, hcases⟩ := hP_int e v hv
      have hpos_b : 0 < cycDist a b := cycDist_pos_of_ne hab
      have hlt_c : cycDist a c < C.length := cycDist_lt hm a c
      have hs_ne : s ≠ 0 ∧ s ≠ cycDist a b ∧ s ≠ cycDist a c := by
        rcases hcases with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> omega
      fin_cases k <;> dsimp only [φ, φfn, Function.Embedding.coeFn_mk] at hk
      · exact hx_ne _ hk
      · exact hy_ne _ hk
      · have h0 : C.get a = C.get ⟨(a.1 + 0) % C.length, Nat.mod_lt _ hm⟩ := by
          congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
        rw [h0] at hk
        exact hs_ne.1 (cycIdx_inj hm hnd a hs_lt hm hk.symm)
      · have hb : C.get b = C.get ⟨(a.1 + cycDist a b) % C.length, Nat.mod_lt _ hm⟩ := by
          congr 1; exact Fin.ext (cycDist_add_mod hm a b).symm
        rw [hb] at hk
        exact hs_ne.2.1 (cycIdx_inj hm hnd a hs_lt (cycDist_lt hm a b) hk.symm)
      · have hc : C.get c = C.get ⟨(a.1 + cycDist a c) % C.length, Nat.mod_lt _ hm⟩ := by
          congr 1; exact Fin.ext (cycDist_add_mod hm a c).symm
        rw [hc] at hk
        exact hs_ne.2.2 (cycIdx_inj hm hnd a hs_lt hlt_c hk.symm)
    · intro e₁ e₂ hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [List.mem_toFinset] at hv1 hv2
      obtain ⟨s₁, hs1_lt, rfl, hc1⟩ := hP_int e₁ v hv1
      obtain ⟨s₂, hs2_lt, heq, hc2⟩ := hP_int e₂ _ hv2
      have hseq := cycIdx_inj hm hnd a hs1_lt hs2_lt heq
      subst hseq
      rcases hc1 with ⟨h1a, h1b, h1l, h1r⟩ | ⟨h1a, h1b, h1l, h1r⟩ | ⟨h1a, h1b, h1l, h1r⟩ <;>
      rcases hc2 with ⟨h2a, h2b, h2l, h2r⟩ | ⟨h2a, h2b, h2l, h2r⟩ | ⟨h2a, h2b, h2l, h2r⟩
      · exact hne (Subtype.ext (Prod.ext (Fin.ext (h1a.trans h2a.symm)) (Fin.ext (h1b.trans h2b.symm))))
      · omega
      · omega
      · omega
      · exact hne (Subtype.ext (Prod.ext (Fin.ext (h1a.trans h2a.symm)) (Fin.ext (h1b.trans h2b.symm))))
      · omega
      · omega
      · omega
      · exact hne (Subtype.ext (Prod.ext (Fin.ext (h1a.trans h2a.symm)) (Fin.ext (h1b.trans h2b.symm))))
  exact hNoK (Or.inl hK5)

private lemma part3 :
    ∀ n (G : SimpleGraph (Fin n)) x y (C : List (Fin n)),
      NoK G → G.Adj x y → 3 ≤ C.length → C.Nodup →
      (∀ (i : Fin C.length) h, G.Adj (C.get i) (C.get ⟨(i.1 + 1) % C.length, h⟩)) → x ∉ C → y ∉ C →
      let g := C.get; let d := fun a b : Fin C.length => (b.1 + C.length - a.1) % C.length
      (∀ a b c, a ≠ b → b ≠ c → a ≠ c → G.Adj x (g a) → G.Adj x (g b) → G.Adj x (g c) →
        G.Adj y (g a) → G.Adj y (g b) → ¬ G.Adj y (g c)) ∧
      (∀ a b c e, 0 < d a b → d a b < d a c → d a c < d a e →
        G.Adj x (g a) → G.Adj x (g c) → G.Adj y (g b) → ¬ G.Adj y (g e)) := by
  intro n G x y C hNoK hxy hC3 hnd hcyc hxC hyC
  have hm : 0 < C.length := by omega
  have hget_inj := List.nodup_iff_injective_get.mp hnd
  have hx_ne : ∀ i, x ≠ C.get i := fun i h => hxC (h ▸ List.get_mem C i)
  have hy_ne : ∀ i, y ≠ C.get i := fun i h => hyC (h ▸ List.get_mem C i)
  constructor
  · intro a b c hab hbc hac hxa hxb hxc hya hyb hyc
    rcases lt_or_gt_of_ne (cycDist_ne_of_ne (a := a) hbc) with hlt | hgt
    · exact part3a_ordered hNoK hxy hC3 hnd hcyc hxC hyC a b c hab hbc hac hlt hxa hxb hxc hya hyb hyc
    · exact part3a_ordered hNoK hxy hC3 hnd hcyc hxC hyC a c b hac hbc.symm hab hgt hxa hxc hxb hya hyc hyb
  · intro a b c e h0b hbc hce hxa hxc hyb hye
    change 0 < cycDist a b at h0b
    change cycDist a b < cycDist a c at hbc
    change cycDist a c < cycDist a e at hce
    have hlt_e : cycDist a e < C.length := cycDist_lt hm a e
    have hab : a ≠ b := fun h => by subst h; simp [cycDist] at h0b
    have hac : a ≠ c := fun h => by subst h; simp [cycDist] at hbc
    have hae : a ≠ e := fun h => by subst h; simp [cycDist] at hce
    have hbc_ne : b ≠ c := fun h => by subst h; omega
    have hbe_ne : b ≠ e := fun h => by subst h; omega
    have hce_ne : c ≠ e := fun h => by subst h; omega
    -- φ : Fin 6 ↪ Fin n: 0↦x, 1↦g b, 2↦g e (left <3); 3↦y, 4↦g a, 5↦g c (right ≥3)
    let φfn : Fin 6 → Fin n := fun i =>
      match i.val with
      | 0 => x
      | 1 => C.get b
      | 2 => C.get e
      | 3 => y
      | 4 => C.get a
      | _ => C.get c
    have hφ_inj : Function.Injective φfn := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [φfn] at hij
      all_goals first
        | rfl
        | exact (hxy.ne hij).elim | exact (hxy.ne hij.symm).elim
        | exact (hx_ne _ hij).elim | exact (hx_ne _ hij.symm).elim
        | exact (hy_ne _ hij).elim | exact (hy_ne _ hij.symm).elim
        | (have := hget_inj hij;
           first | exact (hab this).elim | exact (hab this.symm).elim
                 | exact (hac this).elim | exact (hac this.symm).elim
                 | exact (hae this).elim | exact (hae this.symm).elim
                 | exact (hbc_ne this).elim | exact (hbc_ne this.symm).elim
                 | exact (hbe_ne this).elim | exact (hbe_ne this.symm).elim
                 | exact (hce_ne this).elim | exact (hce_ne this.symm).elim)
    let φ : Fin 6 ↪ Fin n := ⟨φfn, hφ_inj⟩
    let P : Edge K33 → List (Fin n) := fun ed =>
      match ed.1.1.val, ed.1.2.val with
      | 0, 3 => [x, y]
      | 0, 4 => [x, C.get a]
      | 0, 5 => [x, C.get c]
      | 1, 3 => [C.get b, y]
      | 1, 4 => (cycleArc C hm a b).reverse
      | 1, 5 => cycleArc C hm b c
      | 2, 3 => [C.get e, y]
      | 2, 4 => cycleArc C hm e a
      | _, _ => (cycleArc C hm c e).reverse
    have hK33_lr : ∀ ed : Edge K33, ed.1.1.val < 3 ∧ 3 ≤ ed.1.2.val := by
      intro ed
      have hadj := ed.2.2; have hlt := ed.2.1
      simp only [K33, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact h
      · omega
    have hP_path : ∀ ed : Edge K33, IsPath G (φ ed.1.1) (φ ed.1.2) (P ed) := by
      intro ed
      have ⟨h1, h2⟩ := hK33_lr ed
      rcases ed with ⟨⟨i, j⟩, hlt, hadj⟩
      dsimp only at h1 h2
      fin_cases i <;> fin_cases j <;> simp at h1 h2
      · exact path_pair hxy
      · exact path_pair hxa
      · exact path_pair hxc
      · exact path_pair hyb.symm
      · exact path_reverse (cycleArc_isPath C hm hnd hcyc a b hab)
      · exact cycleArc_isPath C hm hnd hcyc b c hbc_ne
      · exact path_pair hye.symm
      · exact cycleArc_isPath C hm hnd hcyc e a hae.symm
      · exact path_reverse (cycleArc_isPath C hm hnd hcyc c e hce_ne)
    have hP_int : ∀ (ed : Edge K33) (v : Fin n), v ∈ intern (P ed) →
        ∃ s : ℕ, s < C.length ∧ v = C.get ⟨(a.1 + s) % C.length, Nat.mod_lt _ hm⟩ ∧
          ((ed.1.1.val = 1 ∧ ed.1.2.val = 4 ∧ 0 < s ∧ s < cycDist a b) ∨
           (ed.1.1.val = 1 ∧ ed.1.2.val = 5 ∧ cycDist a b < s ∧ s < cycDist a c) ∨
           (ed.1.1.val = 2 ∧ ed.1.2.val = 5 ∧ cycDist a c < s ∧ s < cycDist a e) ∨
           (ed.1.1.val = 2 ∧ ed.1.2.val = 4 ∧ cycDist a e < s ∧ s < C.length)) := by
      intro ed v hv
      have ⟨h1, h2⟩ := hK33_lr ed
      rcases ed with ⟨⟨i, j⟩, hlt, hadj⟩
      dsimp only at h1 h2
      fin_cases i <;> fin_cases j <;> simp at h1 h2
      · simp [P, intern] at hv
      · simp [P, intern] at hv
      · simp [P, intern] at hv
      · simp [P, intern] at hv
      · dsimp only [P] at hv
        have hab_p := cycleArc_isPath C hm hnd hcyc a b hab
        have hv' := (intern_reverse_mem hab_p (fun h => hab (hget_inj h)) v).mp hv
        obtain ⟨t, ht0, ht1, rfl⟩ := (cycleArc_intern_mem C hm a b hab v).mp hv'
        exact ⟨t, lt_trans ht1 (cycDist_lt hm a b), rfl, Or.inl ⟨rfl, rfl, ht0, ht1⟩⟩
      · dsimp only [P] at hv
        obtain ⟨s, hs0, hs1, rfl⟩ := cycleArc_intern_rel C hm a b c hbc v hv
        exact ⟨s, lt_trans hs1 (cycDist_lt hm a c), rfl, Or.inr (Or.inl ⟨rfl, rfl, hs0, hs1⟩)⟩
      · simp [P, intern] at hv
      · dsimp only [P] at hv
        obtain ⟨s, hs0, hs1, rfl⟩ := cycleArc_intern_wrap C hm a e hae v hv
        exact ⟨s, hs1, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hs0, hs1⟩))⟩
      · dsimp only [P] at hv
        have hce_p := cycleArc_isPath C hm hnd hcyc c e hce_ne
        have hv' := (intern_reverse_mem hce_p (fun h => hce_ne (hget_inj h)) v).mp hv
        obtain ⟨s, hs0, hs1, rfl⟩ := cycleArc_intern_rel C hm a c e hce v hv'
        exact ⟨s, lt_trans hs1 hlt_e, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hs0, hs1⟩))⟩
    have hK33 : IsSub K33 G := by
      refine ⟨φ, P, hP_path, ?_, ?_⟩
      · intro ed v hv ⟨k, hk⟩
        obtain ⟨s, hs_lt, rfl, hcases⟩ := hP_int ed v hv
        have hs_ne : s ≠ 0 ∧ s ≠ cycDist a b ∧ s ≠ cycDist a c ∧ s ≠ cycDist a e := by
          rcases hcases with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> omega
        fin_cases k <;> dsimp only [φ, φfn, Function.Embedding.coeFn_mk] at hk
        · exact hx_ne _ hk
        · have hb : C.get b = C.get ⟨(a.1 + cycDist a b) % C.length, Nat.mod_lt _ hm⟩ := by
            congr 1; exact Fin.ext (cycDist_add_mod hm a b).symm
          rw [hb] at hk
          exact hs_ne.2.1 (cycIdx_inj hm hnd a hs_lt (cycDist_lt hm a b) hk.symm)
        · have he : C.get e = C.get ⟨(a.1 + cycDist a e) % C.length, Nat.mod_lt _ hm⟩ := by
            congr 1; exact Fin.ext (cycDist_add_mod hm a e).symm
          rw [he] at hk
          exact hs_ne.2.2.2 (cycIdx_inj hm hnd a hs_lt hlt_e hk.symm)
        · exact hy_ne _ hk
        · have h0 : C.get a = C.get ⟨(a.1 + 0) % C.length, Nat.mod_lt _ hm⟩ := by
            congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
          rw [h0] at hk
          exact hs_ne.1 (cycIdx_inj hm hnd a hs_lt hm hk.symm)
        · have hc : C.get c = C.get ⟨(a.1 + cycDist a c) % C.length, Nat.mod_lt _ hm⟩ := by
            congr 1; exact Fin.ext (cycDist_add_mod hm a c).symm
          rw [hc] at hk
          exact hs_ne.2.2.1 (cycIdx_inj hm hnd a hs_lt (cycDist_lt hm a c) hk.symm)
      · intro ed₁ ed₂ hne
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [List.mem_toFinset] at hv1 hv2
        obtain ⟨s₁, hs1_lt, rfl, hc1⟩ := hP_int ed₁ v hv1
        obtain ⟨s₂, hs2_lt, heq, hc2⟩ := hP_int ed₂ _ hv2
        have hseq := cycIdx_inj hm hnd a hs1_lt hs2_lt heq
        subst hseq
        rcases hc1 with ⟨h1a, h1b, h1l, h1r⟩ | ⟨h1a, h1b, h1l, h1r⟩ | ⟨h1a, h1b, h1l, h1r⟩ | ⟨h1a, h1b, h1l, h1r⟩ <;>
        rcases hc2 with ⟨h2a, h2b, h2l, h2r⟩ | ⟨h2a, h2b, h2l, h2r⟩ | ⟨h2a, h2b, h2l, h2r⟩ | ⟨h2a, h2b, h2l, h2r⟩
        · exact hne (Subtype.ext (Prod.ext (Fin.ext (h1a.trans h2a.symm)) (Fin.ext (h1b.trans h2b.symm))))
        · omega
        · omega
        · omega
        · omega
        · exact hne (Subtype.ext (Prod.ext (Fin.ext (h1a.trans h2a.symm)) (Fin.ext (h1b.trans h2b.symm))))
        · omega
        · omega
        · omega
        · omega
        · exact hne (Subtype.ext (Prod.ext (Fin.ext (h1a.trans h2a.symm)) (Fin.ext (h1b.trans h2b.symm))))
        · omega
        · omega
        · omega
        · omega
        · exact hne (Subtype.ext (Prod.ext (Fin.ext (h1a.trans h2a.symm)) (Fin.ext (h1b.trans h2b.symm))))
    exact hNoK (Or.inr hK33)

end MO120211H2

theorem OMA.solution : OMA.R_mo_120211_R1.H2 :=
  ⟨MO120211H2.part1, MO120211H2.part2, MO120211H2.part3⟩
