import OMAStatements.S_mo_370310
import Mathlib

open OMA.S_mo_370310

namespace OMA.X_mo_370310

theorem chain_zip {α : Type*} (R : α → α → Prop) :
    ∀ l : List α, List.IsChain R l ↔ ∀ e ∈ l.zip l.tail, R e.1 e.2
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.isChain_cons_cons, chain_zip R (b :: l)]
    simp

theorem mem_zip_tail {α : Type*} {l : List α} {e : α × α} (h : e ∈ l.zip l.tail) :
    e.1 ∈ l ∧ e.2 ∈ l :=
  ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩

theorem hasEdge_mem {α : Type*} {L : List α} {x y : α} (h : HasEdge L x y) : x ∈ L ∧ y ∈ L := by
  rcases h with ⟨_, h | h⟩
  · exact mem_zip_tail h
  · exact (mem_zip_tail h).symm

theorem cross {α : Type*} (S : α → Prop) :
    ∀ (l : List α) (a b : α), l.head? = some a → l.getLast? = some b → S a → ¬ S b →
      ∃ e ∈ l.zip l.tail, S e.1 ∧ ¬ S e.2
  | [], a, b, h, _, _, _ => by simp at h
  | [x], a, b, h1, h2, ha, hb => by
    simp at h1 h2; subst h1; subst h2; exact absurd ha hb
  | x :: y :: l, a, b, h1, h2, ha, hb => by
    simp at h1; subst h1
    by_cases hy : S y
    · obtain ⟨e, he, h⟩ := cross S (y :: l) y b rfl (by simpa using h2) hy hb
      exact ⟨e, by simp only [List.tail_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ he, h⟩
    · exact ⟨(x, y), by simp, ha, hy⟩

theorem adj {α : Type*} (f : α → ℕ) :
    ∀ (L : List α), L.Pairwise (fun x y => f x < f y) → ∀ e ∈ L.zip L.tail,
      f e.1 < f e.2 ∧ ∀ z ∈ L, ¬ (f e.1 < f z ∧ f z < f e.2)
  | [], _, e, he => by simp at he
  | [a], _, e, he => by simp at he
  | a :: b :: l, hp, e, he => by
    rw [List.pairwise_cons] at hp
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · dsimp only
      refine ⟨hp.1 b (by simp), fun z hz => ?_⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · omega
      · omega
      · have := (List.pairwise_cons.1 hp.2).1 z hz; omega
    · obtain ⟨h1, h2⟩ := adj f (b :: l) hp.2 e he
      refine ⟨h1, fun z hz => ?_⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · have := hp.1 e.1 (mem_zip_tail he).1; omega
      · exact h2 z (by simpa using hz)

theorem edge_target {α : Type*} (L : List α) (f : α → ℕ) (S : α → Prop) (t x y : α)
    (hs : L.Pairwise (fun x y => f x < f y)) (hiff : ∀ z ∈ L, S z ↔ f z < f t) (ht : t ∈ L)
    (hinj : ∀ z ∈ L, f z = f t → z = t) (hx : S x) (hy : ¬ S y) (h : HasEdge L x y) : y = t := by
  have hm := hasEdge_mem h
  rcases h with ⟨_, h | h⟩
  · obtain ⟨h1, h2⟩ := adj f L hs _ h
    have a1 := (hiff x hm.1).1 hx
    have a2 : ¬ f y < f t := fun h' => hy ((hiff y hm.2).2 h')
    have a3 := h2 t ht
    exact hinj y hm.2 (by simp only at h1 a3; omega)
  · obtain ⟨h1, -⟩ := adj f L hs _ h
    have a1 := (hiff x hm.1).1 hx
    exact absurd ((hiff y hm.2).2 (by simp only at h1; omega)) hy

variable {v c : ℕ}

def occs (F : Formula v c) (i : Fin v) (b : Bool) : List (Vertex v c) :=
  (List.finRange c).flatMap (fun j =>
    ((List.finRange 3).filter fun k => F j k == (i, b)).map (Vertex.occurrence j))

theorem chain_eq (F : Formula v c) (i : Fin v) (b : Bool) :
    variableChain F i b = [Vertex.variable i.castSucc] ++ occs F i b ++ [Vertex.variable i.succ] :=
  rfl

theorem mem_occs {F : Formula v c} {i : Fin v} {b : Bool} {x : Vertex v c} :
    x ∈ occs F i b ↔ ∃ j k, x = Vertex.occurrence j k ∧ F j k = (i, b) := by
  simp [occs, List.mem_flatMap, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨j, k, h, rfl⟩; exact ⟨j, k, rfl, h⟩
  · rintro ⟨j, k, rfl, h⟩; exact ⟨j, k, h, rfl⟩

theorem mem_chain {F : Formula v c} {i : Fin v} {b : Bool} {x : Vertex v c} :
    x ∈ variableChain F i b ↔ x = Vertex.variable i.castSucc ∨ x = Vertex.variable i.succ ∨
      ∃ j k, x = Vertex.occurrence j k ∧ F j k = (i, b) := by
  rw [chain_eq]; simp only [List.mem_append, List.mem_singleton, mem_occs]
  constructor
  · rintro ((h | h) | h)
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  · rintro (h | h | h)
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]

def rk (i : Fin v) : Vertex v c → ℕ
  | Vertex.variable i' => if i'.val ≤ i.val then 0 else 3 * c + 1
  | Vertex.occurrence j k => 3 * j.val + k.val + 1
  | _ => 0

theorem occs_sorted (F : Formula v c) (i : Fin v) (b : Bool) :
    (occs F i b).Pairwise (fun x y => rk i x < rk i y) := by
  unfold occs
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    rw [List.pairwise_map]
    exact ((List.pairwise_lt_finRange 3).filter _).imp (fun {a b} h => by
      simp only [rk]; have : a.val < b.val := h; omega)
  · exact (List.pairwise_lt_finRange c).imp (fun {j j'} h => by
      intro x hx y hy
      simp only [List.mem_map, List.mem_filter] at hx hy
      obtain ⟨k, _, rfl⟩ := hx; obtain ⟨k', _, rfl⟩ := hy
      simp only [rk]; have := k.isLt; have := k'.isLt; have : j.val < j'.val := h; omega)

theorem chain_sorted (F : Formula v c) (i : Fin v) (b : Bool) :
    (variableChain F i b).Pairwise (fun x y => rk i x < rk i y) := by
  rw [chain_eq, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨by simp, occs_sorted F i b, ?_⟩, by simp, ?_⟩
  · intro a ha y hy
    simp only [List.mem_singleton] at ha; subst ha
    rw [mem_occs] at hy; obtain ⟨j, k, rfl, _⟩ := hy; simp [rk]
  · intro a ha y hy
    simp only [List.mem_singleton] at hy; subst hy
    simp only [List.mem_append, List.mem_singleton, mem_occs] at ha
    rcases ha with rfl | ⟨j, k, rfl, _⟩
    · simp [rk]
    · simp only [rk, Fin.val_succ]; have := k.isLt; have := j.isLt; split_ifs <;> omega

theorem avail_false_start {F : Formula v c} {y : Vertex v c}
    (h : available F false Vertex.start y) : y = Vertex.variable 0 := by
  simp only [available, Bool.false_eq_true, if_false] at h
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨i, b, h⟩
  · simpa using h
  · simp at h
  · simp at h
  · simp at h
  · have := (hasEdge_mem h).1; simp [mem_chain] at this

theorem avail_true_start {F : Formula v c} {y : Vertex v c}
    (h : available F true Vertex.start y) : y = Vertex.clause 0 := by
  simp only [available, if_true] at h
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨j, k, h⟩
  · simpa using h
  · simp at h
  · simp at h
  · simp at h
  · have := (hasEdge_mem h).1; simp [clauseChain] at this

theorem not_both (F : Formula v c) : ¬ ∃ p, ∀ period : Bool, Valid F period p := by
  rintro ⟨p, hp⟩
  obtain ⟨_, h1, h2, h3⟩ := hp false
  obtain ⟨_, _, _, h4⟩ := hp true
  match p, h1, h2, h3, h4 with
  | [], h1, _, _, _ => simp at h1
  | [x], h1, h2, _, _ => simp at h1 h2; rw [h1] at h2; cases h2
  | x :: y :: l, h1, _, h3, h4 =>
    simp at h1; subst h1
    have e1 := avail_false_start (h3 (Vertex.start, y) (by simp))
    have e2 := avail_true_start (h4 (Vertex.start, y) (by simp))
    rw [e1] at e2; cases e2

theorem clause_hit {F : Formula v c} {q : List (Vertex v c)} (hq : Valid F true q) (j : Fin c) :
    ∃ k, Vertex.occurrence j k ∈ q := by
  obtain ⟨_, h1, h2, h3⟩ := hq
  let S : Vertex v c → Prop := fun x => match x with
    | Vertex.start => True
    | Vertex.clause j' => j'.val ≤ j.val
    | Vertex.occurrence j' _ => j'.val < j.val
    | _ => False
  obtain ⟨⟨x, y⟩, he, hS, hS'⟩ := cross S q _ _ h1 h2 trivial (by simp [S])
  have hy := (mem_zip_tail he).2
  have ha := h3 _ he
  simp only [available, if_true] at ha
  rcases ha with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨j', k, _, h | h⟩
  all_goals simp only [clauseChain, HasEdge, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  all_goals simp only at hS hS' hy
  · obtain ⟨rfl, rfl⟩ := h; simp [S] at hS'
  · obtain ⟨rfl, rfl⟩ := h; exact absurd trivial hS'
  · obtain ⟨rfl, rfl⟩ := h; simp only [S, Fin.val_last] at hS; omega
  · obtain ⟨rfl, rfl⟩ := h; exact hS.elim
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [S, Fin.val_castSucc] at hS hS'
      exact ⟨k, by rwa [show j' = j from Fin.ext (by omega)] at hy⟩
    · simp only [S, Fin.val_succ] at hS hS'; omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [S, Fin.val_castSucc] at hS hS'; omega
    · simp only [S, Fin.val_succ] at hS hS'; omega

theorem chain_target (F : Formula v c) (i : Fin v) (b : Bool) (j : Fin c) (k : Fin 3)
    (hF : F j k = (i, b)) (S : Vertex v c → Prop) (x y : Vertex v c)
    (hiff : ∀ z ∈ variableChain F i b, S z ↔ rk i z < rk i (Vertex.occurrence j k))
    (hx : S x) (hy : ¬ S y) (h : HasEdge (variableChain F i b) x y) :
    y = Vertex.occurrence j k := by
  refine edge_target _ (rk i) S _ x y (chain_sorted F i b) hiff (mem_chain.2 (Or.inr (Or.inr
    ⟨j, k, rfl, hF⟩))) ?_ hx hy h
  intro z hz e
  rcases mem_chain.1 hz with rfl | rfl | ⟨j'', k'', rfl, _⟩
  · simp [rk] at e
  · simp only [rk, Fin.val_succ] at e; have := j.isLt; have := k.isLt; split_ifs at e <;> omega
  · simp only [rk] at e
    have := k.isLt; have := k''.isLt
    have h1 : j''.val = j.val := by omega
    have h2 : k''.val = k.val := by omega
    rw [Fin.ext h1, Fin.ext h2]

theorem var_cover {F : Formula v c} {p : List (Vertex v c)} (hp : Valid F false p) (i : Fin v)
    (j j' : Fin c) (k k' : Fin 3) (b : Bool) (hF1 : F j k = (i, b)) (hF2 : F j' k' = (i, !b))
    (n1 : Vertex.occurrence j k ∉ p) (n2 : Vertex.occurrence j' k' ∉ p) : False := by
  obtain ⟨_, h1, h2, h3⟩ := hp
  let S : Vertex v c → Prop := fun x => match x with
    | Vertex.start => True
    | Vertex.variable i' => i'.val ≤ i.val
    | Vertex.occurrence j'' k'' => (F j'' k'').1.val < i.val ∨ ((F j'' k'').1 = i ∧
        ((F j'' k'').2 = b → 3 * j''.val + k''.val < 3 * j.val + k.val) ∧
        ((F j'' k'').2 = !b → 3 * j''.val + k''.val < 3 * j'.val + k'.val))
    | _ => False
  obtain ⟨⟨x, y⟩, he, hS, hS'⟩ := cross S p _ _ h1 h2 trivial (by simp [S])
  have hy := (mem_zip_tail he).2
  have ha := h3 _ he
  simp only [available, Bool.false_eq_true, if_false] at ha
  simp only at hS hS' hy
  rcases ha with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨i₀, b₀, h⟩
  · simp at h; obtain ⟨rfl, rfl⟩ := h; simp [S] at hS'
  · simp at h; obtain ⟨rfl, rfl⟩ := h; exact hS' trivial
  · simp at h; obtain ⟨rfl, rfl⟩ := h; simp only [S, Fin.val_last] at hS; omega
  · simp at h; obtain ⟨rfl, rfl⟩ := h; exact hS
  · have hm := hasEdge_mem h
    rcases lt_trichotomy i₀.val i.val with hlt | heq | hgt
    · apply hS'
      rcases mem_chain.1 hm.2 with rfl | rfl | ⟨j'', k'', rfl, hF⟩
      · simp only [S, Fin.val_castSucc]; omega
      · simp only [S, Fin.val_succ]; omega
      · simp only [S, hF]; exact Or.inl hlt
    · have hi : i₀ = i := Fin.ext heq
      subst hi
      by_cases hb : b₀ = b
      · subst hb
        have := chain_target F i₀ b₀ j k hF1 S x y (fun z hz => by
          rcases mem_chain.1 hz with rfl | rfl | ⟨j'', k'', rfl, hF⟩
          · simp only [S, rk, Fin.val_castSucc, le_refl, if_true]; simp
          · simp only [S, rk, Fin.val_succ]; have := j.isLt; have := k.isLt
            split_ifs <;> simp <;> omega
          · simp only [S, rk, hF]; cases b₀ <;> simp) hS hS' h
        exact n1 (this ▸ hy)
      · have hb' : b₀ = !b := by cases b₀ <;> cases b <;> simp_all
        subst hb'
        have := chain_target F i₀ (!b) j' k' hF2 S x y (fun z hz => by
          rcases mem_chain.1 hz with rfl | rfl | ⟨j'', k'', rfl, hF⟩
          · simp only [S, rk, Fin.val_castSucc, le_refl, if_true]; simp
          · simp only [S, rk, Fin.val_succ]; have := j'.isLt; have := k'.isLt
            split_ifs <;> simp <;> omega
          · simp only [S, rk, hF]; cases b <;> simp) hS hS' h
        exact n2 (this ▸ hy)
    · revert hS
      rcases mem_chain.1 hm.1 with rfl | rfl | ⟨j'', k'', rfl, hF⟩
      · simp only [S, Fin.val_castSucc]; omega
      · simp only [S, Fin.val_succ]; omega
      · simp only [S, hF]
        rintro (h | ⟨rfl, _⟩) <;> omega

theorem core {F : Formula v c} {P Q : List (Vertex v c)} (hP : Valid F false P)
    (hQ : Valid F true Q) (hd : DisjointInside P Q) : Satisfiable F := by
  classical
  refine ⟨fun i => decide (∃ j k, F j k = (i, true) ∧ Vertex.occurrence j k ∉ P), fun j => ?_⟩
  obtain ⟨k, hk⟩ := clause_hit hQ j
  have hnP : Vertex.occurrence j k ∉ P := fun h => by
    rcases hd _ h hk with h | h <;> cases h
  refine ⟨k, ?_⟩
  rcases hF : F j k with ⟨i, b⟩
  cases b
  · simp only [decide_eq_false_iff_not]
    rintro ⟨j', k', h1, h2⟩
    exact var_cover hP i j j' k k' false hF h1 hnP h2
  · simp only [decide_eq_true_eq]
    exact ⟨j, k, hF, hnP⟩

theorem backward (F : Formula v c) (p q : List (Vertex v c)) (hd : DisjointInside p q)
    (h : ∀ period : Bool, Valid F period p ∨ Valid F period q) : Satisfiable F := by
  have hd' : DisjointInside q p := fun x hq hp => hd x hp hq
  rcases h false with h0 | h0 <;> rcases h true with h1 | h1
  · exact absurd ⟨p, fun b => by cases b; exacts [h0, h1]⟩ (not_both F)
  · exact core h0 h1 hd
  · exact core h0 h1 hd'
  · exact absurd ⟨q, fun b => by cases b; exacts [h0, h1]⟩ (not_both F)

theorem pw_nodup {α : Type*} (f : α → ℕ) {l : List α} (h : l.Pairwise (fun x y => f x < f y)) :
    l.Nodup :=
  h.imp (fun h e => by subst e; exact lt_irrefl _ h)

theorem chain_isChain (F : Formula v c) (i : Fin v) (b : Bool) :
    List.IsChain (available F false) (variableChain F i b) := by
  rw [chain_zip]
  intro e he
  have h1 := (adj (rk i) _ (chain_sorted F i b) e he).1
  simp only [available, Bool.false_eq_true, if_false]
  refine Or.inr (Or.inr ⟨i, b, fun h => ?_, Or.inl he⟩)
  rw [h] at h1; exact lt_irrefl _ h1

noncomputable def pp (F : Formula v c) (a : Fin v → Bool) : ℕ → List (Vertex v c)
  | 0 => [Vertex.start]
  | m + 1 => pp F a m ++ (if h : m < v then
      Vertex.variable ⟨m, by omega⟩ :: occs F ⟨m, h⟩ (!a ⟨m, h⟩) else [])

def PM (F : Formula v c) (a : Fin v → Bool) (m : ℕ) (x : Vertex v c) : Prop :=
  x = Vertex.start ∨ (∃ i : Fin (v + 1), x = Vertex.variable i ∧ i.val < m) ∨
    (∃ j k, x = Vertex.occurrence j k ∧ (F j k).1.val < m ∧ (F j k).2 = !a (F j k).1)

theorem pp_spec (F : Formula v c) (a : Fin v → Bool) :
    ∀ (m : ℕ) (hm : m ≤ v), (pp F a m).head? = some Vertex.start ∧ (pp F a m).Nodup ∧
      (∀ x ∈ pp F a m, PM F a m x) ∧
      List.IsChain (available F false) (pp F a m ++ [Vertex.variable ⟨m, by omega⟩])
  | 0, _ => by
    refine ⟨rfl, by simp [pp], fun x hx => by simp [pp] at hx; exact Or.inl hx, ?_⟩
    simp only [pp, List.singleton_append, List.isChain_pair]
    simp only [available, Bool.false_eq_true, if_false]
    exact Or.inl ⟨by simp, Or.inl (by simp)⟩
  | m + 1, hm => by
    have h : m < v := by omega
    obtain ⟨ih1, ih2, ih3, ih4⟩ := pp_spec F a m (by omega)
    have e : pp F a (m + 1) = pp F a m ++
        (Vertex.variable ⟨m, by omega⟩ :: occs F ⟨m, h⟩ (!a ⟨m, h⟩)) := by
      simp only [pp, dif_pos h]
    have hs := chain_sorted F ⟨m, h⟩ (!a ⟨m, h⟩)
    rw [chain_eq, List.pairwise_append] at hs
    have hc := chain_isChain F ⟨m, h⟩ (!a ⟨m, h⟩)
    rw [chain_eq, List.append_assoc, List.isChain_append] at hc
    rw [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.head?_append, ih1]; rfl
    · rw [List.nodup_append]
      refine ⟨ih2, pw_nodup _ hs.1, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rcases ih3 x hx with rfl | ⟨i, rfl, hi⟩ | ⟨j, k, rfl, hj, _⟩
      · simp [mem_occs] at hy
      · simp [mem_occs] at hy; simp [hy] at hi
      · simp only [List.mem_cons, mem_occs] at hy
        rcases hy with hy | ⟨j', k', hy, hF⟩
        · cases hy
        · injection hy with h1 h2
          subst h1; subst h2; rw [hF] at hj; simp at hj
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rcases ih3 x hx with h1 | ⟨i, h1, h2⟩ | ⟨j, k, h1, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨i, h1, by omega⟩)
        · exact Or.inr (Or.inr ⟨j, k, h1, by omega, h3⟩)
      · simp only [List.mem_cons, mem_occs] at hx
        rcases hx with rfl | ⟨j, k, rfl, hF⟩
        · exact Or.inr (Or.inl ⟨_, rfl, by simp⟩)
        · refine Or.inr (Or.inr ⟨j, k, rfl, by rw [hF]; simp, by rw [hF]⟩)
    · have : pp F a m ++ (Vertex.variable ⟨m, by omega⟩ :: occs F ⟨m, h⟩ (!a ⟨m, h⟩)) ++
          [Vertex.variable ⟨m + 1, by omega⟩] =
          (pp F a m ++ [Vertex.variable ⟨m, by omega⟩]) ++
            (occs F ⟨m, h⟩ (!a ⟨m, h⟩) ++ [Vertex.variable (Fin.succ ⟨m, h⟩)]) := by
        simp [List.append_assoc]
      rw [this, List.isChain_append]
      refine ⟨ih4, hc.2.1, ?_⟩
      intro x hx y hy
      simp at hx; subst hx
      exact hc.2.2 _ (by simp) y hy

def qq (kf : Fin c → Fin 3) : ℕ → List (Vertex v c)
  | 0 => [Vertex.start]
  | m + 1 => qq kf m ++ (if h : m < c then
      [Vertex.clause ⟨m, by omega⟩, Vertex.occurrence ⟨m, h⟩ (kf ⟨m, h⟩)] else [])

def QM (kf : Fin c → Fin 3) (m : ℕ) (x : Vertex v c) : Prop :=
  x = Vertex.start ∨ (∃ j : Fin (c + 1), x = Vertex.clause j ∧ j.val < m) ∨
    (∃ j : Fin c, x = Vertex.occurrence j (kf j) ∧ j.val < m)

theorem qq_spec (F : Formula v c) (kf : Fin c → Fin 3) :
    ∀ (m : ℕ) (hm : m ≤ c), (qq (v := v) kf m).head? = some Vertex.start ∧
      (qq (v := v) kf m).Nodup ∧ (∀ x ∈ qq (v := v) kf m, QM kf m x) ∧
      List.IsChain (available F true) (qq kf m ++ [Vertex.clause ⟨m, by omega⟩])
  | 0, _ => by
    refine ⟨rfl, by simp [qq], fun x hx => by simp [qq] at hx; exact Or.inl hx, ?_⟩
    simp only [qq, List.singleton_append, List.isChain_pair]
    simp only [available, if_true]
    exact Or.inl ⟨by simp, Or.inl (by simp)⟩
  | m + 1, hm => by
    have h : m < c := by omega
    obtain ⟨ih1, ih2, ih3, ih4⟩ := qq_spec F kf m (by omega)
    have e : qq (v := v) kf (m + 1) = qq kf m ++
        [Vertex.clause ⟨m, by omega⟩, Vertex.occurrence ⟨m, h⟩ (kf ⟨m, h⟩)] := by
      simp only [qq, dif_pos h]
    rw [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.head?_append, ih1]; rfl
    · rw [List.nodup_append]
      refine ⟨ih2, by simp, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rcases ih3 x hx with rfl | ⟨i, rfl, hi⟩ | ⟨j, hj, hj2⟩
      · simp at hy
      · simp at hy; simp [hy] at hi
      · subst hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with hy | hy
        · cases hy
        · injection hy with h1 h2; subst h1; simp at hj2
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rcases ih3 x hx with h1 | ⟨i, h1, h2⟩ | ⟨j, h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨i, h1, by omega⟩)
        · exact Or.inr (Or.inr ⟨j, h1, by omega⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inl ⟨_, rfl, by simp⟩)
        · exact Or.inr (Or.inr ⟨_, rfl, by simp⟩)
    · have : qq (v := v) kf m ++ [Vertex.clause ⟨m, by omega⟩, Vertex.occurrence ⟨m, h⟩ (kf ⟨m, h⟩)] ++
          [Vertex.clause ⟨m + 1, by omega⟩] =
          (qq kf m ++ [Vertex.clause ⟨m, by omega⟩]) ++
            [Vertex.occurrence ⟨m, h⟩ (kf ⟨m, h⟩), Vertex.clause (Fin.succ ⟨m, h⟩)] := by
        simp [List.append_assoc]
      rw [this, List.isChain_append]
      refine ⟨ih4, ?_, ?_⟩
      · rw [List.isChain_pair]
        simp only [available, if_true]
        exact Or.inr (Or.inr ⟨⟨m, h⟩, kf ⟨m, h⟩, by simp, Or.inl (by simp [clauseChain])⟩)
      · intro x hx y hy
        simp at hx hy; subst hx; subst hy
        simp only [available, if_true]
        exact Or.inr (Or.inr ⟨⟨m, h⟩, kf ⟨m, h⟩, by simp, Or.inl (by simp [clauseChain])⟩)

theorem forward (F : Formula v c) (hs : Satisfiable F) :
    ∃ p q, DisjointInside p q ∧ ∀ period : Bool, Valid F period p ∨ Valid F period q := by
  obtain ⟨a, ha⟩ := hs
  choose kf hkf using ha
  obtain ⟨p1, p2, p3, p4⟩ := pp_spec F a v le_rfl
  obtain ⟨q1, q2, q3, q4⟩ := qq_spec F kf c le_rfl
  refine ⟨pp F a v ++ [Vertex.variable (Fin.last v), Vertex.finish],
    qq kf c ++ [Vertex.clause (Fin.last c), Vertex.finish], ?_, ?_⟩
  · intro x hx hy
    rw [List.mem_append] at hx hy
    rcases hx with hx | hx
    · rcases p3 x hx with h1 | ⟨i, rfl, _⟩ | ⟨j, k, rfl, _, hb⟩
      · exact Or.inl h1
      · rcases hy with hy | hy
        · rcases q3 _ hy with h1 | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
        · simp at hy
      · rcases hy with hy | hy
        · rcases q3 _ hy with h1 | ⟨_, h1, _⟩ | ⟨j', h1, _⟩
          · cases h1
          · cases h1
          · injection h1 with h1 h2; subst h1; subst h2
            have := hkf j; rw [hb] at this; cases h : a (F j (kf j)).1 <;> simp_all
        · simp at hy
    · simp at hx
      rcases hx with rfl | rfl
      · rcases hy with hy | hy
        · rcases q3 _ hy with h1 | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
        · simp at hy
      · exact Or.inr rfl
  · intro period
    cases period
    · refine Or.inl ⟨?_, ?_, by simp, ?_⟩
      · rw [List.nodup_append]
        refine ⟨p2, by simp, ?_⟩
        intro x hx y hy hxy; subst hxy
        simp at hy
        rcases hy with rfl | rfl
        · rcases p3 _ hx with h1 | ⟨i, h1, h2⟩ | ⟨_, _, h1, _⟩
          · cases h1
          · injection h1 with h1; subst h1; simp at h2
          · cases h1
        · rcases p3 _ hx with h1 | ⟨i, h1, h2⟩ | ⟨_, _, h1, _⟩ <;> cases h1
      · rw [List.head?_append, p1]; rfl
      · rw [← chain_zip]
        have : pp F a v ++ [Vertex.variable (Fin.last v), Vertex.finish] =
            (pp F a v ++ [Vertex.variable ⟨v, by omega⟩]) ++ [Vertex.finish] := by simp; rfl
        rw [this, List.isChain_append]
        refine ⟨p4, by simp, ?_⟩
        intro x hx y hy
        simp at hx hy; subst hx; subst hy
        simp only [available, Bool.false_eq_true, if_false]
        exact Or.inr (Or.inl ⟨by simp, Or.inl (by simp; rfl)⟩)
    · refine Or.inr ⟨?_, ?_, by simp, ?_⟩
      · rw [List.nodup_append]
        refine ⟨q2, by simp, ?_⟩
        intro x hx y hy hxy; subst hxy
        simp at hy
        rcases hy with rfl | rfl
        · rcases q3 _ hx with h1 | ⟨i, h1, h2⟩ | ⟨_, h1, _⟩
          · cases h1
          · injection h1 with h1; subst h1; simp at h2
          · cases h1
        · rcases q3 _ hx with h1 | ⟨i, h1, h2⟩ | ⟨_, h1, _⟩ <;> cases h1
      · rw [List.head?_append, q1]; rfl
      · rw [← chain_zip]
        have : qq (v := v) kf c ++ [Vertex.clause (Fin.last c), Vertex.finish] =
            (qq kf c ++ [Vertex.clause ⟨c, by omega⟩]) ++ [Vertex.finish] := by simp; rfl
        rw [this, List.isChain_append]
        refine ⟨q4, by simp, ?_⟩
        intro x hx y hy
        simp at hx hy; subst hx; subst hy
        simp only [available, if_true]
        exact Or.inr (Or.inl ⟨by simp, Or.inl (by simp; rfl)⟩)

end OMA.X_mo_370310

open OMA.X_mo_370310 in
theorem OMA.solution : type_of% @OMA.S_mo_370310.main := by
  intro v c F
  exact ⟨not_both F, ⟨fun hs => forward F hs, fun ⟨p, q, hd, h⟩ => backward F p q hd h⟩⟩
