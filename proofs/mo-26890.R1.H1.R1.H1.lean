import OMAReductions.R_mo_26890_R1_H1_R1

-- Step mo-26890.R1.H1.R1.H1: hypothesis H1 of reduction mo-26890.R1.H1.R1
-- Credit: @Carson1903
-- H1 := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected 2 → ∀ (s t u : Fin n), s ≠ t → t ≠ u → s ≠ u → ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support

namespace OMA.P_mo_26890_R1_H1_R1_H1

open SimpleGraph

section Helpers

variable {V : Type*} [DecidableEq V]

private def revArc (e : V × V) : V × V := (e.2, e.1)

private lemma revArc_involutive : Function.Involutive (@revArc V) := fun ⟨_, _⟩ => rfl

private lemma revArc_injective : Function.Injective (@revArc V) :=
  revArc_involutive.injective

private def walkArcs {G : SimpleGraph V} : ∀ {a b : V}, G.Walk a b → List (V × V)
  | _, _, .nil => []
  | a, _, .cons (v := c) _ w => (a, c) :: walkArcs w

private lemma walkArcs_adj {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    ∀ e ∈ walkArcs w, G.Adj e.1 e.2 := by
  induction w with
  | nil => simp [walkArcs]
  | cons h w ih =>
    intro e he
    simp only [walkArcs, List.mem_cons] at he
    rcases he with rfl | he
    · exact h
    · exact ih e he

private lemma edges_eq_map_walkArcs {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    w.edges = (walkArcs w).map (fun e => s(e.1, e.2)) := by
  induction w with
  | nil => rfl
  | cons h w ih => simp [walkArcs, Walk.edges_cons, ih]

private lemma mem_edges_iff_walkArcs {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (e : Sym2 V) :
    e ∈ w.edges ↔ ∃ x y, (x, y) ∈ walkArcs w ∧ s(x, y) = e := by
  rw [edges_eq_map_walkArcs, List.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, rfl⟩
    exact ⟨x, y, hmem, rfl⟩
  · rintro ⟨x, y, hmem, rfl⟩
    exact ⟨(x, y), hmem, rfl⟩

private lemma walkArcs_nodup_of_isTrail {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (hw : w.IsTrail) : (walkArcs w).Nodup := by
  have hnd : ((walkArcs w).map (fun e => s(e.1, e.2))).Nodup := by
    rw [← edges_eq_map_walkArcs]
    exact hw.edges_nodup
  exact List.Nodup.of_map _ hnd

private lemma walkArcs_no_rev_of_isTrail {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (hw : w.IsTrail) : ∀ e ∈ walkArcs w, revArc e ∉ walkArcs w := by
  induction w with
  | nil => simp [walkArcs]
  | @cons u v c h w ih =>
    have hw' : w.IsTrail := hw.of_cons
    have hnot : s(u, v) ∉ w.edges := by
      have hnd := hw.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    intro e he hrev
    simp only [walkArcs, List.mem_cons] at he hrev
    rcases he with rfl | he
    · rcases hrev with hrev | hrev
      · simp only [revArc, Prod.mk.injEq] at hrev
        exact G.ne_of_adj h hrev.1.symm
      · apply hnot
        rw [mem_edges_iff_walkArcs]
        exact ⟨v, u, hrev, Sym2.eq_swap⟩
    · rcases hrev with hrev | hrev
      · apply hnot
        rw [mem_edges_iff_walkArcs]
        rcases e with ⟨x, y⟩
        simp only [revArc, Prod.mk.injEq] at hrev
        rcases hrev with ⟨rfl, rfl⟩
        exact ⟨x, y, he, Sym2.eq_swap⟩
      · exact ih hw' e he hrev

private lemma isTrail_of_walkArcs {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (hnd : (walkArcs w).Nodup)
    (hno : ∀ e ∈ walkArcs w, revArc e ∉ walkArcs w) : w.IsTrail := by
  rw [Walk.isTrail_def, edges_eq_map_walkArcs]
  have aux : ∀ (L : List (V × V)), L.Nodup → (∀ e ∈ L, revArc e ∉ L) →
      (L.map (fun e => s(e.1, e.2))).Nodup := by
    intro L hL hLno
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hL.2 (fun e he hrev => hLno e (List.mem_cons_of_mem _ he)
        (List.mem_cons_of_mem _ hrev))⟩
      rw [List.mem_map]
      rintro ⟨y, hy, hxy⟩
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : y = x := Prod.ext h1 h2
        exact hL.1 (this ▸ hy)
      · have : y = revArc x := Prod.ext h1 h2
        exact hLno x (List.mem_cons_self) (List.mem_cons_of_mem _ (this ▸ hy))
  exact aux (walkArcs w) hnd hno

private def outDeg (A : Finset (V × V)) (v : V) : ℕ :=
  (A.filter (fun e => e.1 = v)).card

private def inDeg (A : Finset (V × V)) (v : V) : ℕ :=
  (A.filter (fun e => e.2 = v)).card

private lemma outDeg_insert {A : Finset (V × V)} {e : V × V} (he : e ∉ A) (v : V) :
    outDeg (insert e A) v = outDeg A v + if v = e.1 then 1 else 0 := by
  unfold outDeg
  rw [Finset.filter_insert]
  by_cases h : e.1 = v
  · rw [if_pos h, if_pos h.symm, Finset.card_insert_of_notMem]
    simp [he]
  · rw [if_neg h, if_neg (Ne.symm h), add_zero]

private lemma inDeg_insert {A : Finset (V × V)} {e : V × V} (he : e ∉ A) (v : V) :
    inDeg (insert e A) v = inDeg A v + if v = e.2 then 1 else 0 := by
  unfold inDeg
  rw [Finset.filter_insert]
  by_cases h : e.2 = v
  · rw [if_pos h, if_pos h.symm, Finset.card_insert_of_notMem]
    simp [he]
  · rw [if_neg h, if_neg (Ne.symm h), add_zero]

private lemma outDeg_erase {A : Finset (V × V)} {e : V × V} (he : e ∈ A) (v : V) :
    outDeg (A.erase e) v + (if v = e.1 then 1 else 0) = outDeg A v := by
  have := outDeg_insert (A := A.erase e) (e := e) (Finset.notMem_erase e A) v
  rw [Finset.insert_erase he] at this
  exact this.symm

private lemma inDeg_erase {A : Finset (V × V)} {e : V × V} (he : e ∈ A) (v : V) :
    inDeg (A.erase e) v + (if v = e.2 then 1 else 0) = inDeg A v := by
  have := inDeg_insert (A := A.erase e) (e := e) (Finset.notMem_erase e A) v
  rw [Finset.insert_erase he] at this
  exact this.symm

private lemma outDeg_union {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    outDeg (A ∪ B) v = outDeg A v + outDeg B v := by
  unfold outDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h

private lemma inDeg_union {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    inDeg (A ∪ B) v = inDeg A v + inDeg B v := by
  unfold inDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h

private lemma outDeg_sdiff {A B : Finset (V × V)} (h : B ⊆ A) (v : V) :
    outDeg (A \ B) v + outDeg B v = outDeg A v := by
  have hdisj : Disjoint (A \ B) B := Finset.sdiff_disjoint
  rw [← outDeg_union hdisj, Finset.sdiff_union_of_subset h]

private lemma inDeg_sdiff {A B : Finset (V × V)} (h : B ⊆ A) (v : V) :
    inDeg (A \ B) v + inDeg B v = inDeg A v := by
  have hdisj : Disjoint (A \ B) B := Finset.sdiff_disjoint
  rw [← inDeg_union hdisj, Finset.sdiff_union_of_subset h]

private lemma outDeg_image_revArc (C : Finset (V × V)) (v : V) :
    outDeg (C.image revArc) v = inDeg C v := by
  unfold outDeg inDeg
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ revArc_injective]
  rfl

private lemma inDeg_image_revArc (C : Finset (V × V)) (v : V) :
    inDeg (C.image revArc) v = outDeg C v := by
  unfold outDeg inDeg
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ revArc_injective]
  rfl

private lemma walk_balance {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (hnd : (walkArcs w).Nodup) (v : V) :
    (outDeg (walkArcs w).toFinset v : ℤ) - (inDeg (walkArcs w).toFinset v : ℤ) =
      (if v = a then (1 : ℤ) else 0) - (if v = b then (1 : ℤ) else 0) := by
  induction w with
  | nil =>
    simp [walkArcs, outDeg, inDeg]
  | @cons a c b h w ih =>
    simp only [walkArcs, List.nodup_cons] at hnd
    have hnot : (a, c) ∉ (walkArcs w).toFinset := by simpa using hnd.1
    have hset : (walkArcs (.cons h w)).toFinset = insert (a, c) (walkArcs w).toFinset := by
      simp [walkArcs]
    rw [hset, outDeg_insert hnot, inDeg_insert hnot]
    have hih := ih hnd.2
    push_cast
    split_ifs at hih ⊢ <;> linarith

private lemma extract_trail {G : SimpleGraph V} (A : Finset (V × V))
    (hA : ∀ e ∈ A, G.Adj e.1 e.2)
    (S : Finset V) :
    ∀ (a : V), a ∉ S →
      (inDeg A a : ℤ) < (outDeg A a : ℤ) →
      (∀ v : V, v ∉ S → (inDeg A v : ℤ) ≤ (outDeg A v : ℤ)) →
      ∃ (b : V) (w : G.Walk a b),
        b ∈ S ∧ (walkArcs w).Nodup ∧ ∀ e ∈ walkArcs w, e ∈ A := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    intro a haS hstrict hbal
    have hout_pos : 0 < (A.filter (fun e => e.1 = a)).card := by
      unfold outDeg at hstrict
      omega
    obtain ⟨⟨x, c⟩, hmem⟩ := Finset.card_pos.mp hout_pos
    rw [Finset.mem_filter] at hmem
    obtain ⟨hac_mem, hxa⟩ := hmem
    dsimp only at hxa
    subst hxa
    have hadj : G.Adj x c := hA (x, c) hac_mem
    have hne : x ≠ c := G.ne_of_adj hadj
    by_cases hcS : c ∈ S
    · refine ⟨c, Walk.cons hadj Walk.nil, hcS, ?_, ?_⟩
      · simp [walkArcs]
      · simp [walkArcs, hac_mem]
    · let A₁ := A.erase (x, c)
      have hcard : A₁.card < k := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hac_mem
      have hA₁ : ∀ e ∈ A₁, G.Adj e.1 e.2 := fun e he => hA e (Finset.mem_of_mem_erase he)
      have hbal₁ : ∀ v : V, v ∉ S → (inDeg A₁ v : ℤ) ≤ (outDeg A₁ v : ℤ) := by
        intro v hvS
        have ho := outDeg_erase hac_mem v
        have hi := inDeg_erase hac_mem v
        have hbv := hbal v hvS
        dsimp only [A₁]
        by_cases hvx : v = x
        · subst hvx
          simp only [↓reduceIte, hne] at ho hi
          omega
        · by_cases hvc : v = c
          · subst hvc
            simp only [↓reduceIte, hne.symm] at ho hi
            omega
          · simp only [hvx, hvc, ↓reduceIte] at ho hi
            omega
      have hstrict₁ : (inDeg A₁ c : ℤ) < (outDeg A₁ c : ℤ) := by
        have ho := outDeg_erase hac_mem c
        have hi := inDeg_erase hac_mem c
        have hbc := hbal c hcS
        dsimp only [A₁]
        simp only [hne.symm, ↓reduceIte] at ho hi
        omega
      obtain ⟨b, w, hbS, hnd, hsub⟩ := ih A₁.card hcard A₁ hA₁ rfl c hcS hstrict₁ hbal₁
      refine ⟨b, Walk.cons hadj w, hbS, ?_, ?_⟩
      · simp only [walkArcs, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem'
        exact (Finset.notMem_erase (x, c) A) (hsub (x, c) hmem')
      · intro e he
        simp only [walkArcs, List.mem_cons] at he
        rcases he with rfl | he
        · exact hac_mem
        · exact Finset.mem_of_mem_erase (hsub e he)

private lemma walk_of_reflTransGen {G : SimpleGraph V} (AP : Finset (V × V)) {a b : V}
    (h : Relation.ReflTransGen (fun x y => G.Adj x y ∧ (x, y) ∉ AP) a b) :
    ∃ w : G.Walk a b, ∀ e ∈ walkArcs w, e ∉ AP := by
  induction h with
  | refl => exact ⟨Walk.nil, by simp [walkArcs]⟩
  | @tail c d _ hcd ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w.append (Walk.cons hcd.1 Walk.nil), ?_⟩
    have aux : ∀ {x y z : V} (w₁ : G.Walk x y) (w₂ : G.Walk y z),
        walkArcs (w₁.append w₂) = walkArcs w₁ ++ walkArcs w₂ := by
      intro x y z w₁ w₂
      induction w₁ with
      | nil => rfl
      | cons h₁ w₁ ih₁ => simp [walkArcs, ih₁]
    rw [aux]
    intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · exact hw e he
    · simp only [walkArcs, List.mem_singleton] at he
      subst he
      exact hcd.2

private lemma walkArcs_dropUntil_subset {G : SimpleGraph V} {a b c : V}
    (w : G.Walk a b) (hc : c ∈ w.support) :
    ∀ e ∈ walkArcs (w.dropUntil c hc), e ∈ walkArcs w := by
  induction w with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hc
    subst hc
    simp [Walk.dropUntil, walkArcs]
  | @cons u v b h w ih =>
    by_cases huv : u = c
    · subst huv
      simp [Walk.dropUntil]
    · simp only [Walk.dropUntil, huv, ↓reduceDIte]
      intro e he
      exact List.mem_cons_of_mem _ (ih _ e he)

private lemma shorten_to_path {G : SimpleGraph V} (AP : Finset (V × V)) :
    ∀ (m : ℕ) {a b : V} (w : G.Walk a b),
      w.length ≤ m → (∀ e ∈ walkArcs w, e ∉ AP) →
      ∃ q : G.Walk a b, q.IsPath ∧ ∀ e ∈ walkArcs q, e ∉ AP := by
  intro m
  induction m with
  | zero =>
    intro a b w hlen hw
    cases w with
    | nil => exact ⟨Walk.nil, Walk.IsPath.nil, by simp [walkArcs]⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro a b w hlen hw
    cases w with
    | nil => exact ⟨Walk.nil, Walk.IsPath.nil, by simp [walkArcs]⟩
    | @cons a c b h w' =>
      have hlen' : w'.length ≤ m := by
        simp only [Walk.length_cons] at hlen
        omega
      have hw' : ∀ e ∈ walkArcs w', e ∉ AP := fun e he => hw e (List.mem_cons_of_mem _ he)
      obtain ⟨q', hq'path, hq'not⟩ := ih w' hlen' hw'
      by_cases ha : a ∈ q'.support
      · let q := q'.dropUntil a ha
        have hqsub : ∀ e ∈ walkArcs q, e ∉ AP := fun e he =>
          hq'not e (walkArcs_dropUntil_subset q' ha e he)
        have hqpath : q.IsPath := hq'path.dropUntil ha
        exact ⟨q, hqpath, hqsub⟩
      · refine ⟨Walk.cons h q', Walk.IsPath.cons hq'path ha, ?_⟩
        intro e he
        simp only [walkArcs, List.mem_cons] at he
        rcases he with rfl | he
        · exact hw (a, c) (List.mem_cons_self)
        · exact hq'not e he

private lemma no_cross_of_start_notMem {G : SimpleGraph V} (A : Set V)
    {a b : V} (w : G.Walk a b)
    (hback : ∀ e ∈ walkArcs w, e.2 ∈ A → e.1 ∈ A)
    (ha : a ∉ A) :
    ∀ e ∈ walkArcs w, ¬ (e.1 ∈ A ∧ e.2 ∉ A) := by
  induction w with
  | nil => simp [walkArcs]
  | @cons a c b h w ih =>
    have hc : c ∉ A := fun hcA => ha (hback (a, c) List.mem_cons_self hcA)
    intro e he
    simp only [walkArcs, List.mem_cons] at he
    rcases he with rfl | he
    · intro hpair
      exact ha hpair.1
    · exact ih (fun e' he' => hback e' (List.mem_cons_of_mem _ he')) hc e he

private lemma at_most_one_cross {G : SimpleGraph V} (A : Set V)
    {a b : V} (w : G.Walk a b)
    (hback : ∀ e ∈ walkArcs w, e.2 ∈ A → e.1 ∈ A) :
    ∃ e₀ : Sym2 V, ∀ e ∈ walkArcs w, e.1 ∈ A → e.2 ∉ A → s(e.1, e.2) = e₀ := by
  induction w with
  | nil =>
    exact ⟨s(a, a), by simp [walkArcs]⟩
  | @cons a c b h w ih =>
    have hback' : ∀ e ∈ walkArcs w, e.2 ∈ A → e.1 ∈ A :=
      fun e he => hback e (List.mem_cons_of_mem _ he)
    by_cases hc : c ∈ A
    · obtain ⟨e₀, he₀⟩ := ih hback'
      refine ⟨e₀, ?_⟩
      intro e he h1 h2
      simp only [walkArcs, List.mem_cons] at he
      rcases he with rfl | he
      · exact absurd hc h2
      · exact he₀ e he h1 h2
    · refine ⟨s(a, c), ?_⟩
      intro e he h1 h2
      simp only [walkArcs, List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact absurd ⟨h1, h2⟩ (no_cross_of_start_notMem A w hback' hc e he)

private lemma walk_stays_in_set {G : SimpleGraph V} (A : Set V)
    (hclosed : ∀ x y, G.Adj x y → x ∈ A → y ∈ A)
    {a b : V} (w : G.Walk a b) (ha : a ∈ A) : b ∈ A := by
  induction w with
  | nil => exact ha
  | @cons x y z h w ih => exact ih (hclosed x y h ha)

private lemma residual_reachable {G : SimpleGraph V} (hG : G.IsEdgeConnected 2)
    {t s : V} (P : G.Walk t s) (hP : P.IsTrail) (u : V) :
    Relation.ReflTransGen (fun x y => G.Adj x y ∧ (x, y) ∉ (walkArcs P).toFinset) t u := by
  let AP := (walkArcs P).toFinset
  let A : Set V := {v | Relation.ReflTransGen (fun x y => G.Adj x y ∧ (x, y) ∉ AP) t v}
  change u ∈ A
  by_contra hu
  have hcross_in_AP : ∀ x y, G.Adj x y → x ∈ A → y ∉ A → (x, y) ∈ AP := by
    intro x y hadj hx hy
    by_contra hnot
    exact hy (Relation.ReflTransGen.tail hx ⟨hadj, hnot⟩)
  have hback : ∀ e ∈ walkArcs P, e.2 ∈ A → e.1 ∈ A := by
    intro e he he2
    have hadj : G.Adj e.2 e.1 := (walkArcs_adj P e he).symm
    have hnorev : (e.2, e.1) ∉ AP := by
      simp only [AP, List.mem_toFinset]
      exact walkArcs_no_rev_of_isTrail P hP e he
    exact Relation.ReflTransGen.tail he2 ⟨hadj, hnorev⟩
  obtain ⟨e₀, he₀⟩ := at_most_one_cross A P hback
  have hconn : (G.deleteEdges {e₀}).Preconnected := (isEdgeConnected_two.mp hG) e₀
  obtain ⟨w⟩ := hconn t u
  have hclosed : ∀ x y, (G.deleteEdges {e₀}).Adj x y → x ∈ A → y ∈ A := by
    intro x y hadj hx
    rw [deleteEdges_adj] at hadj
    by_contra hy
    have hmem : (x, y) ∈ walkArcs P := by
      have := hcross_in_AP x y hadj.1 hx hy
      simpa [AP] using this
    exact hadj.2 (he₀ (x, y) hmem hx hy)
  exact hu (walk_stays_in_set A hclosed w Relation.ReflTransGen.refl)

private lemma combine_trails {G : SimpleGraph V} {s t u : V}
    (A : Finset (V × V))
    (hno : ∀ e ∈ A, revArc e ∉ A)
    (w₁ : G.Walk t s) (hnd₁ : (walkArcs w₁).Nodup) (hsub₁ : ∀ e ∈ walkArcs w₁, e ∈ A)
    (w₂ : G.Walk t u) (hnd₂ : (walkArcs w₂).Nodup) (hsub₂ : ∀ e ∈ walkArcs w₂, e ∈ A)
    (hdisj : ∀ e ∈ walkArcs w₂, e ∉ walkArcs w₁) :
    ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support := by
  have ht₁ : w₁.IsTrail :=
    isTrail_of_walkArcs w₁ hnd₁ (fun e he hrev => hno e (hsub₁ e he) (hsub₁ _ hrev))
  have ht₂ : w₂.IsTrail :=
    isTrail_of_walkArcs w₂ hnd₂ (fun e he hrev => hno e (hsub₂ e he) (hsub₂ _ hrev))
  refine ⟨w₁.reverse.append w₂, ?_, ?_⟩
  · rw [Walk.isTrail_append]
    refine ⟨ht₁.reverse _, ht₂, ?_⟩
    intro e he₁ he₂
    rw [Walk.edges_reverse, List.mem_reverse, mem_edges_iff_walkArcs] at he₁
    rw [mem_edges_iff_walkArcs] at he₂
    obtain ⟨x₁, y₁, h₁, rfl⟩ := he₁
    obtain ⟨x₂, y₂, h₂, heq⟩ := he₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj (x₂, y₂) h₂ h₁
    · exact hno (y₂, x₂) (hsub₁ _ h₁) (hsub₂ _ h₂)
  · rw [Walk.support_append]
    exact List.mem_append_left _ w₁.reverse.end_mem_support

end Helpers

end OMA.P_mo_26890_R1_H1_R1_H1

open SimpleGraph OMA.P_mo_26890_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_26890_R1_H1_R1.H1 := by
  intro n G hG s t u hst htu hsu
  have hpre : G.Preconnected := hG.preconnected (by decide)
  obtain ⟨w₀⟩ := hpre t s
  let P : G.Walk t s := w₀.toPath.1
  have hPpath : P.IsPath := w₀.toPath.2
  have hPtrail : P.IsTrail := hPpath.isTrail
  have hPnd : (walkArcs P).Nodup := walkArcs_nodup_of_isTrail P hPtrail
  have hPno : ∀ e ∈ walkArcs P, revArc e ∉ walkArcs P := walkArcs_no_rev_of_isTrail P hPtrail
  let AP : Finset (Fin n × Fin n) := (walkArcs P).toFinset
  have hreach := residual_reachable hG P hPtrail u
  obtain ⟨wQ, hwQ⟩ := walk_of_reflTransGen AP hreach
  obtain ⟨Q, hQpath, hQnot⟩ := shorten_to_path AP wQ.length wQ le_rfl hwQ
  have hQtrail : Q.IsTrail := hQpath.isTrail
  have hQnd : (walkArcs Q).Nodup := walkArcs_nodup_of_isTrail Q hQtrail
  have hQno : ∀ e ∈ walkArcs Q, revArc e ∉ walkArcs Q := walkArcs_no_rev_of_isTrail Q hQtrail
  let AQ : Finset (Fin n × Fin n) := (walkArcs Q).toFinset
  have hdisjPQ : Disjoint AP AQ := by
    rw [Finset.disjoint_left]
    intro e heP heQ
    have heQ' : e ∈ walkArcs Q := by simpa [AQ] using heQ
    exact hQnot e heQ' heP
  let C : Finset (Fin n × Fin n) := AP.filter (fun e => revArc e ∈ AQ)
  let C' : Finset (Fin n × Fin n) := AQ.filter (fun e => revArc e ∈ AP)
  have hC'_eq : C' = C.image revArc := by
    ext e
    simp only [C, C', Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨heQ, hrevP⟩
      refine ⟨revArc e, ⟨hrevP, ?_⟩, revArc_involutive e⟩
      rwa [revArc_involutive]
    · rintro ⟨e', ⟨he'P, hrevQ⟩, rfl⟩
      refine ⟨hrevQ, ?_⟩
      rwa [revArc_involutive]
  let A_rem : Finset (Fin n × Fin n) := (AP \ C) ∪ (AQ \ C')
  have hA_adj : ∀ e ∈ A_rem, G.Adj e.1 e.2 := by
    intro e he
    simp only [A_rem, Finset.mem_union, Finset.mem_sdiff] at he
    rcases he with ⟨heP, _⟩ | ⟨heQ, _⟩
    · exact walkArcs_adj P e (by simpa [AP] using heP)
    · exact walkArcs_adj Q e (by simpa [AQ] using heQ)
  have hA_no : ∀ e ∈ A_rem, revArc e ∉ A_rem := by
    intro e he hrev
    simp only [A_rem, C, C', Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter] at he hrev
    rcases he with ⟨heP, hnotC⟩ | ⟨heQ, hnotC'⟩
    · have hrevNotQ : revArc e ∉ AQ := fun h => hnotC ⟨heP, h⟩
      rcases hrev with ⟨hrevP, _⟩ | ⟨hrevQ, _⟩
      · exact hPno e (by simpa [AP] using heP) (by simpa [AP] using hrevP)
      · exact hrevNotQ hrevQ
    · have hrevNotP : revArc e ∉ AP := fun h => hnotC' ⟨heQ, h⟩
      rcases hrev with ⟨hrevP, _⟩ | ⟨hrevQ, _⟩
      · exact hrevNotP hrevP
      · exact hQno e (by simpa [AQ] using heQ) (by simpa [AQ] using hrevQ)
  have hA_bal : ∀ v : Fin n,
      (outDeg A_rem v : ℤ) - (inDeg A_rem v : ℤ) =
        ((if v = t then (1 : ℤ) else 0) - (if v = s then (1 : ℤ) else 0)) +
        ((if v = t then (1 : ℤ) else 0) - (if v = u then (1 : ℤ) else 0)) := by
    intro v
    have hdisj_rem : Disjoint (AP \ C) (AQ \ C') :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisjPQ
    have ho_u := outDeg_union hdisj_rem v
    have hi_u := inDeg_union hdisj_rem v
    have ho_P := outDeg_sdiff (Finset.filter_subset _ AP : C ⊆ AP) v
    have hi_P := inDeg_sdiff (Finset.filter_subset _ AP : C ⊆ AP) v
    have ho_Q := outDeg_sdiff (Finset.filter_subset _ AQ : C' ⊆ AQ) v
    have hi_Q := inDeg_sdiff (Finset.filter_subset _ AQ : C' ⊆ AQ) v
    have ho_C' : outDeg C' v = inDeg C v := by rw [hC'_eq, outDeg_image_revArc]
    have hi_C' : inDeg C' v = outDeg C v := by rw [hC'_eq, inDeg_image_revArc]
    have hbalP := walk_balance P hPnd v
    have hbalQ := walk_balance Q hQnd v
    change (outDeg ((AP \ C) ∪ (AQ \ C')) v : ℤ) - (inDeg ((AP \ C) ∪ (AQ \ C')) v : ℤ) = _
    rw [ho_u, hi_u]
    have h1 : (outDeg (AP \ C) v : ℤ) + (outDeg C v : ℤ) = (outDeg AP v : ℤ) := by
      exact_mod_cast ho_P
    have h2 : (inDeg (AP \ C) v : ℤ) + (inDeg C v : ℤ) = (inDeg AP v : ℤ) := by
      exact_mod_cast hi_P
    have h3 : (outDeg (AQ \ C') v : ℤ) + (outDeg C' v : ℤ) = (outDeg AQ v : ℤ) := by
      exact_mod_cast ho_Q
    have h4 : (inDeg (AQ \ C') v : ℤ) + (inDeg C' v : ℤ) = (inDeg AQ v : ℤ) := by
      exact_mod_cast hi_Q
    have h5 : (outDeg C' v : ℤ) = (inDeg C v : ℤ) := by exact_mod_cast ho_C'
    have h6 : (inDeg C' v : ℤ) = (outDeg C v : ℤ) := by exact_mod_cast hi_C'
    push_cast
    linarith
  have h1_strict : (inDeg A_rem t : ℤ) < (outDeg A_rem t : ℤ) := by
    have h := hA_bal t
    simp [hst.symm, htu] at h
    linarith
  have h1_bal : ∀ v : Fin n, v ∉ ({s, u} : Finset (Fin n)) →
      (inDeg A_rem v : ℤ) ≤ (outDeg A_rem v : ℤ) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have h := hA_bal v
    simp [hv.1, hv.2] at h
    split_ifs at h <;> linarith
  have ht_notS : t ∉ ({s, u} : Finset (Fin n)) := by
    simp [hst.symm, htu]
  obtain ⟨b₁, w₁, hb₁, hnd₁, hsub₁⟩ :=
    extract_trail A_rem hA_adj ({s, u} : Finset (Fin n)) t ht_notS h1_strict h1_bal
  let W₁ := (walkArcs w₁).toFinset
  have hW₁_sub : W₁ ⊆ A_rem := by
    intro e he
    exact hsub₁ e (by simpa [W₁] using he)
  let A_rem' := A_rem \ W₁
  have hA'_adj : ∀ e ∈ A_rem', G.Adj e.1 e.2 := fun e he =>
    hA_adj e (Finset.sdiff_subset he)
  have hA'_bal : ∀ v : Fin n,
      (outDeg A_rem' v : ℤ) - (inDeg A_rem' v : ℤ) =
        ((outDeg A_rem v : ℤ) - (inDeg A_rem v : ℤ)) -
        ((if v = t then (1 : ℤ) else 0) - (if v = b₁ then (1 : ℤ) else 0)) := by
    intro v
    have ho := outDeg_sdiff hW₁_sub v
    have hi := inDeg_sdiff hW₁_sub v
    have hbal1 := walk_balance w₁ hnd₁ v
    have h1 : (outDeg A_rem' v : ℤ) + (outDeg W₁ v : ℤ) = (outDeg A_rem v : ℤ) := by
      exact_mod_cast ho
    have h2 : (inDeg A_rem' v : ℤ) + (inDeg W₁ v : ℤ) = (inDeg A_rem v : ℤ) := by
      exact_mod_cast hi
    linarith
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁
  rcases hb₁ with rfl | rfl
  · have h2_strict : (inDeg A_rem' t : ℤ) < (outDeg A_rem' t : ℤ) := by
      have h1 := hA'_bal t
      have h2 := hA_bal t
      simp [hst.symm, htu] at h1 h2
      linarith
    have h2_bal : ∀ v : Fin n, v ∉ ({u} : Finset (Fin n)) →
        (inDeg A_rem' v : ℤ) ≤ (outDeg A_rem' v : ℤ) := by
      intro v hv
      simp only [Finset.mem_singleton] at hv
      have h1 := hA'_bal v
      have h2 := hA_bal v
      simp only [hv, ↓reduceIte] at h1 h2
      split_ifs at h1 h2 <;> linarith
    have ht_notu : t ∉ ({u} : Finset (Fin n)) := by simp [htu]
    obtain ⟨b₂, w₂, hb₂, hnd₂, hsub₂⟩ :=
      extract_trail A_rem' hA'_adj ({u} : Finset (Fin n)) t ht_notu h2_strict h2_bal
    simp only [Finset.mem_singleton] at hb₂
    subst hb₂
    exact combine_trails A_rem hA_no w₁ hnd₁ hsub₁ w₂ hnd₂
      (fun e he => Finset.sdiff_subset (hsub₂ e he))
      (fun e he hmem => (Finset.mem_sdiff.mp (hsub₂ e he)).2 (by simpa [W₁] using hmem))
  · have h2_strict : (inDeg A_rem' t : ℤ) < (outDeg A_rem' t : ℤ) := by
      have h1 := hA'_bal t
      have h2 := hA_bal t
      simp [hst.symm, htu] at h1 h2
      linarith
    have h2_bal : ∀ v : Fin n, v ∉ ({s} : Finset (Fin n)) →
        (inDeg A_rem' v : ℤ) ≤ (outDeg A_rem' v : ℤ) := by
      intro v hv
      simp only [Finset.mem_singleton] at hv
      have h1 := hA'_bal v
      have h2 := hA_bal v
      simp only [hv, ↓reduceIte] at h1 h2
      split_ifs at h1 h2 <;> linarith
    have ht_nots : t ∉ ({s} : Finset (Fin n)) := by simp [hst.symm]
    obtain ⟨b₂, w₂, hb₂, hnd₂, hsub₂⟩ :=
      extract_trail A_rem' hA'_adj ({s} : Finset (Fin n)) t ht_nots h2_strict h2_bal
    simp only [Finset.mem_singleton] at hb₂
    subst hb₂
    exact combine_trails A_rem hA_no w₂ hnd₂
      (fun e he => Finset.sdiff_subset (hsub₂ e he))
      w₁ hnd₁ hsub₁
      (fun e he hmem => (Finset.mem_sdiff.mp (hsub₂ e hmem)).2 (by simpa [W₁] using he))
